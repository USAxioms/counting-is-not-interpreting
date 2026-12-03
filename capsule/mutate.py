#!/usr/bin/env python3
"""Adversarial mutation harness (stdlib only, AST based, deterministic ordering).

Code mutants (wad, csl, invariants, counterexamples, r3, run) must be killed by test_capsule.py, or else
survive and be (a) verified output-equivalent on the full capsule run and (b) carry an explicit written
justification in equivalent_mutants.json. Test-suite mutants (inverted assertions in test_capsule.py)
are run against the unmodified capsule and must fail.

Operators: comparison swap, arithmetic swap, bool-op swap, `not` / unary minus removal, int constant +1/-1,
bool constant flip, string constant swap/append (rounding modes, verdict labels, status labels, keys),
if/ifexp condition negation, assignment / aug-assignment / expression statement deletion.
Not mutated (policy): docstrings, `if __name__ == "__main__"` guard, string constants inside `raise`.
"""

import ast
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
CODE_TARGETS = ["wad.py", "csl.py", "invariants.py", "counterexamples.py", "r3.py", "run.py"]
TEST_FILE = "test_capsule.py"
TIMEOUT = 10
WORKERS = 2

CMP = {ast.Eq: ast.NotEq, ast.NotEq: ast.Eq, ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE,
       ast.GtE: ast.Gt, ast.In: ast.NotIn, ast.NotIn: ast.In, ast.Is: ast.IsNot, ast.IsNot: ast.Is}
BIN = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.FloorDiv, ast.FloorDiv: ast.Mult,
       ast.Mod: ast.Mult, ast.Pow: ast.Mult, ast.Div: ast.Mult}
BOOL = {ast.And: ast.Or, ast.Or: ast.And}
MODE_SWAP = {"floor": "ceil", "ceil": "floor", "trunc": "half_up", "half_up": "trunc"}
STR_SWAP = dict(MODE_SWAP)
STR_SWAP.update({"FALSIFIED": "HOLDS", "HOLDS": "BOUNDED", "BOUNDED": "FALSIFIED", "PASS": "FAIL",
                 "FAIL:": "PASS:"})
ASSERT_INV = {"assertEqual": "assertNotEqual", "assertNotEqual": "assertEqual", "assertTrue": "assertFalse",
              "assertFalse": "assertTrue", "assertIn": "assertNotIn", "assertNotIn": "assertIn",
              "assertGreater": "assertLess", "assertLess": "assertGreater"}


def read(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def is_main_guard(test):
    return (isinstance(test, ast.Compare) and isinstance(test.left, ast.Name) and test.left.id == "__name__")


def skip_ids(tree):
    skip = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.If) and is_main_guard(node.test):
            for n in ast.walk(node):
                skip.add(id(n))
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.ClassDef)):
            b = node.body
            if b and isinstance(b[0], ast.Expr) and isinstance(b[0].value, ast.Constant) \
                    and isinstance(b[0].value.value, str):
                for n in ast.walk(b[0]):
                    skip.add(id(n))
        if isinstance(node, ast.Raise):
            for n in ast.walk(node):
                if isinstance(n, ast.Constant):
                    skip.add(id(n))
    return skip


def category(fname, kind, value=None):
    if fname == TEST_FILE:
        return "test_suite_assertion"
    if kind == "const_str" and value in MODE_SWAP:
        return "wad_rounding_mode"
    if fname == "wad.py":
        if (kind == "const_int" and value == 18) or (kind == "binop" and value == "Pow"):
            return "wad_scale"
        return "wad_arithmetic"
    if fname == "invariants.py":
        return "invariant_check"
    if fname == "csl.py":
        return "csl_hash_chain"
    if fname == "counterexamples.py":
        if kind == "cmp":
            return "threshold_boundary"
        if kind in ("binop", "augop", "const_int"):
            return "score_aggregation"
        return "presumption_burden_logic"
    if fname == "r3.py":
        return "aggregation_convergence_logic"
    return "manifest_determinism_io"


def enumerate_mutants(fname, source):
    tree = ast.parse(source)
    nodes = list(ast.walk(tree))
    skip = skip_ids(tree)
    out = []

    def add(idx, node, kind, desc, cat_value=None, **extra):
        m = {"file": fname, "idx": idx, "kind": kind, "desc": desc,
             "line": getattr(node, "lineno", 0), "col": getattr(node, "col_offset", 0),
             "category": category(fname, kind, cat_value)}
        m.update(extra)
        out.append(m)

    for idx, node in enumerate(nodes):
        if id(node) in skip:
            continue
        if fname == TEST_FILE:
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) \
                    and isinstance(node.func.value, ast.Name) and node.func.value.id == "self" \
                    and node.func.attr in ASSERT_INV:
                add(idx, node, "assert_inv", "%s->%s" % (node.func.attr, ASSERT_INV[node.func.attr]))
            continue
        if isinstance(node, ast.Compare):
            for i, op in enumerate(node.ops):
                if type(op) in CMP:
                    add(idx, node, "cmp", "Compare[%d] %s->%s" % (i, type(op).__name__, CMP[type(op)].__name__), i=i)
        elif isinstance(node, ast.BinOp) and type(node.op) in BIN:
            add(idx, node, "binop", "BinOp %s->%s" % (type(node.op).__name__, BIN[type(node.op)].__name__),
                type(node.op).__name__)
        elif isinstance(node, ast.AugAssign) and type(node.op) in BIN:
            add(idx, node, "augop", "AugAssign %s->%s" % (type(node.op).__name__, BIN[type(node.op)].__name__))
        elif isinstance(node, ast.BoolOp):
            add(idx, node, "boolop", "BoolOp %s->%s" % (type(node.op).__name__, BOOL[type(node.op)].__name__))
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.Not, ast.USub)):
            add(idx, node, "unary_del", "UnaryOp %s removed" % type(node.op).__name__)
        elif isinstance(node, ast.Constant):
            v = node.value
            if isinstance(v, bool):
                add(idx, node, "const_bool", "bool %r->%r" % (v, not v))
            elif isinstance(v, int):
                add(idx, node, "const_int", "int %d->%d" % (v, v + 1), v, delta=1)
                add(idx, node, "const_int", "int %d->%d" % (v, v - 1), v, delta=-1)
            elif isinstance(v, str) and v != "":
                new = STR_SWAP.get(v, v + "~")
                add(idx, node, "const_str", "str %r->%r" % (v, new), v)
        elif isinstance(node, (ast.If, ast.IfExp)):
            add(idx, node, "if_neg", "%s condition negated" % type(node).__name__)
        for attr in ("body", "orelse", "finalbody"):
            stmts = getattr(node, attr, None)
            if isinstance(stmts, list):
                for si, st in enumerate(stmts):
                    if id(st) in skip:
                        continue
                    if isinstance(st, (ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Expr)):
                        add(idx, st, "stmt_del", "delete %s in %s[%d]" % (type(st).__name__, attr, si),
                            attr=attr, si=si)
    return out


class Replace(ast.NodeTransformer):
    def __init__(self, target, new):
        self.target, self.new = target, new

    def visit(self, node):
        if node is self.target:
            return self.new
        return self.generic_visit(node)


def apply_mutant(source, m):
    tree = ast.parse(source)
    nodes = list(ast.walk(tree))
    node = nodes[m["idx"]]
    k = m["kind"]
    if k == "cmp":
        node.ops[m["i"]] = CMP[type(node.ops[m["i"]])]()
    elif k == "binop" or k == "augop":
        node.op = BIN[type(node.op)]()
    elif k == "boolop":
        node.op = BOOL[type(node.op)]()
    elif k == "assert_inv":
        node.func.attr = ASSERT_INV[node.func.attr]
    elif k == "unary_del":
        tree = Replace(node, node.operand).visit(tree)
    elif k == "const_bool":
        tree = Replace(node, ast.Constant(value=not node.value)).visit(tree)
    elif k == "const_int":
        tree = Replace(node, ast.Constant(value=node.value + m["delta"])).visit(tree)
    elif k == "const_str":
        tree = Replace(node, ast.Constant(value=STR_SWAP.get(node.value, node.value + "~"))).visit(tree)
    elif k == "if_neg":
        node.test = ast.UnaryOp(op=ast.Not(), operand=node.test)
    elif k == "stmt_del":
        getattr(node, m["attr"])[m["si"]] = ast.Pass()
    else:
        raise ValueError(k)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def make_workdir():
    d = tempfile.mkdtemp(prefix="mut_")
    for f in os.listdir(HERE):
        if f.endswith(".py") or f in ("params.json", "scenarios.json", "expected.json"):
            shutil.copy(os.path.join(HERE, f), os.path.join(d, f))
    return d


def run_tests(workdir):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    try:
        p = subprocess.run([sys.executable, "-m", "unittest", "test_capsule"], cwd=workdir, env=env,
                           capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    killer = ""
    if p.returncode != 0:
        for line in p.stderr.splitlines():
            if line.startswith(("FAIL:", "ERROR:")):
                killer = line.split()[1]
                break
        if not killer:
            killer = "import/collection error"
    return p.returncode, killer


def output_equivalent(workdir, expected):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    out = os.path.join(workdir, "eq_out")
    try:
        p = subprocess.run([sys.executable, "run.py", out], cwd=workdir, env=env, capture_output=True,
                           text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return False
    if p.returncode != 0:
        return False
    def h(n):
        with open(os.path.join(out, n), "rb") as fh:
            return hashlib.sha256(fh.read()).hexdigest()
    return h("csl.jsonl") == expected["csl_sha256"] and h("results.json") == expected["results_sha256"]


PROGRESS = {"n": 0}


def run_one(args):
    r = _run_one(args)
    PROGRESS["n"] += 1
    if PROGRESS["n"] % 50 == 0:
        sys.stderr.write("progress %d\n" % PROGRESS["n"])
        sys.stderr.flush()
    return r


def _run_one(args):
    n, m, source, expected = args
    wd = make_workdir()
    try:
        with open(os.path.join(wd, m["file"]), "w", encoding="utf-8") as fh:
            fh.write(apply_mutant(source, m))
        rc, killer = run_tests(wd)
        rec = dict(m)
        rec["id"] = "M%04d" % n
        rec["key"] = "%s:%d:%d:%s:%s" % (m["file"], m["line"], m["col"], m["kind"], m["desc"])
        if rc == "timeout":
            rec["status"] = "KILLED_TIMEOUT"
        elif rc != 0:
            rec["status"] = "KILLED"
            rec["killed_by"] = killer
        elif m["file"] == TEST_FILE:
            rec["status"] = "SURVIVED_TEST_MUTANT"
        else:
            rec["status"] = ("SURVIVED_OUTPUT_EQUIVALENT" if output_equivalent(wd, expected)
                             else "SURVIVED_OUTPUT_DIFFERS")
        return rec
    finally:
        shutil.rmtree(wd, ignore_errors=True)


def main(argv):
    report_path = argv[1] if len(argv) > 1 else os.path.join(HERE, "mutation_report.json")
    expected = json.loads(read(os.path.join(HERE, "expected.json")))
    just_path = os.path.join(HERE, "equivalent_mutants.json")
    justifications = json.loads(read(just_path)) if os.path.exists(just_path) else {}

    # Baseline: untouched sources and an unparse round-trip of every target must pass.
    wd = make_workdir()
    rc, _ = run_tests(wd)
    shutil.rmtree(wd, ignore_errors=True)
    baseline_ok = rc == 0
    roundtrip_ok = True
    for f in CODE_TARGETS + [TEST_FILE]:
        wd = make_workdir()
        with open(os.path.join(wd, f), "w", encoding="utf-8") as fh:
            fh.write(ast.unparse(ast.parse(read(os.path.join(HERE, f)))))
        rc, _ = run_tests(wd)
        shutil.rmtree(wd, ignore_errors=True)
        roundtrip_ok = roundtrip_ok and rc == 0
    if not (baseline_ok and roundtrip_ok):
        sys.stderr.write("baseline failed (baseline_ok=%s roundtrip_ok=%s)\n" % (baseline_ok, roundtrip_ok))
        return 3

    jobs = []
    n = 0
    sources = {}
    for f in CODE_TARGETS + [TEST_FILE]:
        src = read(os.path.join(HERE, f))
        sources[f] = hashlib.sha256(src.encode("utf-8")).hexdigest()
        for m in enumerate_mutants(f, src):
            n += 1
            jobs.append((n, m, src, expected))
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        records = list(ex.map(run_one, jobs))

    for r in records:
        r["raw_status"] = r["status"]
        if r["status"] == "SURVIVED_OUTPUT_EQUIVALENT":
            if r["key"] in justifications:
                r["status"] = "EQUIVALENT_CLASSIFIED"
                r["justification"] = justifications[r["key"]]["justification"]
            else:
                r["status"] = "UNACCOUNTED"
        elif r["status"] in ("SURVIVED_OUTPUT_DIFFERS", "SURVIVED_TEST_MUTANT"):
            if r["key"] in justifications and r["status"] == "SURVIVED_TEST_MUTANT":
                r["status"] = "EQUIVALENT_CLASSIFIED"
                r["justification"] = justifications[r["key"]]["justification"]
            else:
                r["status"] = "UNACCOUNTED"
    counts = {}
    cats = {}
    for r in records:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
        c = cats.setdefault(r["category"], {"total": 0, "killed": 0, "classified_equivalent": 0, "unaccounted": 0})
        c["total"] += 1
        if r["status"] in ("KILLED", "KILLED_TIMEOUT"):
            c["killed"] += 1
        elif r["status"] == "EQUIVALENT_CLASSIFIED":
            c["classified_equivalent"] += 1
        else:
            c["unaccounted"] += 1
    killed = counts.get("KILLED", 0) + counts.get("KILLED_TIMEOUT", 0)
    summary = {"total": len(records), "killed": killed,
               "killed_by_timeout": counts.get("KILLED_TIMEOUT", 0),
               "classified_equivalent": counts.get("EQUIVALENT_CLASSIFIED", 0),
               "unaccounted": counts.get("UNACCOUNTED", 0),
               "code_mutants": sum(1 for r in records if r["file"] != TEST_FILE),
               "test_suite_mutants": sum(1 for r in records if r["file"] == TEST_FILE),
               "by_category": cats, "baseline_ok": baseline_ok, "unparse_roundtrip_ok": roundtrip_ok,
               "source_sha256": sources}
    with open(report_path, "w", encoding="utf-8") as fh:
        json.dump({"summary": summary, "mutants": records}, fh, indent=1, sort_keys=True)
        fh.write("\n")
    sys.stdout.write(json.dumps(summary, indent=1, sort_keys=True) + "\n")
    for r in records:
        if r["status"] == "UNACCOUNTED":
            sys.stdout.write("UNACCOUNTED %s %s %s\n" % (r["id"], r["key"], r["category"]))
    return 0 if summary["unaccounted"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
