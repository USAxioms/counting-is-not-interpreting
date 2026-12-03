"""Capsule entry point. Deterministic: no timestamps, no randomness, no environment dependence in outputs."""

import hashlib
import json
import os
import sys

import csl
import r3

SOURCES = ["params.json", "scenarios.json", "wad.py", "csl.py", "invariants.py",
           "counterexamples.py", "r3.py", "run.py"]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


def dump_json(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("ascii")


def build(base_dir, out_dir, extra_inputs=()):
    """Run the capsule and write csl.jsonl, results.json, manifest.json into out_dir.

    extra_inputs: paths (e.g. the manuscript PDF) hashed before and after the run to prove they are untouched.
    """
    with open(os.path.join(base_dir, "params.json"), "r", encoding="utf-8") as fh:
        params = json.load(fh)
    with open(os.path.join(base_dir, "scenarios.json"), "r", encoding="utf-8") as fh:
        scenarios = json.load(fh)
    before = {os.path.basename(p): sha256_file(p) for p in extra_inputs}
    out = r3.run(scenarios, params)
    os.makedirs(out_dir, exist_ok=True)
    csl_bytes = csl.dumps_lines(out["entries"])
    res_bytes = dump_json(out["results"])
    with open(os.path.join(out_dir, "csl.jsonl"), "wb") as fh:
        fh.write(csl_bytes)
    with open(os.path.join(out_dir, "results.json"), "wb") as fh:
        fh.write(res_bytes)
    after = {os.path.basename(p): sha256_file(p) for p in extra_inputs}
    manifest = {
        "inputs": {name: sha256_file(os.path.join(base_dir, name)) for name in SOURCES},
        "external_inputs_before": before,
        "external_inputs_after": after,
        "external_inputs_untouched": before == after,
        "outputs": {"csl.jsonl": hashlib.sha256(csl_bytes).hexdigest(),
                    "results.json": hashlib.sha256(res_bytes).hexdigest()},
        "ledger_head": out["head"],
        "entry_count": len(out["entries"]),
        "status": out["results"]["status"],
    }
    with open(os.path.join(out_dir, "manifest.json"), "wb") as fh:
        fh.write(dump_json(manifest))
    return manifest


def main(argv):
    base = os.path.dirname(os.path.abspath(__file__))
    if len(argv) < 2:
        sys.stderr.write("usage: run.py OUT_DIR [INPUT_FILE ...]\n")
        return 2
    manifest = build(base, argv[1], argv[2:])
    sys.stdout.write(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    return 0 if manifest["external_inputs_untouched"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
