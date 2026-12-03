"""Russell Recursive Refinement (R3): ANALYZE -> REFINE -> VALIDATE -> ITERATE, logged to the CSL."""

import counterexamples
import csl
import invariants
import wad
from wad import WAD

DECISION = {"CONTINUE": 0, "FIXED_POINT": 1, "REJECTED": 2, "CYCLE": 3, "MAX_CYCLES": 4}


def run(scenarios, params):
    if params["scale_exp"] != wad.SCALE_EXP:
        raise ValueError("scale mismatch between params and wad")
    ledger = csl.CSL()
    state = {"n": 0, "prev": "ROOT"}

    def emit(cycle, phase, binding, values, checks):
        state["n"] += 1
        sid = "S%04d" % state["n"]
        inv = invariants.status(checks)
        ledger.append(sid, cycle, state["prev"], phase, binding,
                      {name: str(v) for name, v in values}, inv)
        state["prev"] = sid
        return inv

    bound = params["int_bound"]
    verdicts = {}
    ce_out = {}

    # ANALYZE counterexamples, REFINE their boundary metrics by bisection, VALIDATE each step.
    for ce_id, fn in counterexamples.ALL:
        r = fn(scenarios[ce_id])
        verdicts[ce_id] = r["verdict"]
        values = list(r["values"]) + [("verdict_code", invariants.VERDICT_CODE[r["verdict"]])]
        checks = [("verdict_valid", invariants.verdict_valid(r["verdict"])),
                  ("int_range", invariants.int_range([v for _, v in values], bound)),
                  ("witness_valid", all(ok for _, ok in r["witness"]))]
        inv = emit(0, "ANALYZE", ce_id, values, checks)
        ce_out[ce_id] = {"verdict": r["verdict"], "inv": inv,
                         "values": {name: {"raw": str(v), "wad18": wad.fmt(v)} for name, v in values}}
        trace = r["trace"]
        if trace:
            prev_w = trace[0][1] - trace[0][0]
            for i, (lo, hi) in enumerate(trace):
                width = hi - lo
                checks = [("interval_ordered", invariants.interval_ordered(lo, hi)),
                          ("width_nonincreasing", invariants.width_nonincreasing(prev_w, width))]
                if i == len(trace) - 1:
                    checks.append(("converged_width_1", width == 1))
                emit(0, "REFINE", ce_id, [("step_n", i), ("lo", lo), ("hi", hi), ("width_n", width)], checks)
                prev_w = width

    # Critique-element weights: evidence -> target -> damped refinement to a fixed point.
    elements = params["element_ids"]
    n = len(elements)
    vw = params["verdict_weight"]
    f = []
    for e in elements:
        total = 0
        for ce_id, els in sorted(params["ce_elements"].items()):
            if e in els:
                total += vw[verdicts[ce_id]]
        f.append(total)
    t = wad.allocate(WAD, f)
    w = wad.allocate(WAD, [1] * n)
    alpha = wad.parse(params["alpha"])
    gap_l1 = wad.l1(t, w)
    init_vals = ([("f_" + e, fi) for e, fi in zip(elements, f)]
                 + [("t_" + e, ti) for e, ti in zip(elements, t)]
                 + [("w_" + e, wi) for e, wi in zip(elements, w)] + [("gap_l1", gap_l1)])
    emit(0, "ANALYZE", "W", init_vals,
         [("conservation_t", invariants.conservation(t)), ("conservation_w", invariants.conservation(w)),
          ("bounded_t", invariants.bounded(t)), ("bounded_w", invariants.bounded(w))])

    seen = {tuple(w)}
    final_status = "MAX_CYCLES"
    cycles_run = 0
    for cycle in range(1, params["max_cycles"] + 1):
        gaps = [ti - wi for ti, wi in zip(t, w)]
        steps = [wad.mul(g, alpha, wad.TRUNC) for g in gaps]
        w2 = [a + b for a, b in zip(w, steps)]
        resid = WAD - sum(w2)
        if resid != 0:
            j = max(range(n), key=lambda i: (abs(gaps[i]), -i))
            w2[j] += resid
        delta = wad.l1(w2, w)
        gap2 = wad.l1(t, w2)
        checks = [("conservation", invariants.conservation(w2)), ("bounded", invariants.bounded(w2)),
                  ("gap_nonincreasing", invariants.gap_nonincreasing(gap_l1, gap2))]
        ok = all(c for _, c in checks)
        cycles_run = cycle
        if not ok:
            decision = "REJECTED"
        else:
            if delta == 0:
                decision = "FIXED_POINT"
            elif tuple(w2) in seen:
                decision = "CYCLE"
            else:
                decision = "CONTINUE"
        vals = ([("w_" + e, wi) for e, wi in zip(elements, w2)]
                + [("delta", delta), ("gap_l1", gap2), ("resid", resid), ("decision", DECISION[decision])])
        emit(cycle, "ITERATE", "W", vals, checks)
        if not ok:
            final_status = "REJECTED_UNRESOLVED"
            break
        w = w2
        gap_l1 = gap2
        seen.add(tuple(w))
        if decision == "FIXED_POINT":
            final_status = "FIXED_POINT"
            break
        if decision == "CYCLE":
            final_status = "BOUNDED_CYCLE"
            break

    final_vals = [("w_" + e, wi) for e, wi in zip(elements, w)] + [("cycles_n", cycles_run), ("gap_l1", gap_l1)]
    emit(cycles_run, "VALIDATE", "FINAL", final_vals,
         [("conservation", invariants.conservation(w)), ("bounded", invariants.bounded(w)),
          ("terminal_state_defined", final_status in ("FIXED_POINT", "BOUNDED_CYCLE", "REJECTED_UNRESOLVED", "MAX_CYCLES"))])

    ok_chain, head = csl.verify(ledger.entries)
    results = {
        "counterexamples": ce_out,
        "elements": elements,
        "evidence_f": {e: str(fi) for e, fi in zip(elements, f)},
        "target": {e: wad.fmt(ti) for e, ti in zip(elements, t)},
        "final_weights": {e: wad.fmt(wi) for e, wi in zip(elements, w)},
        "final_weights_sum": wad.fmt(sum(w)),
        "cycles": cycles_run,
        "status": final_status,
        "chain_verified": ok_chain,
        "ledger_head": head,
        "entry_count": len(ledger.entries),
        "all_invariants_pass": all(e["inv"] == "PASS" for e in ledger.entries),
    }
    return {"entries": ledger.entries, "head": ledger.head, "results": results}

