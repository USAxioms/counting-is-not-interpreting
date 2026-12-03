"""Ten falsifiable counterexamples / boundary probes against Hacohen & Elkin-Koren (2026).

All decisions use WAD-18 integers. The only floating-point use is ieee_contrast(), whose results are
recorded as evidence and never feed a verdict or an invariant.
"""

import wad
from wad import WAD, FLOOR, HALF_UP

P = wad.parse


def smallest_true(pred, lo, hi):
    """Bisection on integers. Requires pred(lo) False and pred(hi) True. Returns (hi, trace)."""
    trace = [(lo, hi)]
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid):
            hi = mid
        else:
            lo = mid
        trace.append((lo, hi))
    return hi, trace


def ieee_contrast(kind, *args):
    """IEEE-754 contrast evidence only (1/0). Never used for a decision."""
    if kind == "sum":
        term = float(args[0])
        total = 0.0
        for _ in range(args[1]):
            total += term
        return int(total == 1.0)
    if kind == "tie":
        return int((float(args[0]) - float(args[2])) == (float(args[1]) + float(args[2])))
    if kind == "ge":
        return int(float(args[0]) + float(args[1]) >= float(args[2]))
    raise ValueError(kind)


def _verdict_two(a, b):
    if a and b:
        return "FALSIFIED"
    if a or b:
        return "BOUNDED"
    return "HOLDS"


def ce01(S):
    """Signal vs. doctrine: deviation from a model benchmark is neither necessary nor sufficient for a Restatement 356 penalty."""
    b, c, loss = P(S["benchmark"]), P(S["clause"]), P(S["est_loss"])
    tau = P(S["tau_dev"])
    c2, loss2 = P(S["clause2"]), P(S["est_loss2"])
    dev1 = wad.div(c, b, HALF_UP) - WAD
    dev2 = wad.div(c2, b, HALF_UP) - WAD
    flag1 = abs(dev1) > tau
    flag2 = abs(dev2) > tau
    reasonable1 = c <= loss
    penalty2 = c2 > loss2
    disagree1 = flag1 and reasonable1
    disagree2 = (not flag2) and penalty2

    def pred(x):
        return abs(wad.div(x, b, HALF_UP) - WAD) > tau

    c_star, trace = smallest_true(pred, b, 2 * b)
    return {
        "id": "CE01",
        "verdict": _verdict_two(disagree1, disagree2),
        "values": [("dev1", dev1), ("dev2", dev2), ("c_star", c_star),
                   ("flag1", int(flag1)), ("reasonable1", int(reasonable1)),
                   ("flag2", int(flag2)), ("penalty2", int(penalty2))],
        "witness": [("tau_pos", tau > 0), ("bench_pos", b > 0), ("cstar_above_b", c_star > b)],
        "trace": trace,
    }


def ce02(S):
    """Single-pair cosine margin (tomato/vegetable 0.57 vs fruit 0.543) flips under bounded embedding perturbation."""
    veg, fruit = P(S["sim_veg"]), P(S["sim_fruit"])
    margin = veg - fruit
    half = wad.div_round(margin, 2, FLOOR)

    def decide(eps):
        a, b = veg - eps, fruit + eps
        if a > b:
            return "VEG"
        if a < b:
            return "FRUIT"
        return "TIE"

    base = decide(0) == "VEG"
    under = decide(P(S["eps_under"])) == "VEG"
    tie = decide(half) == "TIE"
    over = decide(P(S["eps_over"])) == "FRUIT"
    eps_flip, trace = smallest_true(lambda e: decide(e) != "VEG", 0, margin)
    verdict = "BOUNDED" if base else "FALSIFIED"
    return {
        "id": "CE02",
        "verdict": verdict,
        "values": [("margin", margin), ("half_margin", half), ("eps_flip", eps_flip),
                   ("base_veg", int(base)), ("under_veg", int(under)),
                   ("tie_at_half", int(tie)), ("over_fruit", int(over)),
                   ("ieee_tie_equal", ieee_contrast("tie", S["sim_veg"], S["sim_fruit"], "0.0135"))],
        "witness": [("margin_pos", margin > 0), ("bisect_equals_half", eps_flip == half), ("tie_at_half", tie), ("over_flips", over)],
        "trace": trace,
    }


def ce03(S):
    """Weight conservation (1/3 splits) and the undefined majority-threshold rule at exactly 0.5."""
    n = S["n_models"]
    w_naive = wad.ratio(1, n, FLOOR)
    naive_sum = n * w_naive
    alloc = wad.allocate(WAD, [1] * n)
    tau = P(S["tau_majority"])
    share4 = wad.ratio(S["n4_yes"], S["n4_models"], HALF_UP)
    ge = share4 >= tau
    gt = share4 > tau
    violated = naive_sum != WAD
    ambiguous = ge != gt
    verdict = "BOUNDED" if (violated or ambiguous) else "HOLDS"
    return {
        "id": "CE03",
        "verdict": verdict,
        "values": [("w_naive", w_naive), ("naive_sum", naive_sum), ("alloc_first", alloc[0]),
                   ("alloc_sum", sum(alloc)), ("share4", share4),
                   ("rule_ge", int(ge)), ("rule_gt", int(gt)), ("naive_violation", int(violated))],
        "witness": [("alloc_conserves", sum(alloc) == WAD), ("alloc_bounded", all(0 <= a <= WAD for a in alloc))],
        "trace": None,
    }


def ce04(S):
    """Temporal anchoring: ordinary-meaning verdict flips between filing-date and training-cutoff corpora; stale shares (judges 3%)."""
    tau = P(S["tau_ordinary"])
    s_f, s_c = P(S["share_filing"]), P(S["share_cutoff"])
    ord_f = s_f > tau
    ord_c = s_c > tau
    flips = ord_f != ord_c
    real_lb = wad.ratio(S["real_num"], S["real_den"], FLOOR)
    err = real_lb - P(S["model_share_women_judges"])
    exceeds = abs(err) > P(S["tol"])
    return {
        "id": "CE04",
        "verdict": _verdict_two(flips, exceeds),
        "values": [("share_filing", s_f), ("share_cutoff", s_c), ("real_lower_bound", real_lb),
                   ("judge_err", err), ("ord_filing", int(ord_f)), ("ord_cutoff", int(ord_c)),
                   ("err_exceeds_tol", int(exceeds))],
        "witness": [("shares_bounded", 0 <= s_f <= WAD and 0 <= s_c <= WAD), ("lb_bounded", 0 <= real_lb <= WAD)],
        "trace": None,
    }


def ce05(S):
    """Reporting bias: text frequency (eyes vs spleen, ratio 625) is not prevalence."""
    e, s = S["count_eyes"], S["count_spleen"]
    share = wad.ratio(e, e + s, HALF_UP)
    err = share - P(S["true_share"])
    exceeds = abs(err) > P(S["tol"])
    return {
        "id": "CE05",
        "verdict": "FALSIFIED" if exceeds else "HOLDS",
        "values": [("share_eyes", share), ("freq_err", err), ("ratio_x", wad.ratio(e, s, HALF_UP)),
                   ("err_exceeds_tol", int(exceeds))],
        "witness": [("share_bounded", 0 <= share <= WAD), ("counts_pos", e > 0 and s > 0)],
        "trace": None,
    }


def ce06(S):
    """Long tail: each variant looks 'original' at token level while the class is generic."""
    k, p = S["variants"], P(S["variant_p"])
    class_p = k * p
    variant_flag = p < P(S["tau_original"])
    class_generic = class_p >= P(S["tau_generic"])
    return {
        "id": "CE06",
        "verdict": "FALSIFIED" if (variant_flag and class_generic) else "HOLDS",
        "values": [("class_p", class_p), ("variant_p", p), ("variant_flag", int(variant_flag)),
                   ("class_generic", int(class_generic))],
        "witness": [("class_le_one", class_p <= WAD), ("variant_pos", p > 0)],
        "trace": None,
    }


def ce07(S):
    """Small-sample bound: 3 of 3 identical runs cannot establish a mode probability above one half at alpha=0.05."""
    alpha, tau = P(S["alpha"]), P(S["tau_major"])
    n = S["n"]
    p_lower = wad.wad_root(alpha, n)
    p_lower_10 = wad.wad_root(alpha, 10)
    p_lower_1 = wad.wad_root(alpha, 1)
    min_n = 0
    for m in range(1, S["max_n"] + 1):
        if wad.wad_root(alpha, m) > tau:
            min_n = m
            break
    supported = p_lower > tau
    return {
        "id": "CE07",
        "verdict": "HOLDS" if supported else "BOUNDED",
        "values": [("p_lower", p_lower), ("p_lower_10", p_lower_10), ("min_n", min_n),
                   ("supported", int(supported))],
        "witness": [("monotone", p_lower_1 <= p_lower <= p_lower_10), ("min_n_found", min_n > 0)],
        "trace": None,
    }


def ce08(S):
    """Exact weights vs IEEE-754 accumulation drift."""
    term = P(S["term"])
    total = 0
    for _ in range(S["n_terms"]):
        total += term
    exact = total == WAD
    f_exact = ieee_contrast("sum", S["term"], S["n_terms"])
    return {
        "id": "CE08",
        "verdict": "BOUNDED" if (exact and not f_exact) else "HOLDS",
        "values": [("wad_sum", total), ("wad_exact", int(exact)), ("ieee_sum_exact", f_exact)],
        "witness": [("term_pos", term > 0)],
        "trace": None,
    }


def ce09(S):
    """Prompt-variance fragility: one prompt flip moves the share by more than the margin to the threshold."""
    n, yes, tau = S["n_prompts"], S["yes"], P(S["tau"])
    share = wad.ratio(yes, n, HALF_UP)
    margin = abs(share - tau)
    gran = wad.ratio(1, n, HALF_UP)
    flipped = wad.ratio(yes - 1, n, HALF_UP)
    fragile = gran > margin
    differs = (share > tau) != (flipped > tau)
    return {
        "id": "CE09",
        "verdict": "FALSIFIED" if (fragile and differs) else "HOLDS",
        "values": [("share", share), ("margin", margin), ("granularity", gran), ("flipped_share", flipped),
                   ("fragile", int(fragile)), ("decision_differs", int(differs))],
        "witness": [("yes_le_n", 0 <= yes <= n), ("share_bounded", 0 <= share <= WAD)],
        "trace": None,
    }


def ce10(S):
    """Presumption trigger at the exact cutoff: >= vs > and float accumulation disagree."""
    tau = P(S["tau_burden"])
    signal = wad.ratio(S["yes"], S["total"], HALF_UP)
    ge = signal >= tau
    gt = signal > tau
    wad_sum_ge = P(S["float_a"]) + P(S["float_b"]) >= tau
    return {
        "id": "CE10",
        "verdict": "BOUNDED" if ge != gt else "HOLDS",
        "values": [("signal", signal), ("rule_ge", int(ge)), ("rule_gt", int(gt)),
                   ("wad_sum_ge", int(wad_sum_ge)),
                   ("ieee_sum_ge", ieee_contrast("ge", S["float_a"], S["float_b"], S["tau_burden"]))],
        "witness": [("signal_bounded", 0 <= signal <= WAD)],
        "trace": None,
    }


ALL = [("CE01", ce01), ("CE02", ce02), ("CE03", ce03), ("CE04", ce04), ("CE05", ce05),
       ("CE06", ce06), ("CE07", ce07), ("CE08", ce08), ("CE09", ce09), ("CE10", ce10)]
