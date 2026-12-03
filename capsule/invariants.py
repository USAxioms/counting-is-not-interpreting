"""Verification invariants. Kept separate from CSL scratchpad state updates."""

from wad import WAD

VERDICTS = ("FALSIFIED", "BOUNDED", "HOLDS")
VERDICT_CODE = {"FALSIFIED": 2, "BOUNDED": 1, "HOLDS": 0}


def conservation(ws):
    return sum(ws) == WAD


def bounded(ws):
    return all(0 <= w <= WAD for w in ws)


def verdict_valid(v):
    return v in VERDICTS


def int_range(values, bound):
    return all(isinstance(v, int) and -bound <= v <= bound for v in values)


def interval_ordered(lo, hi):
    return lo <= hi


def width_nonincreasing(prev_width, width):
    return width <= prev_width


def gap_nonincreasing(prev_gap, gap):
    return gap <= prev_gap


def status(checks):
    """checks: list of (name, bool). Returns 'PASS' or 'FAIL:<names>'."""
    failed = [name for name, ok in checks if not ok]
    if failed:
        return "FAIL:" + ",".join(failed)
    return "PASS"
