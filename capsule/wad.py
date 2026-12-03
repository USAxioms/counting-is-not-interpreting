"""WAD-18: exact integer fixed-point arithmetic scaled by 10**18.

Every operation takes an explicit rounding mode. No floating point is used here.
"""

SCALE_EXP = 18
WAD = 10 ** SCALE_EXP

FLOOR = "floor"
CEIL = "ceil"
TRUNC = "trunc"
HALF_UP = "half_up"
MODES = (FLOOR, CEIL, TRUNC, HALF_UP)


def parse(text):
    """Parse an exact decimal string (<= 18 fractional digits) into a WAD integer."""
    if not isinstance(text, str):
        raise TypeError("parse expects str")
    s = text.strip()
    neg = s.startswith("-")
    if neg or s.startswith("+"):
        s = s[1:]
    whole, _sep, frac = s.partition(".")
    if not (whole + frac).isdigit():
        raise ValueError("bad decimal: %r" % text)
    if len(frac) > SCALE_EXP:
        raise ValueError("too many fractional digits: %r" % text)
    v = int(whole or "0") * WAD + int(frac.ljust(SCALE_EXP, "0") or "0")
    return -v if neg else v


def fmt(x):
    """Format a WAD integer as a decimal string with exactly 18 fractional digits."""
    sign = "-" if x < 0 else ""
    w, f = divmod(abs(x), WAD)
    return "%s%d.%018d" % (sign, w, f)


def div_round(n, d, mode):
    """Integer n/d with an explicit rounding mode (floor, ceil, trunc, half_up=half away from zero)."""
    if d == 0:
        raise ZeroDivisionError("div_round by zero")
    if d < 0:
        n, d = -n, -d
    q, r = divmod(n, d)
    if r == 0:
        return q
    if mode == FLOOR:
        return q
    if mode == CEIL:
        return q + 1
    if mode == TRUNC:
        return q if n > 0 else q + 1
    if mode == HALF_UP:
        t = 2 * r
        if n > 0:
            return q + 1 if t >= d else q
        return q + 1 if t > d else q
    raise ValueError("unknown rounding mode: %r" % (mode,))


def mul(a, b, mode):
    return div_round(a * b, WAD, mode)


def div(a, b, mode):
    return div_round(a * WAD, b, mode)


def ratio(n, d, mode):
    """WAD value of the integer ratio n/d."""
    return div_round(n * WAD, d, mode)


def iroot(x, n):
    """Floor of the n-th root of a non-negative integer x (exact, binary search)."""
    if x < 0 or n < 1:
        raise ValueError("iroot domain")
    if x < 2:
        return x
    lo, hi = 0, 1
    while hi ** n <= x:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** n <= x:
            lo = mid
        else:
            hi = mid
    return lo


def wad_root(a, n):
    """Floor of the n-th root of a WAD value, as a WAD value."""
    if a < 0:
        raise ValueError("wad_root domain")
    return iroot(a * WAD ** (n - 1), n)


def allocate(total, weights):
    """Largest-remainder allocation of an integer total in proportion to non-negative integer weights.

    Shares sum exactly to total; leftover units go to the largest remainders, ties to the lowest index.
    """
    if total < 0 or not weights or any(w < 0 for w in weights):
        raise ValueError("allocate domain")
    s = sum(weights)
    if s == 0:
        raise ValueError("allocate zero weights")
    base = [total * w // s for w in weights]
    rem = [total * w % s for w in weights]
    left = total - sum(base)
    order = sorted(range(len(weights)), key=lambda i: (-rem[i], i))
    for i in order[:left]:
        base[i] += 1
    return base


def l1(a, b):
    if len(a) != len(b):
        raise ValueError("l1 length mismatch")
    return sum(abs(x - y) for x, y in zip(a, b))
