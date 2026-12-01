"""Upper price of the short prime by suffix records of its harmonic discrepancy.

For example, run python -B nov30-record-primes.py 52.25 52.5.
Add --compact to use the ordinary cutoff and seven analytic tail points.
Only standard-library modules and the adjacent radial proof are used.
The finite prime list contributes one reciprocal prefix per prime.
"""
from bisect import bisect_right
from functools import cache
from importlib import import_module
from math import isqrt
from sys import argv

radial = import_module("nov30-radial")
B, I, Q = radial.B, radial.I, radial.Q
CAP = 20_000


@cache
def harmonic_records(cap=CAP):
    composite = bytearray(cap + 1)
    for p in range(2, isqrt(cap) + 1):
        if not composite[p]:
            composite[p*p::p] = bytes([1]) * ((cap - p*p) // p + 1)
    primes = [p for p in range(2, cap + 1) if not composite[p]]
    prefixes, logs, heights = [], [], []
    harmonic = B(0)
    for p in primes:
        harmonic += B(1)/p
        log_p = B(p).log()
        prefixes.append(harmonic)
        logs.append(log_p)
        heights.append((harmonic - log_p.log()).hi)
    log_cap = B(cap).log()
    tail = B(".26157") + B(max((2*(-log_cap/2).exp()/log_cap).hi,
                                B(".000222").hi))
    after = tail.hi
    records = []
    for j in reversed(range(len(primes))):
        if heights[j] <= after:
            continue
        # From the crossing on, H(t) <= the upper suffix height after p.
        # It also holds from the very next prime, independently of the crossing.
        crossing = (B(prefixes[j].hi) - B(after)).exp().hi
        next_log = logs[j+1].hi if j+1 < len(primes) else log_cap.hi
        refund_at = max(logs[j].hi, min(crossing, next_log))
        records.append((primes[j], heights[j], after, refund_at))
        after = heights[j]
    records.reverse()
    return primes, prefixes, records, tuple(p for p, *_ in records), tail.hi


@cache
def analytic_tail_drops(cap):
    """Known harmonic envelope drops, requiring no further primes."""
    endpoint = cap
    floor_height = (B(".26157") + B(".000222")).hi
    before = harmonic_records(cap)[-1]
    drops = []
    while before > floor_height:
        endpoint *= 2
        log_endpoint = B(endpoint).log()
        error = max((2*(-log_endpoint/2).exp()/log_endpoint).hi,
                    B(".000222").hi)
        after = (B(".26157") + B(error)).hi
        assert after <= before
        drops.append((log_endpoint.hi, before, after))
        before = after
    return drops


def _price(left, right, cap, tail_drops):
    left, right = map(Q, (left, right))
    assert Q("42.83") <= left <= right <= 90
    start = I(3*left/32)
    cutoff = start.exp()
    assert int(cutoff.lo) == int(cutoff.hi)
    end = int(cutoff.lo)
    assert end < cap
    primes, prefixes, records, record_primes, tail = harmonic_records(cap)
    start_harmonic = prefixes[bisect_right(primes, end)-1]
    first = bisect_right(record_primes, end)
    height = records[first][1] if first < len(records) else tail
    atom = B(height) - start_harmonic + start.log()
    atom = B(max(0, atom.lo), max(0, atom.hi))

    knots = tuple(sorted(radial.kernel()))
    c, b = radial.c, radial.b
    phase = (1 + c/(3*(b-c)), -1/(3*right*(b-c)))
    assert B(cap).log().hi < I(c*right).lo
    price = (atom * radial.value(right, start, knots)
             + radial.integrate_piece(right, start, I(c*right), knots, (1, 0))
             + radial.integrate_piece(right, I(c*right), I(b*right), knots[:2], phase)
             + radial.integrate_piece(right, I(b*right), I(radial.w*right),
                                      knots[:1], (Q(2, 3), 0)))
    refunds = B(0)
    for _, before, after, refund_at in records[first:]:
        refunds += (B(before) - B(after)) * radial.value(right, B(refund_at), knots)
    for refund_at, before, after in tail_drops:
        assert refund_at < I(c*right).lo
        refunds += (B(before) - B(after)) * radial.value(right, B(refund_at), knots)
    # The Abel inequality is applied to the decreasing physical kernel.
    # Its price at each negative atom is at least this multiple of the polynomial.
    return price - I((1-radial.loss)**2)*refunds


def principal(left, right):
    """Original 20000 cutoff, without the analytic tail rebates."""
    return _price(left, right, CAP, ())


def principal_compact(left, right):
    """Cutoff 4617, with seven record drops from the explicit tail bound."""
    cap = 4617
    return _price(left, right, cap, analytic_tail_drops(cap))


if __name__ == "__main__":
    arguments = list(argv[1:])
    compact = "--compact" in arguments
    if compact:
        arguments.remove("--compact")
    left, right = arguments
    result = (principal_compact if compact else principal)(left, right)
    print(left, right, result.hi)
