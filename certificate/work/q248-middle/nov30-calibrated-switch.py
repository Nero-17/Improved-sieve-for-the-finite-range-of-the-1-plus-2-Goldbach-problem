"""Complete R015 switched price with the closed radial and a single short-prime chord.

price(left, right) accepts any rational subinterval of [42.83,90], independently
of the published certificate. The result's "total" is an upper-rounded decimal.
An excessively wide interval is split only when a frozen radius guard requires it.
"""
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
from functools import cache
from importlib import import_module
from pathlib import Path
from unittest.mock import patch
import sys

folder = Path(__file__).resolve().parent
source = folder.parent / "unified-chen-20261127"
if not source.is_dir():
    source = folder / "work/unified-chen-20261127"
sys.path.insert(0, str(source))
cover = import_module("r015-one-cover")
ramp = cover.principal
B, I = ramp.B, ramp.I


def as_fraction(x):
    return x if isinstance(x, Fraction) else Fraction(str(x))


def lower(bound):
    return str(bound.lo.quantize(Decimal("0.000000000001"), rounding=ROUND_FLOOR))


@cache
def chord_moments():
    """The two endpoint weights have integrals A-B/r with fixed A and B."""
    left, right = {}, {}
    for k in range(2, 8):
        end = I(-4 * k).exp()
        left[k] = (4*k - 1 + end) / (4*k*k)
        right[k] = (1 - (4*k+1)*end) / (4*k*k)
    def pair(weight):
        main = weight[2] - weight[3]
        deduction = sum(((weight[j+2] - weight[j+3]) / j for j in range(1,5)), B(0))
        return main, deduction
    return pair(left), pair(right)


@cache
def full_long_kernel(argument):
    s = I(argument)
    log_ratio = ((s - I(ramp.b)) / I(ramp.b)).log()
    assert s.lo > I(2 * ramp.b).hi and log_ratio.hi < 1
    return 3 * log_ratio / s


@cache
def single_chord(right):
    """A lower bound for the weight of each prime crossing the short cutoff."""
    right = as_fraction(right)
    total = B(0)
    for v, (main, deduction) in zip((0, 4), chord_moments()):
        weight = main - deduction / I(right)
        assert weight.lo > 0
        total += weight * full_long_kernel(1 - ramp.a - Fraction(v)/right)
    return total


def direct_price(left, right, radial, prime_bound):
    lo, hi, spectrum = cover.spectral.rational_radius(
        left, right, prime_bound=prime_bound, precise_small=(right <= 44))
    numerator = B(radial(left, right).hi)
    # The frozen principal module also computes its numerator so replace that
    # single call. All long-column, collision and terminal prices stay frozen.
    with patch.object(ramp, "radial_kernel", lambda l, r, step: numerator):
        terms = ramp.price(left, right, lo, hi)
    last, _, before = ramp.engine.cut(ramp.a * left)
    _, _, after = ramp.engine.cut(ramp.a * right)
    p = last + 1
    while not ramp.prime(p):
        p += 1
    assert p >= 59
    paid = I(Fraction(p - 1, p)) * single_chord(right)
    passes = paid.lo >= numerator.hi
    uniform = numerator.hi <= Decimal(".25951205")
    assert (I(Fraction(58, 59)) * single_chord(Fraction("42.83"))).lo > Decimal(".25951205")
    assert not uniform or passes
    density = I(Fraction(5, 16)) / ramp.divisor_bound(lo, False)
    original_radial_price = density * numerator / after
    radial_price = density * numerator / (before if passes else after)
    additions = (terms.long_discrepancy + terms.short_correction
                 + terms.small_complement + spectrum.spectral)
    raw_total = radial_price + additions
    old_total = original_radial_price + additions
    # R015 applies its ordinary half-mark refund when the charge is at most .4.
    # On a much wider box a direct product bound also permits a full price.
    missing_product = I(Fraction(p - 1, p - 2) ** 10)
    complete = raw_total if raw_total.hi <= Decimal(".4") else raw_total * missing_product
    old_complete = old_total if old_total.hi <= Decimal(".4") else old_total * missing_product
    return {"left":str(left), "right":str(right), "radii":[lo,hi], "first_prime":p,
            "chord_condition":passes, "uniform_condition":uniform, "chord_lower":lower(paid),
            "radial_numerator_upper":cover.upper(numerator),
            "radial":cover.upper(radial_price), "long_error":cover.upper(terms.long_discrepancy),
            "short_correction":cover.upper(terms.short_correction),
            "small_prime":cover.upper(terms.small_complement), "spectral":cover.upper(spectrum.spectral),
            "ordinary_half_mark_used":raw_total.hi <= Decimal(".4"),
            "uncalibrated_total":cover.upper(old_complete), "total":cover.upper(complete)}


def price(left, right, *, radial=None, prime_bound=True):
    """Return a directed upper price on the entire closed interval.

    radial may be any proved upper bound for the positive frozen short-prime
    numerator, returning an interval with a .hi endpoint. The default is the
    three-knot closed expression in nov30-radial.py. Its positive measure
    uses exact reciprocal-prime moments through 20000.
    """
    left, right = as_fraction(left), as_fraction(right)
    if not Fraction("42.83") <= left <= right <= 90:
        raise ValueError("the interval must lie in [42.83,90]")
    with localcontext() as ctx:
        ctx.prec = 72
        if radial is None:
            radial = import_module("nov30-radial").principal
        _, max_radius = ramp.radius_ends(left, right)
        if B(max_radius + 1).hi < I(Fraction(21, 80) * left).exp().lo:
            return direct_price(left, right, radial, prime_bound)
    middle = (left + right) / 2
    parts = (price(left, middle, radial=radial, prime_bound=prime_bound),
             price(middle, right, radial=radial, prime_bound=prime_bound))
    return {"left":str(left), "right":str(right), "parts":list(parts),
            "uncalibrated_total":str(max(Decimal(p["uncalibrated_total"]) for p in parts)),
            "total":str(max(Decimal(p["total"]) for p in parts))}


if __name__ == "__main__":
    import json
    for item in sys.argv[1:]:
        print(json.dumps(price(*item.split(","))), flush=True)

