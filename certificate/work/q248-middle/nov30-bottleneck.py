"""Directed cross-boundary checks with the R015 physical sieve."""
from bisect import bisect_right
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
from importlib import import_module
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "unified-chen-20261127"))
ordinary = import_module("r015-one-square-tight")
switched = import_module("r015-one-cover")


def gross_secant_saving(left, right, cells=24):
    """Replace the right-endpoint gross price by its fixed-support chord."""
    B, Q = ordinary.B, ordinary.Q
    a, c, b = ordinary.d, ordinary.c, ordinary.b
    _, final_volume, support, _, _ = ordinary.ledger_data(left, right)
    slots, records = support
    total = B(0)
    for start, end in ((a, c), (c, b)):
        for j in range(cells):
            u = start + (end - start) * j / cells
            v = start + (end - start) * (j + 1) / cells
            high_radius = ordinary.real_radius(left, u)
            low_radius = ordinary.real_radius(left, v)
            index = bisect_right(slots, ordinary.ar.integer(low_radius)) - 1
            reciprocal_sum, count = records[index][:2]
            factor = B(3) / (16 * final_volume)
            left_height = factor / (reciprocal_sum - count / high_radius)
            right_height = factor / (reciprocal_sum - count / low_radius)
            integral, _ = ordinary.ramp_integral(u, v)
            average_mark = Fraction(1) if v <= c else (b - (u + v) / 2) / (b - c)
            left_mass = (Q(v) * integral - Q((v - u) * average_mark)) / Q(v - u)
            assert left_mass.lo > 0 and right_height.lo > left_height.hi
            total += (right_height - left_height) * left_mass
    return total


def lower(value):
    with localcontext() as ctx:
        ctx.rounding = ROUND_FLOOR
        return value.quantize(Decimal("0.000000000001"))


def prime_limited_inputs(left, right, grid, classes, first, last):
    """First-failure input when the smallest/largest possible last primes are known."""
    B, Q, ar = ordinary.B, ordinary.Q, ordinary.ar
    primes = ordinary.main_dp.src.primes(last)
    total_volume = B(1)
    low, high = B(10), B(0)
    for p in primes:
        if p == 2:
            continue
        previous = total_volume
        total_volume *= 1 - 1 / B(p - 1)
        if p == first:
            low = Q(ordinary.a * left) * total_volume
        elif p > first:
            low = ar.smaller(low, ordinary.ln(p) * total_volume)
            high = ar.larger(high, ordinary.ln(p) * previous)
    high = ar.larger(high, Q(ordinary.a * right) * total_volume)
    before = B(1)
    data = []
    for p in primes:
        if p == 2:
            continue
        if p >= 11:
            edges = []
            for j in range(classes):
                den = classes * (p - 1)
                low_edge = (low / before / (1 - Q(Fraction(j, den))) * grid).lo
                high_edge = (high / before / (1 - Q(Fraction(j + 1, den))) * grid).hi
                edges.append((int(low_edge), int(high_edge) + 1))
            data.append((p, edges, before / (total_volume * (p - 1))))
        before *= 1 - 1 / B(p - 1)
    return data


def switch_assessment(left, right):
    """Price the frozen R015 square; also test the one-chord short-prime credit."""
    radial = switched.principal
    B, I = radial.B, radial.I
    lo, hi, spectrum = switched.spectral.rational_radius(left, right, prime_bound=True)
    parts = radial.price(left, right, lo, hi)
    integral = radial.radial_kernel(left, right, Fraction(1, 40))
    divisor_sum = radial.divisor_bound(lo, False)
    density = I(Fraction(5, 16)) / divisor_sum
    left_volume = radial.engine.cut(radial.a * left)[2]
    right_volume = radial.engine.cut(radial.a * right)[2]
    fees = (parts.long_discrepancy + parts.short_correction + parts.small_complement
            + spectrum.spectral)
    frozen = density * integral / right_volume + fees

    p = radial.engine.cut(radial.a * left)[0] + 1
    while not radial.prime(p):
        p += 1
    coefficients = (B(1), -1 - 1 / I(right), 1 / I(2 * right), 1 / I(6 * right),
                    1 / I(12 * right), 1 / I(4 * right))
    mass, moment = B(0), B(0)
    for k, coefficient in enumerate(coefficients, start=2):
        final = I(-4 * k).exp()
        mass += coefficient * (1 - final) / k
        moment += coefficient * (1 - (1 + 4 * k) * final) / (k * k)
    def full_long(v):
        s = I(1 - radial.a - Fraction(v) / right)
        assert s.lo > I(2 * radial.b).hi and ((s - I(radial.b)) / I(radial.b)).log().hi < 1
        return 3 / s * ((s - I(radial.b)) / I(radial.b)).log()
    short_lower = (full_long(0) * mass + (full_long(4) - full_long(0)) * moment / 4)
    short_lower *= I(Fraction(p - 1, p))
    permitted = short_lower.lo > integral.hi
    improved = density * integral / left_volume + fees if permitted else frozen
    return {"radii":[lo,hi], "frozen":switched.upper(frozen),
            "jump":switched.upper(improved), "jump_ok":permitted,
            "short_lower":str(lower(short_lower.lo)), "radial_upper":switched.upper(integral)}


def evaluate(left, right, cells=24, first=None, last=None):
    left, right = Fraction(left), Fraction(right)
    if first is None:
        detail = ordinary.price(left, right, bins=cells, details=True)
    else:
        def inputs(l, h, grid, classes):
            return prime_limited_inputs(l, h, grid, classes, first, last)
        with patch.object(ordinary.main_dp, "inputs", inputs):
            detail = ordinary.price(left, right, bins=cells, details=True)
    result, gross, abel = detail[0], detail[4], detail[6]
    saving = gross_secant_saving(left, right, cells)
    if last is not None:
        final_volume = ordinary.sq.data(right)[-1]
        possible_volume = ordinary.B(1)
        for p in ordinary.main_dp.src.primes(last):
            if p > 2:
                possible_volume *= 1 - 1 / ordinary.B(p - 1)
        saving += (1 - final_volume / possible_volume) * (gross + abel - saving)
    ordinary_lower = lower((result + saving).lo)
    switch = switch_assessment(left, right)
    upper = switch["frozen"] if first is None else switch["jump"]
    return {"interval": (str(left), str(right)), "base_ordinary_lower": str(lower(result.lo)),
            "ordinary_saving": str(lower(saving.lo)), "ordinary_lower": str(ordinary_lower),
            "switch_upper": upper, "net_lower": str(ordinary_lower - Decimal(upper)),
            "switch_detail":switch}


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        if arg == "--event137":
            # 137 enters precisely at (32/3) log 137. The numerical endpoints
            # straddle that point; the primes retained in each case are exact.
            lstar = Fraction("52.4797965")
            rstar = Fraction("52.4797966")
            actual = ordinary.ln(137) / ordinary.Q(ordinary.a)
            assert ordinary.Q(lstar).hi < actual.lo <= actual.hi < ordinary.Q(rstar).lo
            assert ordinary.ar.integer(ordinary.Q(52 * ordinary.a).exp()) == 130
            assert ordinary.ar.integer(ordinary.Q(Fraction("52.75") * ordinary.a).exp()) == 140
            print(evaluate(52, rstar, first=127, last=131),flush=True)
            print(evaluate(lstar, "52.75", first=137, last=139),flush=True)
        else:
            print(evaluate(*arg.split(",")), flush=True)

