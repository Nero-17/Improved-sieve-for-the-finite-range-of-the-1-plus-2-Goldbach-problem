"""Evaluate the continuous switched price of the single moving square.

Output is one JSON object per closed interval. All endpoints and bounds
are written as strings so replay does not round a bound inward.
"""
import json
from fractions import Fraction
from importlib import import_module
from decimal import Decimal, ROUND_CEILING, localcontext
from sys import argv

spectral = import_module("r015-one-switch-large")
principal = import_module("r015-one-ramp")


def upper(bound):
    with localcontext() as context:
        context.rounding = ROUND_CEILING
        return str(bound.hi.quantize(Decimal("0.000000000001")))


def switch_price(left, right, *, prime_bound=False,precise_small=False):
    lo, hi, spectrum = spectral.rational_radius(left, right,prime_bound=prime_bound,
                                                precise_small=precise_small)
    main = principal.price(left, right, lo, hi)
    # Both interfaces charge small prime complements. main.principal includes
    # the payment, so only the spectral terms of the other interface are added.
    total = main.principal + spectrum.spectral
    return {"left":str(left), "right":str(right), "radii":[lo,hi],
            "radial":upper(main.raw), "long_error":upper(main.long_discrepancy),
            "short_correction":upper(main.short_correction),
            "small_prime":upper(main.small_complement), "spectral":upper(spectrum.spectral),
            "total":upper(total)}


def grid(left, right, step):
    while left < right:
        end = min(right, left + step)
        yield left, end
        left = end


def evaluate(pair):
    return switch_price(*pair)


if __name__ == "__main__":
    from pathlib import Path
    if len(argv) >= 3 and argv[1] == "--pairs":
        pairs = [tuple(map(Fraction, line.split())) for line in
                 Path(argv[2]).read_text().splitlines() if line.strip()]
        workers = int(argv[3]) if len(argv)>3 else 1
    else:
        l,r,step = map(Fraction,argv[1:4])
        pairs = list(grid(l,r,step)) if l<r else [(l,r)]
        workers = int(argv[4]) if len(argv)>4 else 1
    # Release work arrays and cached reciprocal tables after each group.
    if workers == 1:
        for pair in pairs:
            print(json.dumps(evaluate(pair)),flush=True)
    else:
        import multiprocessing
        with multiprocessing.get_context("fork").Pool(workers, maxtasksperchild=5) as pool:
            for result in pool.imap_unordered(evaluate,pairs,chunksize=1):
                print(json.dumps(result),flush=True)
