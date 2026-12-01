"""Parallel replay of ordinary budgets for the single physical sieve."""
import json
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
from importlib import import_module
from pathlib import Path
import sys


def evaluate(pair):
    l,r = pair
    if r <= 50:
        api = import_module("r015-one-ordinary-api")
        result = api.ordinary(l,r,128)
        method = "finite labels"
    elif l >= 50 and r <= 65:
        api = import_module("r015-one-square-tight")
        result = api.price(l,r).lo
        method = "Selberg diagonal"
    elif l >= 65:
        api = import_module("r015-one-middle-main")
        result = api.certified_subbox(l,r,cell_spectrum=True).lo
        method = "first rejected Rosser test"
    else:
        raise ValueError("enclosure crosses an evaluation threshold")
    with localcontext() as ctx:
        ctx.rounding = ROUND_FLOOR
        bound = str(result.quantize(Decimal("0.000000000001")))
    return {"left":str(l), "right":str(r), "ordinary_lower":bound, "method":method}


if __name__ == "__main__":
    import multiprocessing
    pairs = [tuple(map(Fraction,line.split())) for line in
             Path(sys.argv[1]).read_text().splitlines() if line.strip()]
    with multiprocessing.get_context("fork").Pool(int(sys.argv[2]), maxtasksperchild=3) as pool:
        for result in pool.imap_unordered(evaluate,pairs,chunksize=1):
            print(json.dumps(result),flush=True)
