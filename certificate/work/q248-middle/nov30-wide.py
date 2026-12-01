"""Re-evaluate a proposed wide box with the analytic radial primitive.

Read an R015 certificate from the indicated directory. Each printed passing
bound is computed directly on its full interval. Subdivide only after failure.
"""
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path
from unittest.mock import patch
import argparse
import json
import multiprocessing
import os
import sys

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
folder = Path(__file__).resolve().parent
radial = import_module("nov30-radial")
sys.path.insert(0,str(radial.source))
gross = import_module("nov30-bottleneck")
ordinary = import_module("r015-one-ordinary-batch")
cover = import_module("r015-one-cover")
quantum = Decimal("0.000000000001")


def new_radial(left,right,step):
    with localcontext() as ctx:
        ctx.prec = 72
        return radial.principal(left,right)


def box(l,r):
    with localcontext() as ctx:
        ctx.prec = 46
        if r<=50:
            lower = import_module("r015-one-ordinary-api").ordinary(l,r,96)
        elif l>=50 and r<=65:
            new_chord = gross.gross_secant_saving(l,r)
            lower = (gross.ordinary.price(l,r)+new_chord).lo
        else:
            lower = Decimal(ordinary.evaluate((l,r))["ordinary_lower"])
        with patch.object(cover.principal,"radial_kernel",new_radial):
            upper = Decimal(cover.switch_price(l,r,prime_bound=True,precise_small=(r<=44))["total"])
        lower = lower.quantize(quantum,rounding=ROUND_FLOOR)
        upper = upper.quantize(quantum,rounding=ROUND_CEILING)
    return dict(left=str(l),right=str(r),ordinary=str(lower),switched=str(upper),
                net=str(lower-upper))


def evaluate(edges):
    out = []
    def visit(i,j):
        result = box(edges[i],edges[j])
        out.append(result)
        if Decimal(result["net"])<=0 and j>i+1:
            k = (i+j)//2
            visit(i,k)
            visit(k,j)
    visit(0,len(edges)-1)
    return out


def groups(rows):
    group = []
    for row in rows:
        l,r = Q(row["left"]),Q(row["right"])
        if group and (l in (50,65) or l>=65 and l.denominator==1 or len(group)==8):
            yield [*group,l]
            group = []
        group.append(l)
    if group:
        yield [*group,Q(rows[-1]["right"])]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("certificate")
    ap.add_argument("--workers",type=int,default=1)
    ap.add_argument("--selected",nargs="*")
    args=ap.parse_args()
    rows=json.loads(Path(args.certificate).read_text(encoding="utf-8"))["rows"]
    tasks=list(groups(rows)) if not args.selected else [list(map(Q,s.split(","))) for s in args.selected]
    with multiprocessing.Pool(args.workers,maxtasksperchild=2) as pool:
        for result in pool.imap_unordered(evaluate,tasks,chunksize=1):
            for item in result:
                print(json.dumps(item),flush=True)
