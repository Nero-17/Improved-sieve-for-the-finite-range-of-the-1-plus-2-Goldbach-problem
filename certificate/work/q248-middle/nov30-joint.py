"""Direct certificate using the short-prime record envelope and no radial grid."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path
import argparse
import json
import multiprocessing

cover=import_module("nov30-cover")
wide=cover.wide
extended=import_module("nov30-extended-ordinary")
records=import_module("nov30-record-primes")


def direct(l,r,known=None,method=None):
    with localcontext() as ctx:
        ctx.prec=46
        if known is None:
            if r<=50:
                val=import_module("r015-one-ordinary-api").ordinary(l,r,96)
                method="finite labels"
            elif r<=65:
                val=(wide.gross.ordinary.price(l,r)+wide.gross.gross_secant_saving(l,r)).lo
                method="marked-square chord"
            else:
                extended_price=extended.price(l,r)
                val=D(extended_price["ordinary_lower"])
                method=extended_price["method"]
                if "fallback" in method:
                    assert not extended_price["fallback_interior_boundaries"]
            known=str(val.quantize(wide.quantum,rounding=ROUND_FLOOR))
    costs=cover.cal.price(l,r,radial=records.principal)
    assert "parts" not in costs
    upper=costs["total"]
    return dict(left=str(l),right=str(r),ordinary=known,switched=upper,
                net=str(D(known)-D(upper)),method=method,
                chord=costs["chord_condition"],radial=costs["radial"],
                spectral=costs["spectral"])


def investigate(job):
    l,r,known,method,depth=job
    try:
        row=direct(l,r,known,method)
    except AssertionError:
        if not depth:raise
        row=None
    results=[row] if row else []
    if depth and (not row or D(row["net"])<D(".00017")):
        m=(l+r)/2
        results.extend(investigate((l,m,None,None,depth-1)))
        results.extend(investigate((m,r,None,None,depth-1)))
    return results


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=("probe","replay"))
    ap.add_argument("files",nargs="+")
    ap.add_argument("--workers",type=int,default=1)
    a=ap.parse_args()
    data=sum((cover.read_lines(p) for p in a.files),[])
    if a.mode=="replay":
        jobs=[(Q(v["left"]),Q(v["right"]),None,None,0) for v in data]
    else:
        base=cover.select(data,D(".00017")) or cover.select(data,D(".00001"))
        assert base
        jobs=[(Q(v["left"]),Q(v["right"]),v["ordinary"],
               "finite labels" if Q(v["right"])<=50 else "marked-square chord",2)
              for v in base if Q(v["right"])<=65]
        jobs.extend((Q(k),Q(min(k+2,90)),None,None,3) for k in range(65,90,2))
    with multiprocessing.Pool(a.workers,maxtasksperchild=4) as pool:
        for result in pool.imap_unordered(investigate,jobs,chunksize=1):
            for row in result:
                print(json.dumps(row),flush=True)
