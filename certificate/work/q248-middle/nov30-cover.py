"""Build and recheck a non-overlapping cover, with the calibrated radial price."""
from decimal import Decimal as D, ROUND_FLOOR, localcontext
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path
import argparse
import json
import multiprocessing

wide = import_module("nov30-wide")
cal = import_module("nov30-calibrated-switch")


def new_box(pair):
    l,r,known = pair
    # Old run and new run share the exact same ordinary formula.
    if known is None:
        with localcontext() as ctx:
            ctx.prec=46
            if r<=50:
                law=import_module("r015-one-ordinary-api").ordinary(l,r,96)
            elif r<=65:
                law=(wide.gross.ordinary.price(l,r)+wide.gross.gross_secant_saving(l,r)).lo
            else:
                law=D(wide.ordinary.evaluate((l,r))["ordinary_lower"])
            known=str(law.quantize(wide.quantum,rounding=ROUND_FLOOR))
    prices=cal.price(l,r)
    assert "parts" not in prices, "a candidate crosses the single-box limit"
    upper=prices["total"]
    return dict(left=str(l),right=str(r),ordinary=known,switched=upper,
                net=str(D(known)-D(upper)),calibrated=prices["chord_condition"])


def proposals(data):
    pair={}
    for item in data:
        lo,hi=Q(item["left"]),Q(item["right"])
        if D(item["net"])<=0 and hi-lo<=1:
            pair[lo,hi]=item["ordinary"]
    # Thirds and halves give edges across the quarter-grid center points.
    for k in range(50,90):
        for j in range(3):
            pair.setdefault((Q(k)+Q(j,3),Q(k)+Q(j+1,3)),None)
    return [(l,r,lower) for (l,r),lower in pair.items()]


def read_lines(path):
    return [json.loads(s) for s in Path(path).read_text(encoding="utf-8").splitlines() if s.strip()]


def select(data, threshold):
    # Among covers at least as strong as the requested margin, minimize boxes.
    from collections import defaultdict
    outgoing=defaultdict(list)
    for row in data:
        if D(row["net"])>=threshold:
            outgoing[Q(row["left"])].append((Q(row["right"]),row))
    best={Q("42.83"):(0,[])}
    for l in sorted(outgoing):
        if l not in best: continue
        for r,row in outgoing[l]:
            if r not in best or best[l][0]+1<best[r][0]:
                best[r]=(best[l][0]+1,best[l][1]+[row])
    return best.get(Q(90),(0,[]))[1]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=("propose","select","replay"))
    ap.add_argument("files",nargs="+")
    ap.add_argument("--workers",type=int,default=1)
    ap.add_argument("--margin",default="0.00015506")
    args=ap.parse_args()
    data=sum((read_lines(p) for p in args.files),[])
    if args.mode=="select":
        rows=select(data,D(args.margin))
        if not rows: raise ValueError("no full cover above the requested margin")
        for row in rows: print(json.dumps(row))
    else:
        jobs=proposals(data) if args.mode=="propose" else [(Q(x["left"]),Q(x["right"]),None) for x in data]
        with multiprocessing.Pool(args.workers,maxtasksperchild=6) as pool:
            for row in pool.imap_unordered(new_box,jobs,chunksize=1):
                print(json.dumps(row),flush=True)
