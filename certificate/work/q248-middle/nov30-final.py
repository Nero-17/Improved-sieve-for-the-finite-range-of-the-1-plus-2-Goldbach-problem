"""Replay the final Q248 radial certificate from its rational endpoints.

The proof uses the 4617 prefix and the seven analytic tail corrections.
During discovery a failed box can be bisected. The replay takes each
delivered box once and compares its independently recomputed bounds.
"""
from decimal import Decimal as D
from fractions import Fraction as Q
from importlib import import_module
from unittest.mock import patch
import argparse
import json
import multiprocessing
from pathlib import Path

j = import_module("nov30-joint")
target = D(".00030001")


def run_one(job):
    left,right,depth=job
    with patch.object(j.records,"principal",j.records.principal_compact):
        row=j.direct(left,right)
    if D(row["net"])>target or not depth:
        return [row]
    mid=(left+right)/2
    return run_one((left,mid,depth-1))+run_one((mid,right,depth-1))


def check_cover(data,lower):
    last=Q("42.83")
    for row in sorted(data,key=lambda x:Q(x["left"])):
        l,r=Q(row["left"]),Q(row["right"])
        assert last==l<r
        assert D(row["ordinary"])-D(row["switched"])==D(row["net"])>lower
        assert D(row["switched"])<D(".4")
        last=r
    assert last==90


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=("discover","verify"))
    ap.add_argument("files",nargs="+")
    ap.add_argument("--workers",type=int,default=1)
    cfg=ap.parse_args()
    data=sum((j.cover.read_lines(p) for p in cfg.files),[])
    if cfg.mode=="discover":
        rows=j.cover.select(data,D(".00017")) or j.cover.select(data,D("0.0000001"))
        if not rows: raise ValueError("Missing a starting cover")
        depth=3
    else:
        rows=data
        check_cover(data,D(0))
        depth=0
    jobs=[(Q(v["left"]),Q(v["right"]),depth) for v in rows]
    original={(v["left"],v["right"]):v for v in rows}
    confirmed=[]
    with multiprocessing.Pool(cfg.workers,maxtasksperchild=4) as pool:
        for group in pool.imap_unordered(run_one,jobs,chunksize=1):
            for row in group:
                if cfg.mode=="verify":
                    old=original[row["left"],row["right"]]
                    assert D(row["ordinary"])>=D(old["ordinary"])
                    assert D(row["switched"])<=D(old["switched"])
                confirmed.append(row)
                if cfg.mode=="discover":print(json.dumps(row),flush=True)
    check_cover(confirmed,D(0))
    if cfg.mode=="verify":
        print(len(confirmed),"direct boxes; least net bound",min(D(v["net"]) for v in confirmed))
