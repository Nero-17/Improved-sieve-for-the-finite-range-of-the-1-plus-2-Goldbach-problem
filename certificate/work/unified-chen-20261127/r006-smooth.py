"""Positive three-step smooth-number density bound for an entire log-N interval."""
from fractions import Fraction as Q
from importlib import import_module
from functools import cache
p=import_module("r005-nested")

@cache
def envelope(L0,L1,r,wheel,count_error,parity=True,step=Q(2),rounds=3):
    U=p.q(".158")*L0
    R=p.dn(p.log(r))*L0/L1
    # The outer conductor belongs to [1,N^.5]; this covers all evaluation points.
    nmax=(L0//(2*step))+2
    row=[]
    for j in range(int(nmax)):
        v=j*step
        parity_error=p.q(".00136")+14*(1+v/2)*p.eu(-v/2)
        base=(wheel+parity_error)/2 if parity else wheel
        row.append(p.rnd(min(Q(1),wheel+count_error*p.eu(-v),base+count_error*p.eu(-v))))
    for _ in range(rounds):
        new=[row[0]]
        for j in range(1,len(row)):
            v=j*step
            left,stop=v-U,v-R
            mass=Q(0)
            while left<stop:
                idx=left//step
                right=min(stop,(idx+1)*step)
                mass+=(right-left)*(row[idx] if idx>=0 else 1)
                left=right
            idx=(v-U)//step
            edge=row[idx] if idx>=0 else Q(1)
            val=wheel/v+count_error*p.eu(-v)+p.q("1.01624")*(mass+edge)/v
            new.append(p.rnd(min(row[j],val)))
        assert all(new[i]>=new[i+1] for i in range(len(new)-1))
        row=new
    return row

def density(L0,L1,r,wheel,count_error,parity,t):
    return envelope(L0,L1,r,wheel,count_error,parity)[t//2]
