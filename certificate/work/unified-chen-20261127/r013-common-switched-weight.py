"""Charge a fixed 632 weight, with one frozen spectrum per physical range."""
from contextlib import ExitStack
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import gcd
from unittest.mock import patch
import sys

w=import_module("r012-low-window-audit")
sw,sieve,data=w.sw,w.sieve,w.radial.data
B,I=w.B,w.I

def up(v):return v.hi.quantize(Decimal("1e-10"),rounding=ROUND_CEILING)

@cache
def exact_inner(x):
    es=[Q(1)]+[Q(0)]*6
    for p in (*sw.small,*[n for n in range(180,x+1) if gcd(n,30030)==1 and n not in (289,323)]):
        if 13<p<=x:
            for j in range(6,0,-1):es[j]+=es[j-1]/(p-1)
    assert x<=359
    return list(map(I,es))

@cache
def geometry(i,l,r):
    z=Q(sw.rows[i][2]);b=Q(7,20) if i<5 else Q(65,192);cap=sw.rows[i][4]
    gap=Q((sw.harmonic(cap)-I(z).log()-B(".26157")).lo)
    if i==5:
        t=I(b*80-Q(1,10))
        short=I((1-2*b)*80+Q(1,5))
        mass=(short/I(z)).log()+sw.rho(short)-I(gap)
        k=120*((8*B("1.2")/27)*B("2.4")*(-t/2).exp()/t+B(".1")/(6*t*t))
        pos=I((1-2*b-z/r)/b)
        collision=((1+pos).log()/(1+pos/2)/(4*I(b))+k)/sw.volume(cap)
        return z,b,cap,gap,k*mass,collision
    else:
        rmp=sw.radial.kernel["pair_error"](l,r,b*l,b*r,z,gap)
        qmass=sw.radial.log(((1-2*b)*r+Q(1,5))/z)+sw.radial.kernel["rho"]((1-2*b)*l+Q(1,5))-gap
        k=rmp/qmass
    pos=(1-2*b-z/r)/b
    collision=sw.enclosed(sw.radial.log(1+pos)/(1+pos/2)/(4*b)+k)/sw.volume(cap)
    return z,b,cap,gap,sw.enclosed(rmp),collision

@cache
def unscaled(i,l,r,x):
    z,b,cap,gap,rmp,_=geometry(i,l,r)
    return (w.radial.radial(x,b,z,gap)+rmp)*sw.volume(13)/sw.volume(cap)

@cache
def spectral_inputs(i,l,r):
    z,b,cap,gap,rmp,_=geometry(i,l,r)
    ell,top=map(I,(z/r,1-2*b))
    modes=[]
    windows=[ell,top] if "--one" in sys.argv else [ell,ell+I(Q(2,3))*(top-ell),top]
    for low,hi in pairwise(windows):
        F=w.fourth.fourth_moment(I(l),I(b),low)
        H=(hi/low).log()+B(".002")
        if "--one" in sys.argv:
            H=(hi/low).log()+B(".0003")-I(gap)
        factor=1/sw.root(2)
        if "--offdiag" in sys.argv or "--one" in sys.argv:
            assert (hi*I(l)).lo>=12
            factor=sw.root(sw.arithmetic.smaller(B(".5"),2/((hi*I(l)-4)*H)))
        val=3*sw.volume(13)*F*sw.root(H)/(2*sw.volume(cap))
        modes.append((hi,val,factor))
    return modes

def costs(i,l,r,points,m,t,boxes=None):
    z,b,c,gap,rmp,cu=geometry(i,l,r)
    assert m<=c<=t and B(t).log().hi<(I(Q(158,1000)*l)).lo
    if boxes:
        u,cuts,c6=boxes
        A=sw.density(m,u,t,cuts)[0]
        marks=[sw.marked(m,u,t,cuts,mode,Q(9,2)/l) for mode in ("flat","decaying")]
        if c6:
            er=sw.coeff(13,c6,6,"principal",0)
            A+=er[6]-er[5]
            for j,mode in enumerate(("flat","decaying")):
                ee=sw.coeff(13,c6,6,mode,Q(9,2)/l)
                head=B(1)
                for p in (3,5,7,11,13):
                    h=sw.power(p,I(Q(9,2)/l))
                    if mode=="decaying":h*=sw.root(I(Q(2*p-3,p*(p-2))))
                    head*=1+h
                marks[j]+=head*(ee[5]+ee[6])
    else:
        A=sieve.main_coefficient(m,t,True)
        marks=[sieve.positive_coefficient(m,t,Q(9,2)/l,mode) for mode in ("flat","decaying")]
    U=sw.shifted(c,t)[2]*cu
    if "marks" in sys.argv:
        print("principal",A.lo,A.hi,"positive marks",*[v.hi for v in marks],"collision",U.hi)
    result=[]
    for point in points:
        x=I(point)
        p=A*unscaled(i,l,r,point)
        assert (p*I(r/(z*(c-1))).exp()).hi<B(".5").lo
        e=sum((v*x*(marks[0]*(-x/2).exp()+marks[1]*(-(1-hi)*x/2).exp()*f)
               for hi,v,f in spectral_inputs(i,l,r)),B(0))
        result.append((up(p+U+e),up(p+U),up(e)))
    return result

def prepare(st,ms,ts):
    table=dict(data.table)
    for m in {*ms,*ts}:
        if m<=179 or m in table or m>=2971:continue
        assert m<=359
        ps=[i for i in range(180,m+1) if gcd(i,30030)==1 and i not in (289,323)]
        mass=sum((Q(1,p) for p in ps),Q(0))*10**8
        table[m]=(len(ps),mass.numerator//mass.denominator)
    table=dict(sorted(table.items()))
    st.enter_context(patch.object(sw,"paper",table))
    st.enter_context(patch.object(sw,"block",data.switch_block))
    st.enter_context(patch.object(sw,"volume",data.switch_volume))
    st.enter_context(patch.object(sw,"remote_ends",(*sw.remote_ends,*ts)))
    st.enter_context(patch.object(sieve,"root_coefficients",lambda m,common:exact_inner(m)))

def result():
    with ExitStack() as st:
        prepare(st,(),(10000,100000))
        data=costs(5,Q(80),Q(90),(Q(80),Q(85),Q(90)),641,100000,
                   (10000,(383,179,59),383))
        print("Büthe fixed 641/10000/100000",data,flush=True)
        assert all(x < y for x,y in zip(data[0][1:],(Decimal(".174"),Decimal(".021"))))
        ends=[[Decimal(k) for k in v] for v in data]
        e=(ends[0][2]-ends[2][2])/(ends[2][1]-ends[0][1])
        print("two-chord quotient",e,flush=True)
        assert e>Decimal(".72")
        net=[o-ends[i][1]-ends[i][2]-Decimal(".000102725001") for i,o in
             ((0,Decimal(".1942885546")),(2,Decimal(".2017841085")))]
        print("net",net,flush=True)
        assert min(net)>Decimal(".0002")
        z,b,c,gap,_,_=geometry(5,Q(80),Q(90))
        t=I(80*b-Q(1,10))
        short=I((1-2*b)*80+Q(1,5))
        mass=(short/I(z)).log()+sw.rho(short)-I(gap)
        change=120*8*B("1.2")/27*(import_module("section4-schoenfeld-handoff").err(t)-B("2.4")*(-t/2).exp()/t)
        q=sw.coeff(13,383,6,"principal",0)
        principal=sw.density(641,10000,100000,(383,179,59))[0]+q[6]-q[5]
        ratio=principal*sw.volume(13)/sw.volume(2971)
        coll=sw.shifted(2971,100000)[2]/sw.volume(2971)
        extra=change*(ratio*mass+coll)
        loss=up(extra)+Decimal(".000012954804")
        print("Schoenfeld switch, combined net without refund",up(extra),min(net)-loss,flush=True)
        saved=ratio*B(".00031121")
        print("ratio lower, ramp refund, combined net with refund",ratio.lo,saved.lo,min(net)-loss+saved.lo,flush=True)
        assert min(net)-loss>Decimal(".00001973209") and min(net)-loss+saved.lo>Decimal(".0001")
        return data

def main():
    if len(sys.argv)==1 or "marks" in sys.argv:
        result()
    if "neighbors" in sys.argv:
        ends=list(map(Q,("42.83",52,60,68,73,80)))
        shape=[(13,179),(22,661),(45,2213),(83,2971),(118,8000)]
        ordinary=[(".1840577563",".1924713643"),(".1732238410",".1846012784"),
                  (".1792943212",".1777243289"),(".1714792823",".1740727920"),
                  (".1731676201",".1750726184")]
        with ExitStack() as st:
            prepare(st,(),(8000,))
            for i in range(4):
                for k in range(2):
                    j=i+1-k
                    m,t=shape[i+k]
                    a,b=ends[j:j+2]
                    print(i,k,j,m,t,flush=True)
                    y=costs(j,a,b,(a,b),m,t)
                    fees=[v[0] for v in y]
                    margins=[Decimal(v)-w-Decimal(sw.rows[j][7])-Decimal("1e-12") for v,w in zip(ordinary[j],fees)]
                    print("neighbor",i,k,j,"switch",fees,"net endpoints",margins,flush=True)
    if "midpoints" in sys.argv:
        edges=list(map(Q,("42.83",52,60,68,73,80)))
        oa=list(map(Decimal,(".1840577563",".1732238410",".1792943212",".1714792823")))
        ob=list(map(Decimal,(".1846012784",".1777243289",".1740727920",".1750726184")))
        with ExitStack() as st:
            prepare(st,(),(5500,8000,))
            for i,m,t in ((0,17,359),(1,31,941),(2,61,2213),(2,59,2971),(3,97,5500)):
                v=costs(i,edges[i],edges[i+1],(edges[i],),m,t)[0][0]
                u=costs(i+1,edges[i+1],edges[i+2],(edges[i+2],),m,t)[0][0]
                print(i,m,t,"end margins",oa[i]-v-Decimal(sw.rows[i][7]),ob[i]-u-Decimal(sw.rows[i+1][7]),flush=True)
    if "boxes" in sys.argv:
        with ExitStack() as st:
            candidates=[(m,u,t,cs,k) for m,u,t,cs,k in
                [(661,8000,101500,(383,167,72),383),(661,8000,102400,(383,167,72),383),
                 (661,10000,100000,(383,167,72),383),(661,10000,100000,(383,131,71),383),
                 (661,10000,100000,(383,179,59),383),(641,10000,100000,(383,179,59),383),
                 (941,10000,80000,(383,179,59),383),(941,8000,100000,(383,131,59),383),
                 (661,8000,100000,(383,179,59),383),(941,10000,100000,(359,131,53),383)]]
            prepare(st,[359],(8000,10000,32768,65536,80000,100000,101500,102400))
            for m,u,t,cuts,c6 in candidates:
                try: print(m,u,t,cuts,c6,*costs(5,Q(80),Q(90),tuple(map(Q,(80,85,90))),m,t,(u,cuts,c6)),flush=True)
                except AssertionError as err:print("unsupported",err)
    if "root6" in sys.argv:
        with ExitStack() as st:
            prepare(st,(),(8000,10000,12000,16000,16384,20000,32768,65536,80000,100000,120000))
            for m,u,t,k1,k2 in ((383,16000,80000,179,59),(383,16000,80000,167,59),
                  (383,20000,65536,179,59),(383,16384,65536,179,59),(383,16384,80000,149,47),
                  (587,16384,65536,149,47),(587,16000,65536,131,37),(587,16000,65536,149,37),
                  (359,16000,80000,179,59),(359,20000,65536,179,59)):
                print("pure",m,u,t,k1,k2,*costs(5,Q(80),Q(90),(Q(80),Q(90)),m,t,(u,(m,k1,k2),m)),flush=True)
    if "plain2" in sys.argv:
        with ExitStack() as st:
            prepare(st,(),(8000,65536,100000,150000))
            for m,t,k,c6 in ((661,100000,83,0),(661,100000,118,0),(941,100000,83,0),
                    (941,65536,118,0),(2213,65536,83,0),(2213,100000,59,0),
                    (941,150000,59,0),(661,150000,59,0),(661,100000,83,359),
                    (941,100000,83,359),(941,65536,118,359),(2213,65536,83,359)):
                print("constant cut",m,t,k,c6,*costs(5,Q(80),Q(90),(Q(80),Q(90)),m,t,(8000,(k,k,k),c6)),flush=True)
    if "joint" in sys.argv:
        ms=tuple(map(int,sys.argv[2].split(",")));ts=tuple(map(int,sys.argv[3].split(",")))
        with ExitStack() as st:
            prepare(st,ms,ts)
            for m in ms:
                for t in ts:
                    try: print(m,t,*costs(5,Q(80),Q(90),tuple(map(Q,(80,85,90))),m,t),flush=True)
                    except AssertionError as err: print(m,t,"unsupported",err,flush=True)

if __name__=="__main__":main()
