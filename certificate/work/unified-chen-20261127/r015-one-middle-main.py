"""First rejected Rosser prefixes, integer upper summation of their positive mass."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import ceil, floor
from sys import argv
import numpy as np

middle=import_module('r015-one-middle')
B,I,src=middle.B,middle.I,middle.src
a,d,c,b,theta=middle.a,middle.d,middle.c,middle.b,middle.theta
unit=10**13


@cache
def inputs(l,h,grid,classes):
    zl,zh=I(a*l),I(a*h)
    primes=src.primes(int(zh.exp().hi))
    V=B(1); v=zl.exp()
    low,high=B(1),B(0)
    for p in primes:
        if p<=2:continue
        if p>v.lo:
            g=V*middle.ln(p)
            high=src.mx(high,g)
        V*=1-1/B(p-1)
        if p<=v.lo:
            low=high=zl*V
        else:
            low=src.mn(low,V*middle.ln(p))
    high=src.mx(high,zh*V)
    before=B(1); data=[]
    for p in primes:
        if p<=2:continue
        after=before*(1-1/B(p-1))
        if p>=11:
            edges=[]
            for j in range(classes):
                s=int((low/before/(1-I(Q(j,classes*(p-1))))*grid).lo)
                en=int((high/before/(1-I(Q(j+1,classes*(p-1))))*grid).hi)+1
                edges.append((s,en))
            w=(before/V)/(p-1)
            data.append((p,edges,w))
        before=after
    return data


def loss(data,grid,lvl_lo,lvl_hi,upper):
    full=int(lvl_hi*grid)+2
    assert data[0][1][0][0]>0
    max_order=full//data[0][1][0][0]+2
    dp=np.zeros((max_order+1,full),dtype=np.int64)
    dp[0,0]=unit
    value=B(0)
    cut_lo=int(lvl_lo*grid);cut_hi=int(lvl_hi*grid)+1
    for j in range(len(data)-1,-1,-1):
        p,edges,w=data[j]; classes=len(edges)
        gaps=sorted((max(y-x for x,y in splits) for _,splits,_ in data[j+1:]), reverse=True)
        padding=[0]
        for err in gaps[:max_order]:padding.append(padding[-1]+err)
        active=min(max_order-1,len(data)-j-1)
        assert int(dp.max()) < 2**61//full
        failed=0
        for k in range(active,-1,-1):
            for s,e in edges:
                length=full-s
                if (k+1)%2==int(upper):
                    fail_from=max(0,cut_lo-3*e-padding[k])
                    failed+=int(dp[k,fail_from:].sum())
                    length=min(length,max(0,cut_hi-3*s))
                if length>0:
                    dp[k+1,s:s+length]+=(dp[k,:length]+classes*(p-1)-1)//(classes*(p-1))
        value+=w*I(Q(failed,unit*classes))
    return value


def main(l,h,grid=64,windows=32,classes=1):
    data=inputs(l,h,grid,classes)
    low=loss(data,grid,theta*l,theta*h,False)
    principal=B(0); maximum=B(0)
    for i in range(windows):
        u=a+(d-a)*Q(i,windows); v=a+(d-a)*Q(i+1,windows)
        price=1+loss(data,grid,(theta-v)*l,(theta-u)*h,True)
        maximum=src.mx(maximum,price)
        principal+=maximum*I(v/u).log()
    zl=I(a*l); dl=I(d*l)
    transition=8*B(10).log()
    above=(I(d*h)).hi>=transition.lo
    small=2*(-dl/2).exp()/dl
    large=B('.12')*dl*(-dl/2).exp()
    if dl.lo>transition.hi:
        delta=B('.000222')+large
    elif above:
        delta=B('.000222')+src.mx(small,B('.000222'))
    else:
        delta=small
    # Below 10^8 the lower-end prime-harmonic discrepancy is positive.
    # Above 10^8 use its absolute .000222 bound. Replace 1/p by 1/(p-1) once.
    if zl.exp().lo>157:
        prime_square=B('1.52')/(zl.exp()*zl)
    else:
        cap=int(zl.exp().lo)
        product=B('1.644934066848226436472415166646025189218949902')
        for p in src.primes(cap):product*=1-1/B(p*p)
        prime_square=(1+1/B(cap))*(product-1)
    principal+=maximum*(delta+prime_square)-middle.minimum_discrepancy(l,h)-(B('.000222') if above else B(0))
    return 1-low,principal/2


@cache
def conductor_charge(l,h,cell_spectrum):
    _,_,spectral=middle.spectrum(l,h,theta,b)
    charge=sum(spectral,B(0))
    if cell_spectrum:
        cells=import_module('r015-one-square-spectral-bands')
        other,_=cells.price(Q(l),Q(h))
        charge=src.mn(charge,B(other.hi))
    return charge


def combined(l,h,lower,upper,cell_spectrum=False):
    Y,k,lev=middle.square_level(l,h)
    dl,zl,cl=I(d*l),I(a*l),I(c*l)
    v=lambda z:1/(z.exp()-1)
    # Both subintervals of the linear mark use the single common lower level
    # below.  This lets one superlevel-set bound handle all prime endpoints.
    p,q,r=map(I,(d,c,b))
    high=B('1.78108')*I(a)/lev*((q*(lev-p)/(p*(lev-q))).log()+
             (r*(r/q).log()+(r-lev)*((lev-q)/(lev-r)).log())/(r-q))
    abel=B('1.78108')*I(a)/(lev-I(b))*(2*B('.12')*dl*(-dl/2).exp()+v(dl))
    fee=(-zl).exp()*9*B('1.52')/(64*B('.70'))+zl/B('.70')*(12*I(-3*Q(l,10)).exp()+B('.22')*I(-Q(l,5)).exp())+50*l*l*(-cl).exp()
    return lower-upper-high-abel-fee-conductor_charge(l,h,cell_spectrum)


@cache
def certified_subbox(left,right,grid=128,windows=80,classes=4,cell_spectrum=False):
    """Separate ordinary lower Bound on any closed rational subinterval of [65,90]."""
    left,right=Q(str(left)),Q(str(right))
    if not 65<=left<=right<=90:
        raise ValueError("certified_subbox requires 65 <= left <= right <= 90")
    edges=[left,*[Q(k) for k in range(floor(left)+1,ceil(right)) if left<k<right],right]
    parts=[]
    for lo,hi in zip(edges,edges[1:]):
        start,end=floor(lo),ceil(hi)
        lower,upper=main(lo,hi,grid,windows,classes)
        direct=combined(start,end,lower,upper,cell_spectrum)
        parts.append(src.mx(direct,middle.box(start,end)))
    return B(min(p.lo for p in parts))


if __name__=='__main__':
    if len(argv)>1 and argv[1]=='--subbox':
        result=certified_subbox(*argv[2:4],cell_spectrum='--cell-spectrum' in argv)
        print('complete ordinary directed lower bound',result.lo,flush=True)
        raise SystemExit
    n=int(argv[1]) if len(argv)>1 else 64
    k=int(argv[2]) if len(argv)>2 else 32
    classes=int(argv[3]) if len(argv)>3 else 1
    for item in argv[4:] or ('65,65','70,70','80,80','90,90'):
        l,h=map(int,item.split(','))
        lower,upper=main(l,h,n,k,classes)
        net=combined(l,h,lower,upper)
        print(l,h,n,k,'root, principal half mark up to d, difference, complete ordinary',float(lower.lo),float(upper.hi),float((lower-upper).lo),float(net.lo),flush=True)
