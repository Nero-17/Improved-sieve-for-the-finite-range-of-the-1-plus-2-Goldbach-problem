"""Interval upper bounds for Z=alpha*L with a common pair of frequency windows."""
from bisect import bisect_right
from contextlib import ExitStack
from dataclasses import dataclass
from decimal import localcontext
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import isqrt
from unittest.mock import patch
from threading import RLock

probe=import_module("probe-five-switch")
k,sw,B,I=probe.k,probe.sw,probe.B,probe.I
_session_lock=RLock()
_private_harmonic=cache(sw.harmonic.__wrapped__)
_private_shifted=cache(sw.shifted.__wrapped__)
_private_coeff=cache(sw.coeff.__wrapped__)
_private_block=cache(k.family.data.switch_block.__wrapped__)
_private_volume=cache(k.family.data.switch_volume.__wrapped__)

@cache
def prefixes():
    n=20000
    mask=bytearray(b"\x01")*(n+1)
    mask[0:2]=b"\x00\x00"
    for p in range(2,isqrt(n)+1):
        if mask[p]:mask[p*p::p]=bytes((n-p*p)//p+1)
    primes=[p for p in range(2,n+1) if mask[p]]
    mass=[B(0)]; volume=[B(1)]
    for p in primes:
        mass.append(mass[-1]+1/B(p))
        volume.append(volume[-1] if p==2 else volume[-1]*(1-1/B(p-1)))
    return primes,mass,volume

def cut(z):
    primes,mass,volume=prefixes()
    x=I(z).exp()
    assert int(x.lo)==int(x.hi) and x.hi<20000
    i=bisect_right(primes,int(x.hi))
    return primes[i-1],mass[i],volume[i]

menu=[(13,179,None),(17,179,None),(19,359,None),(19,661,None),(31,941,None),
      (45,2213,None),(61,2971,None),(83,5500,None),(97,8000,None),
      (139,10000,None),(179,16000,None),(359,30000,(5500,(359,179,59),359)),
      (641,70000,(10000,(383,179,59),383)),(359,160000,None),
      (941,155000,(16000,(383,179,59),383)),(941,300000,(16000,(383,179,59),383))]

@cache
def marks(shape,l):
    m,t,box=shape;tilt=Q(9,2)/l
    coef=probe.density(m,t,box)
    if not box:
        return (coef,*[k.family.sieve.positive_coefficient(m,t,tilt,s) for s in ("flat","decaying")])
    u,cuts,c6=box
    out=[]
    for s in ("flat","decaying"):
        marked=sw.marked(m,u,t,cuts,s,tilt)
        e=sw.coeff(13,c6,6,s,tilt)
        he=B(1)
        for p in (3,5,7,11,13):
            atom=sw.power(p,I(tilt))
            if s=="decaying":atom*=sw.root(I(Q(2*p-3,p*(p-2))))
            he*=1+atom
        out.append(marked+he*(e[5]+e[6]))
    return coef,*out

@dataclass(frozen=True)
class Price:
    shape: tuple
    principal: tuple
    spectral: tuple
    ends: tuple
    upper: object
    uses_ordinary_refund: bool

def switch(l,r,alpha=Q(3,32),beta=Q(7,20),*,schoenfeld=True,all_prices=False,weights=None,intercept=0):
    """Return Price of one fixed physical upper weight, payable uniformly on [l,r].

    Numeric inputs are converted using their decimal spelling.  With all_prices=True
    return the admissible physical prices in increasing order of interval upper bound.
    For an affine gate alpha*L+intercept the frequency rule uses alpha+intercept/r.
    """
    with _session_lock, localcontext() as ctx:
        ctx.prec=50
        return _switch(l,r,alpha,beta,schoenfeld,all_prices,weights,intercept)

def _switch(l,r,alpha,beta,schoenfeld,all_prices,weights,intercept):
    l,r,alpha,beta,intercept=map(lambda x:Q(str(x)),(l,r,alpha,beta,intercept))
    assert Q("42.83")<=l<=r<=90 and beta==Q(7,20) and intercept>=0
    zl,zr=alpha*l+intercept,alpha*r+intercept
    cl,harmonic,_=cut(zl)
    cr,_,vright=cut(zr)
    g=harmonic-I(zl).log()-B(".26157")
    if g.lo<=0:raise ValueError("Use the one-sided short discrepancy when the rounded lower endpoint is nonpositive")
    with ExitStack() as st:
        k.family.prepare(st,(),(5500,8000,10000,16000,30000,70000,155000,160000,300000))
        st.enter_context(patch.multiple(sw,harmonic=_private_harmonic,shifted=_private_shifted,
            coeff=_private_coeff,block=_private_block,volume=_private_volume,old_ratio=False))
        st.enter_context(patch.object(k.family.data,"switch_block",_private_block))
        st.enter_context(patch.object(k.w.radial,"locations",[]))
        st.enter_context(patch.object(k.w.fourth,"bands",[]))
        st.enter_context(patch.object(k.w.radial,"rational",k.bound))
        raw=[k.w.radial.radial(L,beta,zl,g) for L in (l,r)]
        t=I(beta*l)-B(".1");tr=I(beta*r)-B(".1")
        J=((I(r-zl)-tr)/tr).log()+2*sw.rho(t)
        short_l=I((1-2*beta)*l)+B(".2");short_r=I((1-2*beta)*r)+B(".2")
        qmax=(short_r/I(zl)).log()+sw.rho(short_l)-g
        qmin=(short_l/I(zl)).log()+sw.rho(short_l)-g
        assert (beta*zl>Q(".1"))
        if schoenfeld: err=import_module("section4-schoenfeld-handoff").err(t)
        else:
            cut19=19*B(10).log()
            err=B("1.95")*(-t/2).exp()/t+2*sw.rho(cut19)
        long=I(3*r/2)*I(Q(8,27))*J*err
        displacement=I(3*l/2)/(60*t*t)
        ramp=long*qmax+displacement*(qmin if ((short_l/I(zl)).log()-g).lo>1 else qmax)
        x=I((1-2*beta-zl/r)/beta)
        # A conditional unit-group expectation compares with its own unconditional
        # mean at all hits.  Summing 1/[n(n-2)] over all odd n>e^Z telescopes.
        hit=((1+x).log()/(1+x/2)/(4*I(beta))+long+displacement)/(2*(I(zl).exp()-2))
        low=alpha+intercept/r; high=1-2*beta
        edges=low,low+Q(2,3)*(high-low),high
        fs=[]
        for a,b in zip(edges,edges[1:]):
            error=2*(-I(b*l)/2).exp()/I(b*l)+B(".000222")
            assert error.hi<B(".002").lo
            fs.append((b,3*sw.volume(13)*k.w.fourth.fourth_moment(I(l),I(beta),I(a))
                       *sw.root(I(b/a).log()+B(".002"))/(2*vright)))
        results=[]
        for shape in weights or menu:
            m,w,box=shape
            if not (m<=cl<=w and B(w).log().hi<I(l/4).lo):continue
            coef,flat,dec=marks(shape,l)
            ratio=coef*sw.volume(13)/vright
            principal=[ratio*(p+ramp+hit) for p in raw]
            missing=I(r/(zl*(cl-1))).exp()
            uses_refund=max(p.hi for p in principal)*missing.hi<B(".5").lo
            if not uses_refund:
                principal=[p*missing for p in principal]
            spec=[I(L)*sum((F*(flat*(-I(L)/2).exp()+dec/sw.root(2)*(-I((1-b)*L)/2).exp())
                            for b,F in fs),B(0)) for L in (l,r)]
            ends=tuple(k.ceil(p+s) for p,s in zip(principal,spec))
            results.append(Price(shape,tuple(map(k.ceil,principal)),tuple(map(k.ceil,spec)),
                                 ends,max(ends),uses_refund))
        gamma=(2/beta-2)/l
        assert beta*(beta-gamma)*l>2*beta-gamma and I(zl*3).hi<I(beta*l).lo
        if not results:raise ValueError("No admissible switch weight")
        results.sort(key=lambda a:a.upper)
        return results if all_prices else results[0]

if __name__=="__main__":
    import sys
    if "--check" in sys.argv:
        pairs=[("42.83","42.83"),("42.83","43.83"),(54,55),(54,56),(72,73),(89,90),(90,90)]
        first={ij:switch(*ij) for ij in pairs}
        with patch.object(sw,"paper",{}),patch.object(sw,"old_ratio",True):
            assert all(switch(*ij)==first[ij] for ij in reversed(pairs))
            assert sw.paper=={} and sw.old_ratio
        for ij,price in first.items():print("3/32",ij,price)
    else:
        l,r,*a=sys.argv[1:]
        print(switch(l,r,*a))
