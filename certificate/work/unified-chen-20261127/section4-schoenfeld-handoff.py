"""Directed additive losses on the frozen 21-page proof; no new sieve weights."""
from contextlib import ExitStack
from decimal import Decimal
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from math import isqrt
from unittest.mock import patch

d = import_module("r012-low-poisson-combined-audit")
high = import_module("r011-conductor-scalar-audit")
B, I = d.B, d.I
base, spec, sw = d.base, d.spectral, d.spectral.sw
half=B(".5")
sig=B(300)/193
inv=B(1)/(8*B("3.14159"))
anchor=10*B(10).log()
def up(*v): return B(max(t.hi for t in v))
def pos(x): return B(max(x.hi,Decimal(0)))

def small_checks():
    flags=bytearray([1])*40001
    flags[0:2]=b"\0\0"
    for p in range(2,isqrt(40000)+1):
        if flags[p]:
            flags[p*p::p]=bytes((40000-p*p)//p+1)
    theta=B(0)
    for n in range(2,40001):
        if 201<=n<=600:
            assert theta.lo>(B(".8")*n).hi
        if flags[n]:
            theta+=B(n).log()
            assert theta.hi<n
        if n in (5822,9547,14938,21382):
            assert theta.lo>(B(n)-B("1.95")*(B(n).log()/2).exp()).hi
    log599=B(599).log()
    assert (inv*log599*log599*(-log599/2).exp()).hi<B(".2").lo
    u=B("14.8905")
    assert (u.exp()).lo>1500**2
    tail=1+B(".8")*(-u/4).exp()+((-u/6).exp()
            +(-3*u/10).exp()+(-5*u/14).exp()+(u/B(2).log()-7)/2*(-7*u/18).exp())
    assert tail.hi<B("1.15").lo
    assert (inv*anchor*anchor/100000).hi<B(".000211").lo
    assert (B("1.95")/(10000*8*B(10).log())+inv*(2*anchor+6)/100000).hi<B(".0000314").lo
    assert (inv*(3*anchor+6)/100000).hi<B(".0000314").lo

def err(t):
    if t.lo>=anchor.hi:
        return inv*(3*t+6)*(-t/2).exp()
    assert t.hi<anchor.lo and t.lo>=B("14.8905").lo-Decimal("1e-32")
    return up(B("1.95")*(-t/2).exp()/t+inv*(2*anchor+6)/100000,inv*(3*anchor+6)/100000)

def spectral_tail(l,r,b,cap,rows):
    l,r,b=map(I,(l,r,b))
    m,a,c=(list(map(I,x)) for x in zip(*rows))
    maxgate=(b*r-(r-l)/2).exp()
    v=a[-1]*((b-half)*l).exp()
    for j in range(len(rows)-1):
        guide=(m[j+1]-m[j])*(l/2).exp()/(sig*((l+r)*(a[j]-a[j+1])/8+c[j]-c[j+1]))
        cut=B(min(max(guide.hi,Decimal(cap)),maxgate.hi))
        v+=(a[j]-a[j+1])*cut*(-l/2).exp()
    return B(".000211")*sig*v+B(".0000208")*(m[-1]-m[0])/(1-1/B(cap))

def high_delta():
    L=B(90); c=I(F(31,96)); t=c*L
    length=B("1.5")*I(F(4,27))*B("1.4")*B("1.3")*L*err(t)
    logr,eps,E=high.locals_(L)
    mult=B("1.78108")*high.a*E*L/((1-eps)*(logr+B("2.535")))
    result=length*mult
    assert result.hi<B(".00005011").lo
    return B(".00005011")

def low_switched(j):
    idx=min(j,5); row=sw.rows[idx]
    l,r=map(I,map(F,row[:2])); z,b=map(I,map(F,row[2:4])); cap=row[4]
    if j>=5:
        l=r=B(80)
    t=b*l-B(".1")
    gap=I(F((sw.harmonic(cap)-z.log()-B(".26157")).lo))
    Q=(((1-2*b)*r+B(".2"))/z).log()+base.audit.rho((1-2*b)*l+B(".2"))-gap
    J=B("1.2") if j>=5 else ((r-z-t)/t).log()+2*base.audit.rho(t)
    K=B("1.5")*r*(I(F(8,27))*J*err(t)+1/(60*t*t))
    inner=(13,22,45,83,118,179,359)[j]
    last=(179,661,2213,2971,8000,32768,65536)[j]
    ratio=spec.sieve.main_coefficient(inner,last,True)*sw.volume(13)/sw.volume(cap)
    collision=sw.shifted(cap,last)[2]/sw.volume(cap)
    ls,rs,zq,bq=map(F,row[:4])
    L,R=(ls,rs) if j<5 else ((F(80),F(85)) if j==5 else (F(85),F(90)))
    rawgap=F((sw.harmonic(cap)-I(zq).log()-B(".26157")).lo)
    mark=[spec.sieve.positive_coefficient(inner,last,F(9,2)/L,mode) for mode in ("flat","decaying")]
    moment=spec.spectrum(L,R,zq,bq,cap,mark,("flat",),F(2,3),2)["flat"]
    x=(1-2*I(bq)-I(zq/R))/I(bq)
    baseline=((".1794123391",".1891555328"),(".1652801448",".1807040846"),(".1729471858",".1731508663"),
              (".1601431314",".1720823269"),(".1589333560",".1740974484"),(".1902195675",".1994860555"),
              (".1944408735",".2009890317"))
    loss=[]
    for jend,pt in enumerate((L,R)):
        main=ratio*(spec.radial.radial(pt,bq,zq,rawgap)+K*Q)
        assert (main*(I(R)/(I(zq)*(cap-1))).exp()).hi<B(".5").lo
        cost=main+moment[jend]+collision*((1+x).log()/((1+x/2)*4*I(bq))+K)
        loss.append(pos(cost-B(baseline[j][jend])))
    return up(*loss)

def run():
    small_checks()
    radial=high_delta()
    physical=[tuple([*row[:3], F(7,20) if j<5 else F(65,192), *row[4:]]) for j,row in enumerate(sw.rows)]
    with ExitStack() as stack:
        stack.enter_context(base.source.source())
        stack.enter_context(patch.object(base,"atoms",lambda x,y:d.aggregate(x,y,"atom")))
        stack.enter_context(patch.object(d.raw.ordinary.d.both,"abc",lambda h,i,z,o:(d.principal(h,i,z,tuple(o)),0,0)))
        stack.enter_context(patch.object(d.raw.ordinary,"physical_mean",lambda h,i,z,o,*args:d.principal(h,i,z,tuple(o))))
        stack.enter_context(patch.object(sw,"rows",physical))
        stack.enter_context(patch.object(sw,"paper",spec.radial.data.table))
        stack.enter_context(patch.object(sw,"block",spec.radial.data.switch_block))
        stack.enter_context(patch.object(sw,"volume",spec.radial.data.switch_volume))
        lower=(".0003395833",".0018353635",".0037156345",".0015286900",".0006506379",".0015691501",".0005415119")
        out=[]
        for j,margin in enumerate(lower):
            k=min(j,5); row=physical[k]
            l,r,_,b=map(F,row[:4]); cap=row[4]
            data=base.coefficients(cap,base.low.menus[k],(7,7,7,17,23,13,23)[j])[0]
            ordinary=spectral_tail(l,r,b,cap,data)/(2*d.survival(cap))
            switched=low_switched(j)
            net=B(margin)-ordinary-switched
            out.append(net.lo)
            print("low",j+1,float(ordinary.hi),float(switched.hi),str(net.lo)[:14])
        for j,(l,r,cap,margin) in enumerate(zip((90,"95.5","100.5",105),("95.5","100.5",105,108),(5822,9547,14938,21382),(".0008674350",".0005465536",".0002244170",".0010132447"))):
            l,r=F(l),F(r)
            inds=[k for k in range((26,27,28,28)[j],(7,7,8,8)[j]-1,-1) if k not in (22,24)]
            data=base.coefficients(cap,inds,23 if j<2 else 29)[0]
            ordinary=I(F(3,32)*r)*spectral_tail(l,r,F(65,192),cap,data)/B("1.484")
            net=B(margin)-ordinary-radial
            out.append(net.lo)
            print("central",j+1,float(ordinary.hi),float(radial.hi),str(net.lo)[:14])
        net=B(".00026108")-radial
        out.append(net.lo)
        targets=(".00032082",".00150112",".00315136",".00109578",".00042101",".00135436",".00033908",
                 ".00080485",".00048343",".00016171",".00095016",".00021096")
        assert len(out)==len(targets) and all(value>Decimal(target) for value,target in zip(out,targets))
        print("high",net.lo,"minimum",min(out))

if __name__=="__main__":
    run()
