"""Finite hard-gate averages for the genuine long ramp in the one-ramp diagnostic."""
from decimal import localcontext
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import isqrt
from unittest.mock import patch
import numpy as np

engine=import_module("r012-moving-switch-box")
selberg=import_module("r015-one-switch-probe")
handoff=import_module("section4-schoenfeld-handoff")
k,sw,B,I=engine.k,engine.sw,engine.B,engine.I
a,c,b=Q(3,32),Q(31,96),Q(65,192)


def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))


def maximum(*xs):
    return B(max(x.hi for x in xs))


def long_error(t):
    cross=8*B(10).log()
    if t.lo>=cross.hi:
        return handoff.err(t)
    assert t.hi<cross.lo
    rs=maximum(2*(-t/2).exp()/t,2*(-cross/2).exp()/cross+handoff.err(cross))
    return B(min(rs.hi,handoff.err(t).hi)) if t.lo>=B("14.8905").hi else rs


@cache
def hard(l,L,y):
    z=a*l
    last,harmonic,volume=engine.cut(z)
    g=harmonic-I(z).log()-B(".26157")
    with patch.object(k.w.radial,"rational",k.bound):
        raw=k.w.radial.radial(L,y,z,g)
    t=I(y*l)
    longcap=((I(L-z)-I(y*L))/I(y*L)).log()+2*sw.rho(t)
    qcap=I((1-2*y)*L)
    short=(qcap/I(z)).log()+sw.rho(I((1-2*y)*l))-g
    errors=I(3*L/2)*I(Q(8,27))*longcap*long_error(t)
    x=I((1-2*y-z/L)/y)
    atom=(1+x).log()/((1+x/2)*4*I(y))+errors
    return raw,errors*short,atom


@cache
def raw_average(l,L,n):
    return tuple(sum((hard(l,L,c+(b-c)*j/n)[i] for j in range(n)),B(0))/n for i in (0,1,2))


@cache
def mass_prefix(radius):
    assert 1<=radius<=2097152
    unit=10**13
    residual=np.arange(radius+1,dtype=np.int32)
    valid=np.ones(radius+1,dtype=bool)
    den=np.ones(radius+1,dtype=np.int32)
    for p in (2,3,5,7):valid[::p]=False
    for p in range(11,isqrt(radius)+1):
        if prime(p):
            valid[p*p::p*p]=False
            den[p::p]*=p-2
            residual[p::p]//=p
    # Every valid residual is 1 or a prime above sqrt(radius).
    den[valid]*=np.maximum(1,residual[valid]-2)
    values=np.zeros(radius+1,dtype=np.int64)
    values[valid]=unit//den[valid].astype(np.int64)
    lo=np.cumsum(values)
    values[valid]+=((unit%den[valid].astype(np.int64))!=0)
    return lo,np.cumsum(values)


@cache
def divisor_bound(n,upper):
    if n<1:return B(0)
    if n<=2097152:
        level=1<<(n-1).bit_length()
        return I(Q(int(mass_prefix(level)[int(upper)][n]),10**13))
    x=B(n)
    A=B(".57721" if not upper else ".57722")+B(2).log()+B(3).log()/2+B(5).log()/4+B(7).log()/6
    error=B("2.48")*(-x.log()/3).exp()
    if upper:
        # The denominator product exceeds .65 after the small-prime
        # product and the integer tail; certified just below.
        return B("0.241")*(x.log()+A)+error
    return B(".2365")*(x.log()+A)-error


@cache
def verify_euler_upper():
    primes=engine.prefixes()[0]
    head=B(1)
    for p in primes:
        if p>101:break
        if p>2:head*=1-1/B((p-1)**2)
    # Product tail >= 1 - sum_{n>=102} 1/(n-1)^2 >= 1-1/100.
    assert (B(5)/(32*head*(1-1/B(100)))).hi<B(".241").lo


def two_long_ramps(s,low,high):
    """Exact normalized convolution of the two independent genuine linear gates."""
    s=B(s.hi)
    if s.hi<=(2*low).lo:return B(0)
    assert s.hi<=B(1).hi and ((1-low)/low).log().hi<1
    def kernel(i,j):
        if s.hi<=(i+j).lo:return B(0)
        size=s-i-j
        if size.lo<0:
            # K is increasing and 0 <= K <= (s-i-j)_+.
            return type(s)(0,max(0,size.hi))
        f=i*j/s
        return size-(i-f)*((s-j)/i).log()-(j-f)*((s-i)/j).log()
    return maximum(B(0),3*(kernel(low,low)-2*kernel(low,high)+kernel(high,high))/
                         (2*(high-low)*(high-low)))


@dataclass(frozen=True)
class PrincipalBox:
    raw: object
    long_discrepancy: object
    short_correction: object
    small_complement: object
    principal: object
    spectral_factors: tuple
    radial_density: object


@cache
def radial_kernel(l,r,step):
    direct=import_module("r015-one-radial-directed")
    return B(direct.principal(l,r,step=step,kernel=two_long_ramps).hi)


@cache
def geometry(l,r):
    z=a*l; y=c
    _,harmonic,_=engine.cut(z)
    g=harmonic-I(z).log()-B(".26157")
    qcap=I((1-2*y)*r)
    short=(qcap/I(z)).log()+sw.rho(I((1-2*y)*l))-g
    # The reciprocal mass of the companion long prime shrinks with log(q).
    # A single Jensen average integrates this concave logarithm against du/u.
    logmass=(qcap/I(z)).log()
    upper=I((1-y)*r)
    J=((upper-I(z))/I(y*r)).log()
    zbound=maximum(B(".000222"),2*(-I(z)/2).exp()/I(z))
    abel=maximum(B(0),zbound-g)
    companion=logmass*((upper-(qcap-I(z))/logmass)/I(y*r)).log()+abel*J
    # Each of the two true linear gates is its own independent hard cutoff.
    # The interval discrepancy decreases, hence so does its four-cell upper sum.
    E=sum((long_error(I((c+(b-c)*j/4)*l)) for j in range(4)),B(0))/4
    factor=I(3*r/2)*I(Q(4,27))
    diff=factor*(2*E*companion+E*E*short)
    atom_error=factor*(2*E*J+E*E)
    x=I((1-2*y-z/r)/y)
    assert 0<x.lo and x.hi<1
    atom=(1+x).log()/((1+x/2)*4*I(y))+atom_error
    return diff,atom


def price(l,r,Rlo,Rhi,step=Q(1,40)):
    """Uniform principal, including collision and small-prime cofactor, with two spectral factors."""
    l,r,step=(Q(str(x)) for x in (l,r,step))
    Rlo,Rhi=int(Rlo),int(Rhi)
    assert Q("42.83")<=l<=r<=90 and 7<=Rlo<=Rhi
    assert B(Rhi).log().hi<I(Q(21,80)*l).lo
    verify_euler_upper()
    last=engine.cut(a*l)[0]
    volume=engine.cut(a*r)[2]
    G=divisor_bound(Rlo,False); d=I(Q(5,16))/(G*volume)
    primes=engine.prefixes()[0]
    requested=(a,(a+2*(1-2*c))/3)
    def missing(p):
        return divisor_bound(Rhi//p,True)/(B(p-2)*G)
    def protection(p):
        return 1/(1-missing(p))/(1-missing(p))
    factors=[]
    for slope in requested:
        lower=I(slope*l).exp()
        if lower.lo>=Rhi:factors.append(B(1));continue
        n=int(lower.lo)+1
        while not prime(n):n+=1
        factors.append(protection(n))
    upper=min(Rhi,int(I((1-2*c)*r).exp().hi))
    sumq=B(0)
    for p in primes:
        if p>upper:break
        if p>last:sumq+=(protection(p)-1)/p
    if upper>20000:
        tail=missing(20001)
        sumq+=(2-tail)*tail/(2*(1-tail)*(1-tail))
    raw=d*radial_kernel(l,r,step)
    long,atom=geometry(l,r)
    long*=d;hit=d*atom*sumq
    small=36*I(r)*Rhi*Rhi*(-2*I(l)).exp()/volume
    return PrincipalBox(raw,long,hit,small,raw+long+hit+small,tuple(factors),d)


def radius_ends(l,r):
    def endpoint(x):
        t=I((x-75)/3).exp()
        return I(19*x/80-4).exp()*(1+t)/(I(Q(49,30))+t)
    return int(endpoint(l).lo),int(endpoint(r).hi)


def check():
    terms={1:Q(1)}
    for p in range(11,801):
        if prime(p):
            terms.update({n*p:w/(p-2) for n,w in list(terms.items()) if n*p<=800})
    lower,upper=mass_prefix(1024);total=Q(0)
    for n in range(1,801):
        total+=terms.get(n,0)
        assert Q(int(lower[n]),10**13)<=total<=Q(int(upper[n]),10**13)
    for edge in (2*c,c+b,2*b):
        for delta in (Q(-1,10**12),0,Q(1,10**12)):
            val=two_long_ramps(I(edge+delta),I(c),I(b))
            assert val.hi>=0
    l=Q("42.83")
    p=price(l,l,293,293)
    assert p.principal.hi<B(".213212532").lo
    assert p.spectral_factors[0].hi<B("1.01827401").lo
    print("divisor prefixes, ramp corners, left price, and short calibration verified")


def corrected(l,L,radius,n):
    last,harmonic,_=engine.cut(a*l)
    volume=engine.cut(a*L)[2]
    p=last+1
    while not prime(p):
        p+=1
    lower,upper=mass_prefix(radius)
    G=Q(int(lower[-1]),10**13); d=I(Q(5,16))/I(G)/volume
    loss=Q(1)
    if radius>=p:
        assert p>7
        qmass=Q(int(upper[radius//p]),10**13)/((p-2)*G)
        loss=1/(1-qmass)**2
    raw,err,atom=raw_average(l,L,n)
    surcharge=Q(0)
    primes=engine.prefixes()[0]
    if last<radius:
        qend=min(radius,int(I((1-2*c)*L).exp().hi))
        for q in primes:
            if q>qend:break
            if q>last:
                missing=Q(int(upper[radius//q]),10**13)/((q-2)*G)
                value=(1/(1-missing)**2-1)/q
                surcharge+=Q(-(-(value.numerator*10**19)//value.denominator),10**19)
        if qend>20000:
            missing=Q(int(upper[radius//20001]),10**13)/((20001-2)*G)
            surcharge+=(2-missing)/(1-missing)**2*missing/2
    collision=atom*I(surcharge)
    return tuple(d*v for v in (raw,err,collision,raw+err+collision)),d,I(loss)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--n",type=int,default=8)
    parser.add_argument("--points",default="42.83,55,75")
    parser.add_argument("--radii",default="106,113,176,179,479")
    parser.add_argument("--box",action="store_true")
    parser.add_argument("--full",action="store_true")
    parser.add_argument("--step",default="1/40")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    with localcontext() as ctx:
        ctx.prec=47
        if args.check:
            check()
            raise SystemExit
        for item in args.points.split(","):
            pair=list(map(Q,item.split(":")));l,L=pair[0],pair[-1]
            if args.box or args.full:
                lo,hi=radius_ends(l,L)
                v=price(l,L,lo,hi,Q(args.step))
                values=[v.raw,v.long_discrepancy,v.short_correction,v.small_complement,v.principal,*v.spectral_factors]
                if args.full:
                    box=import_module("r015-one-switch-large").interval(l,L,lo,hi)
                    spec=sum((w*mult for w,mult in zip(box.base,v.spectral_factors)),B(0))
                    values.extend([spec,v.principal+spec])
                print(item,lo,hi,*(f"{x.hi:.12f}" for x in values),flush=True)
                continue
            raw,err,atom=raw_average(l,L,args.n)
            print("L",float(l),float(L),"raw,error",float(raw.hi),float(err.hi),flush=True)
            for R in map(int,args.radii.split(",")):
                v,d,loss=corrected(l,L,R,args.n)
                print(R,*(f"{j.hi:.9f}" for j in (*v,d,loss)),flush=True)

