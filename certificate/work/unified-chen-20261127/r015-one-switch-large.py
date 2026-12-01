"""Positive dyadic sums for the finite physical square, including six-digit radii."""
from array import array
from bisect import bisect_right
from collections import defaultdict
from functools import cache
from itertools import combinations
from importlib import import_module
from math import gcd,isqrt,prod
from fractions import Fraction as Q
from dataclasses import dataclass

harm=import_module("r015-one-switch-harmonic")
exact=harm.exact
engine,B,I,sqrt=harm.engine,harm.B,harm.I,harm.sqrt
scale=10**12


unit_residue=[sum(gcd(k,210)==1 for k in range(1,j+1)) for j in range(210)]


def units(n):
    return 48*(n//210)+unit_residue[n%210]


@cache
def unit_divisors(n):
    root=isqrt(n)
    return 2*sum(units(n//j) for j in range(1,root+1) if gcd(j,210)==1)-units(root)**2


def power_root(k,K):
    if K&(K-1)==0:
        n=1<<k
        for _ in range(K.bit_length()-1):n=isqrt(n)
        return n
    lo,hi=0,1<<(k//K+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**K<=1<<k:lo=m
        else:hi=m
    return lo


def append_tail(groups,cap,R,K):
    min_primes=(11,13,17,19,23,29,31,37,41,43)
    for k in range((cap**K).bit_length(),(R**K).bit_length()+1):
        a=max(cap,power_root(k-1,K));b=min(R,power_root(k,K))
        if a>=b:continue
        n=units(b)-units(a)
        if not n:continue
        pr=1;h=Q(1);corr=Q(1)
        for p in min_primes:
            if pr*p>b:break
            pr*=p;h*=Q(p,p-2);corr*=1+Q(1,2*(p-2))
        assert pr*min_primes[-1]>b
        def upper(y):return (scale*y.numerator+y.denominator-1)//y.denominator
        spacing=upper(corr*Q(unit_divisors(b)-unit_divisors(a),a+1))
        g=groups.setdefault(k,[a+1,0,0,0,0,0])
        g[1]+=upper(h*Q(n,a+1));g[2]+=scale*n;g[3]+=scale*spacing
        g[4]+=n;g[5]+=spacing


def large_G(r):
    # 5/(32 C_2) times (log r + gamma_210), with the full error subtracted.
    log=B(r).log()
    return B(5)/(32*B(".66039846"))*(log+B("2.54634"))-B(".8")*(B("1.18")-B(".4")*log).exp()


@cache
def signed_box(lo,hi,K):
    """Signed coefficients at lo with an absolute envelope for every new pair."""
    starting=exact.source.coefficients(7,lo)
    G=1/starting[()]
    coeff=defaultdict(Q,{f:abs(value)*G*G for f,value in starting.items()})
    terms={():Q(1)}
    for p in range(11,hi+1):
        if not exact.source.prime(p):continue
        terms.update({d+(p,):h/(p-2) for d,h in list(terms.items()) if prod(d)*p<=hi})
    old=[(set(d),h) for d,h in terms.items() if prod(d)<=lo]
    extra=[(set(d),h) for d,h in terms.items() if prod(d)>lo]
    for i,(a,wa) in enumerate(extra):
        for j,(b,wb) in enumerate(old+extra[:i+1]):
            shared=a&b;one=a^b
            weight=wa*wb*(1 if j==len(old)+i else 2)
            for v in range(len(shared)+1):
                for sub in combinations(shared,v):
                    kept=set(sub)
                    local=prod(p-2 for p in shared-kept)*prod(p-3 for p in kept)
                    coeff[tuple(sorted(one|kept))]+=weight*local
    groups=defaultdict(lambda:[0,0])
    head=[t for i in range(4) for t in combinations((3,5,7),i)]
    def up(x):return (x.numerator*scale+x.denominator-1)//x.denominator
    for f,w in coeff.items():
        mass=w*prod(p-2 for p in f)
        for t in head:
            F=t+f
            if not F:continue
            d=prod(F)
            item=groups[(d**K).bit_length(),len(F)]
            space=prod((Q(2*p-3,p*(p-2)) for p in F),start=Q(1))
            item[0]+=up(mass);item[1]+=up(mass*space)
    return I(G),[(k,I(Q(s,scale)),I(Q(t,scale))) for (k,_),(s,t) in groups.items()]


@cache
def raw(R,K):
    # Inclusive integer prefix sums. All local rational operations on weights
    # have an upward or downward division, as appropriate for their role.
    cap=min(R,60000)
    least=array("I",range(cap+1))
    for p in range(2,isqrt(cap)+1):
        if least[p]!=p:continue
        for n in range(p*p,cap+1,p):
            if least[n]==n:least[n]=p
    hhi,hlo,js,ds=(array("Q",[0])*(cap+1) for _ in range(4))
    for labels in (hhi,hlo,js,ds):labels[1]=scale
    groups={}
    G=0
    def tag(n):return (n**K).bit_length() if n>1 else 0
    for n in range(1,cap+1):
        if n>1:
            p=least[n]; t=n//p
            if p<=7 or t%p==0 or not hhi[t]:continue
            hhi[n]=(hhi[t]+p-3)//(p-2)
            hlo[n]=hlo[t]//(p-2)
            js[n]=(js[t]*(p-3)+p-3)//(p-2)
            ds[n]=(ds[t]*(2*p-3)+p*(p-2)-1)//(p*(p-2))
        k=tag(n)
        g=groups.setdefault(k,[n,0,0,0,0,0])
        g[1]+=hhi[n];g[2]+=js[n];g[3]+=js[n]*ds[n]
        g[4]+=1;g[5]+=ds[n];G+=hlo[n]
    if R>cap:append_tail(groups,cap,R,K)
    indexed=sorted(groups.items())
    mins=[g[0] for _,g in indexed]
    # New bands u or v enter at most once in the ordered pair convolution.
    prefixes=[]
    partial=defaultdict(lambda:[0,0])
    for i,(k,g) in enumerate(indexed):
        for j,(t,f) in enumerate(indexed[:i+1]):
            count=1 if j==i else 2
            value=partial[k+t]
            value[0]+=count*g[4]*f[4];value[1]+=count*g[5]*f[5]
        prefixes.append([(b,s,t) for b,(s,t) in partial.items()])
    core=defaultdict(lambda:[0,0])
    for r,(rmin,rh,*_) in indexed:
        for j,(jmin,_,jmass,jsp,*_) in indexed:
            if rmin*jmin>R:break
            stop=bisect_right(mins,R//(rmin*jmin))-1
            m=rh*jmass;n=rh*jsp
            for k,s,t in prefixes[stop]:
                w=core[j+k]
                w[0]+=m*s;w[1]+=n*t
    signed=defaultdict(lambda:[0,0])
    for n in range(4):
        for ps in combinations((3,5,7),n):
            h=tag(prod(ps))
            d=prod((Q(2*p-3,p*(p-2)) for p in ps),start=Q(1))
            for k,(s,t) in core.items():
                if k+h==0:continue
                w=signed[k+h]
                w[0]+=s
                w[1]+=t*((scale*d.numerator+d.denominator-1)//d.denominator)
    denominator=large_G(R) if R>cap else I(Q(G,scale))
    return denominator,[(k,I(Q(s,scale**2)),I(Q(t,scale**6))) for k,(s,t) in signed.items()]


@cache
def small_G(r):
    """Exact divisor sum, requested only at the smaller radius R/q."""
    assert r>=1
    total=scale
    for n in range(11,r+1,2):
        if n%3==0 or n%5==0 or n%7==0:continue
        d=n; coeff=1
        for p in range(11,isqrt(n)+1,2):
            if d%p:continue
            d//=p
            if d%p==0:coeff=0;break
            coeff*=p-2
            if d==1:break
        if coeff:
            denom=coeff*(d-2 if d>1 else 1)
            total+=(scale+denom-1)//denom
    return I(Q(total,scale))


def correction(loglower,Rlo,Rhi,Glo):
    # Include a possible prime at an endpoint of either short band.
    x=I(loglower).exp()
    if x.lo>Rhi:return B(1)
    p=max(11,int(x.lo))
    while p<=Rhi and not exact.source.prime(p):p+=1
    if p>Rhi:return B(1)
    portion=engine.sw.arithmetic.smaller(B(1),small_G(Rhi//p)/Glo)/(p-2)
    return 1/((1-portion)*(1-portion))


@dataclass(frozen=True)
class SpectralBox:
    base:tuple
    q_factors:tuple
    spectral:object
    small_complements:object
    denominator_lower:object
    normalization_product_lower:object


def prime_spacing(l,r,xi,eta,harmonic):
    """Bound B/(U H), with B/m the off-diagonal price at odd modulus m."""
    delta=eta-xi
    # After v=log(U/t)/L the positive integrand decreases with L.
    total=B(0)
    for i in range(8):
        lo=delta*i/8;hi=delta*(i+1)/8
        total+=B("1.25506")/I(eta-hi)*2/I(l)*(
            I(-lo*l/2).exp()-I(-hi*l/2).exp())
    tail=I(-delta*r/2).exp()
    assert I(-delta*l/2).exp().hi<B(".5").lo
    total-=2*tail*(1-tail)/I(xi*r)
    assert total.lo>0
    return engine.sw.arithmetic.smaller(B(".5"),total/harmonic)


def interval(left,right,Rlo,Rhi,K=8,*,prime_bound=False,precise_small=False):
    """Directed high-ramp spectrum on a closed box, before the ordinary N-refund.

    Rlo <= floor(R(L)) <= Rhi, where the smooth physical real radius is at
    most Rhi+1. The authors' q-adjusted prime majorant is priced here; its
    calibration is at most the displayed q_factors after the N-refund.
    """
    l,r=Q(str(left)),Q(str(right))
    a,c,b=Q(3,32),Q(31,96),Q(65,192)
    assert Q("42.83")<=l<=r<=90 and 1<=Rlo<=Rhi
    assert I(c*l).exp().lo>Rhi+1
    if precise_small:
        G,groups=signed_box(Rlo,Rhi,K)
    else:
        G,groups=raw(Rhi,K)
        if Rlo<Rhi:G=raw(Rlo,K)[0]
    V=engine.cut(a*r)[2]
    pref=3*I(l)*I(Q(5,16))/(2*V)*(-I(l)/2).exp()*B(".25457")/(G*G)
    edges=a,(a+2*(1-2*c))/3,1-2*c
    values=[]; mult=[]
    for xi,eta in zip(edges,edges[1:]):
        hat=exact.kernel(l,xi,c,b,1)
        harmonic=I(eta/xi).log()+B(".002")
        factor=prime_spacing(l,r,xi,eta,harmonic) if prime_bound else B(".5")
        space=I(eta*l).exp()*factor
        assert (2*(-I(eta*l)/2).exp()/I(eta*l)+B(".000222")).hi<B(".002").lo
        value=sum((sqrt(exact.fourth_at(k*B(2).log()/K,hat)*s*(s+space*t)) for k,s,t in groups),B(0))
        values.append(pref*sqrt(harmonic)*value)
        mult.append(correction(xi*l,Rlo,Rhi,G))
    spec=sum((x*y for x,y in zip(values,mult)),B(0))
    small=36*I(r)*Rhi**2*(-2*I(l)).exp()/V
    return SpectralBox(tuple(values),tuple(mult),spec,small,G,V)


def smooth(left,right,delta,K=8):
    l,r,step=map(lambda z:Q(str(z)),(left,right,delta))
    assert 0<=step<=Q(3,2)
    def endpoint(x):
        return (I(19*x/80-4)-I(step)*I(-(x-Q("42.83"))/6).exp()).exp()
    Rlo=int(endpoint(l).lo);Rhi=int(endpoint(r).hi)
    return Rlo,Rhi,interval(l,r,Rlo,Rhi,K)


def rational_radius(left,right,K=8,*,prime_bound=False,precise_small=False):
    """Use the single moving physical radius selected for the R015 test."""
    l,r=map(lambda z:Q(str(z)),(left,right))
    def endpoint(x):
        t=I((x-75)/3).exp()
        return I(19*x/80-4).exp()*(1+t)/(I(Q(49,30))+t)
    Rlo=int(endpoint(l).lo);Rhi=int(endpoint(r).hi)
    return Rlo,Rhi,interval(l,r,Rlo,Rhi,K,prime_bound=prime_bound,precise_small=precise_small)


def price(L,R,K=8):
    L=Q(str(L));a,c,b=Q(3,32),Q(31,96),Q(65,192)
    G,groups=raw(R,K)
    V=engine.cut(a*L)[2]
    pref=3*I(L)*I(Q(5,16))/(2*V)*(-I(L)/2).exp()*B(".25457")/(G*G)
    edges=a,(a+2*(1-2*c))/3,1-2*c
    out=[]
    for xi,eta in zip(edges,edges[1:]):
        hat=exact.kernel(L,xi,c,b,1);space=I(eta*L).exp()/2
        assert (2*(-I(eta*L)/2).exp()/I(eta*L)+B(".000222")).hi<B(".002").lo
        value=sum((sqrt(exact.fourth_at(k*B(2).log()/K,hat)*s*(s+space*t)) for k,s,t in groups),B(0))
        out.append(pref*sqrt(I(eta/xi).log()+B(".002"))*value)
    return out,G


if __name__=="__main__":
    from sys import argv
    for q in argv[1:]:
        if q.startswith(("box=","prime=","signed=")):
            branch,arguments=q.split("=")
            l,r,*K=arguments.split(",")
            m,n,p=rational_radius(l,r,int(K[0]) if K else 8,prime_bound=branch!="box",precise_small=branch=="signed")
            print(q,m,n,p.denominator_lower.lo,*[v.hi for v in p.base],
                  p.spectral.hi,p.small_complements.hi,flush=True)
            continue
        L,R,*K=q.split(",")
        a,g=price(L,int(R),int(K[0]) if K else 8)
        print(q,g.lo,*[s.hi for s in a],sum(a,B(0)).hi,flush=True)
