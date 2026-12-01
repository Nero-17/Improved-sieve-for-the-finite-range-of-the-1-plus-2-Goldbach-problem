"""Uniform parity bounds from primes and semiprimes absent from the opposite class."""
from fractions import Fraction as Q
from functools import cache
from math import prod,isqrt
from importlib import import_module
from bisect import bisect_right

u=import_module('r005-smooth-check')

@cache
def prepare(w):
    ps=u.primes(251); wheel=[p for p in ps if p<=w]
    delta=prod(Q(p-1,p) for p in wheel);C=2**(len(wheel)-2)
    mu=prod(1/(1-1/u.lo(u.root(p))) for p in wheel)
    exact=[Q(0)]*252
    count=[0,0]
    for n in range(1,252):
        divisors=[p for p in ps if n%p==0]
        if all(p>w and n%(p*p)!=0 for p in divisors):
            count[len(divisors)%2]+=1
        exact[n]=Q(max(count),n)/delta
    for n in range(250,0,-1): exact[n]=max(exact[n],exact[n+1])
    endpoints=[u.lo(u.log(251))]+[Q(i,4) for i in range(23,129)]
    slabs=[]
    for a,b in zip(endpoints,endpoints[1:]):
        small=u.lo(u.exp(a));big=u.up(u.exp(b));assert small>250
        even=1+(C+len(wheel))/(delta*small)-1/(delta*b)
        semis=Q(0)
        for j,p in enumerate(ps,1):
            if p>w and p*p<=small and 17*p<=small:
                semis+=max(0,1/(p*(b-u.lo(u.log(p))))-j/small)
        odd=1+Q(C-1,1)/(delta*small)-semis/delta
        parity=u.up((1+C*u.exp(-a)/delta+Q(1,4345)/delta**2+mu*u.exp(-a/2)/delta)/2)
        slabs.append((b,min(max(even,odd),parity)))
    tail=u.up((1+C*u.exp(-32)/delta+Q(1,4345)/delta**2+mu*u.exp(-16)/delta)/2)
    highest=tail
    for j in range(len(slabs)-1,-1,-1):
        highest=max(highest,slabs[j][1]);slabs[j]=(slabs[j][0],highest)
    return exact,slabs,tail

@cache
def initial(w,log_min):
    exact,slabs,tail=prepare(w)
    lower=u.lo(u.exp(log_min));index=max(1,lower.numerator//lower.denominator)
    if index<251:return max(exact[index],slabs[0][1])
    return next((x for b,x in slabs if log_min<=b),tail)

primes=u.primes(251)

@cache
def legendre(n,k):
    if n<2 or k==0:return n
    if primes[k-1]>n:return 1
    return legendre(n,k-1)-legendre(n//primes[k-1],k-1)

@cache
def primepi(n):
    if n<=251:return bisect_right(primes,n)
    assert n<=251**2
    k=bisect_right(primes,isqrt(n))
    return legendre(n,k)+k-1

@cache
def signed_counts(n,c):
    if n<1:return 0,0
    even=1;odd=max(0,primepi(n)-primepi(c))
    for p in primes:
        if p*p>n:break
        if p>c:
            a,b=signed_counts(n//p,p);even+=b;odd+=a-1
    return even,odd

@cache
def signed_slabs(w,cap=251**2):
    wheel=[p for p in primes if p<=w]
    delta=prod(Q(p-1,p) for p in wheel);C=2**(len(wheel)-2)
    mu=prod(1/(1-1/u.lo(u.root(p))) for p in wheel)
    def parity(a):
        return u.up((1+C*u.exp(-a)/delta+Q(1,4345)/delta**2+mu*u.exp(-a/2)/delta)/2)
    def ehi(a):
        x=u.up(u.exp(a));return x.numerator//x.denominator
    end=u.lo(u.log(cap)); start=u.lo(u.log(251)); slabs=[]
    for n in range(1,251):
        e,o=signed_counts(n,w);slabs.append((u.up(u.log(n+1)),Q(e,n)/delta,Q(o,n)/delta))
    edges=[start]+[Q(i,8) for i in range(ceilq(8*start),ceilq(8*end))]+[end]
    for a,b in zip(edges,edges[1:]):
        s=u.lo(u.exp(a));e,o=signed_counts(min(cap,ehi(b)),w)
        slabs.append((b,e/(delta*s),o/(delta*s)))
    edges=[end]+[Q(i,4) for i in range(ceilq(4*end),129)]
    for a,b in zip(edges,edges[1:]):
        small=u.lo(u.exp(a))
        ev=1+(C+len(wheel))/(delta*small)-1/(delta*b)
        semis=sum((max(0,1/(p*(b-u.lo(u.log(p))))-j/small)
                   for j,p in enumerate(primes,1) if p>w and max(p*p,17*p)<=small),Q(0))
        od=1+Q(C-1,1)/(delta*small)-semis/delta
        slabs.append((b,min(ev,parity(a)),min(od,parity(a))))
    e=o=parity(32)
    for i in range(len(slabs)-1,-1,-1):
        b,x,y=slabs[i];e=max(e,x);o=max(o,y);slabs[i]=(b,e,o)
    return slabs,parity(32)

def ceilq(x):return -(-x.numerator//x.denominator)

@cache
def signed_initial(w,b):
    rows,tail=signed_slabs(w)
    return next(((e,o) for h,e,o in rows if b<=h),(tail,tail))

@cache
def capped_counts(n,c,upper):
    if upper>=n:return signed_counts(n,c)
    if n<1:return 0,0
    even=1;odd=max(0,primepi(upper)-primepi(c))
    for p in primes:
        if p>upper or p*p>n:break
        if p>c:
            a,b=capped_counts(n//p,p,upper);even+=b;odd+=a-1
    return even,odd

@cache
def capped_slabs(w,c,log_top,extended=False,raw=False):
    cap=251**2;lo=u.lo(u.log(251));hi=u.lo(u.log(cap))
    x=u.up(u.exp(log_top));top=x.numerator//x.denominator
    top_pi=Q(primepi(top)) if top<=cap else u.up(Q('1.256')*u.exp(log_top)/log_top)
    c=min(c,251);smallwheel=[p for p in primes if p<=w]
    delta=prod(Q(p-1,p) for p in smallwheel)
    choices=[]
    for sz in range(len(smallwheel),bisect_right(primes,min(c,43))+1):
        choices.append((primes[sz-1],prod(Q(p-1,p) for p in primes[:sz]),2**(sz-2),sz))
    parity=[]
    if extended:
        for sz in range(len(smallwheel),bisect_right(primes,c)+1):
            d=prod(Q(p-1,p) for p in primes[:sz])
            P=prod(1/(1-1/u.lo(u.root(p))) for p in primes[:sz])
            parity.append((d+Q(1,4345)/d,2**(sz-2),P))
    def sign_bound(a,fallback):
        if not parity:return fallback
        inverse=u.up(u.exp(-a));inverse_root=u.up(u.exp(-a/2))
        return min(fallback,min((d+C*inverse+P*inverse_root)/(2*delta) for d,C,P in parity))
    rows=[]
    lowers=[]
    for n in range(1,251):
        e,o=capped_counts(n,c,min(top,cap));rows.append((u.up(u.log(n+1)),Q(e,n)/delta,Q(o,n)/delta));lowers.append(u.lo(u.log(n)))
    edges=[lo]+[Q(i,8) for i in range(ceilq(8*lo),ceilq(8*hi))]+[hi]
    for a,b in zip(edges,edges[1:]):
        ub=u.up(u.exp(b));n=min(cap,ub.numerator//ub.denominator)
        e,o=capped_counts(n,c,min(top,cap));s=u.lo(u.exp(a));rows.append((b,e/(delta*s),o/(delta*s)));lowers.append(a)
    base,tail=signed_slabs(w);edges=[hi]+[Q(i,4) for i in range(ceilq(4*hi),129)]
    for a,b in zip(edges,edges[1:]):
        s=u.lo(u.exp(a));ev,od=signed_initial(w,a)
        for ww,d,C,sz in choices:
            all_semi=Q(0);large_semi=Q(0)
            for j,p in enumerate(primes,1):
                if p<=ww or max(17*p,p*p)>s: continue
                x=1/(p*(b-u.lo(u.log(p))))
                all_semi+=max(0,x-j/s);large_semi+=max(0,x-max(top_pi,j)/s)
            ev=min(ev,(d+(C+sz)/s-1/b-large_semi)/delta)
            od=min(od,(d+(C-1)/s-all_semi-max(0,1/b-top_pi/s))/delta)
        both=sign_bound(a,max(ev,od));rows.append((b,min(ev,both),min(od,both)));lowers.append(a)
    tail=sign_bound(Q(32),tail);e=o=tail
    if raw:return list(zip(lowers,rows)),tail
    for j in range(len(rows)-1,-1,-1):
        b,x,y=rows[j];e=max(e,x);o=max(o,y);rows[j]=(b,e,o)
    return rows,tail

@cache
def capped_initial(w,c,log_top,argument,extended=False):
    rows,t=capped_slabs(w,c,log_top,extended)
    return next(((e,o) for h,e,o in rows if argument<=h),(t,t))
