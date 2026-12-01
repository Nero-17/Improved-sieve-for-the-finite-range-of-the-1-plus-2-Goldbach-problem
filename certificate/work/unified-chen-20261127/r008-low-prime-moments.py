"""Integer wheel moments below 17³·19 and marked prime moments for the low sieve."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb, gcd, isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'our-proof-chen-source'/'certificate'))
from bounds import I,Interval,SCALE,exp,log

packet=import_module('r008-prime-moments')
wheel=packet.wheel
small=tuple(p for p in packet.small if p>2)+(59,61,67,71)
knots={71}
while max(knots)<70000:knots.add(4*max(knots)//3+1)

def lower(x):return Q(I(x).lo,SCALE)
def upper(x):return Q(I(x).hi,SCALE)
def root(x):
    v=I(x)
    return Interval(isqrt(v.lo*SCALE),isqrt(v.hi*SCALE)+1)

@cache
def rough(x):
    """Unit and primes above 13, by unordered factorizations into two or three terms."""
    if not 1<=x<17**3*19:
        raise ValueError("The only admissible four-factor product must be 17^4")
    tally=list(wheel(x))
    for p in range(17,isqrt(x)+1,2):
        if gcd(p,30030)!=1:continue
        for j,(u,v) in enumerate(zip(wheel(p-1),wheel(x//p))):
            tally[j]-=p**j*(v-u)
    for q in range(17,isqrt(x)+1,2):
        if q**3>x:break
        if gcd(q,30030)!=1:continue
        for p in range(q+2,x//(q*q)+1,2):
            if gcd(p,30030)!=1:continue
            for j,(u,v) in enumerate(zip(wheel(q-1),wheel(x//(q*p)))):
                tally[j]+=(p*q)**j*(v-u)
    return tuple(tally)

def segments(A,B):
    edges=sorted({A,B}|{x for x in knots if A<x<B})
    return tuple(zip(edges,edges[1:]))

@cache
def moments(A,B):
    counts=[v-u for u,v in zip(rough(A),rough(B))]
    n=counts[0]
    if not n:return tuple(counts),(Q(0),)*4
    m=[sum(comb(j,k)*(-1)**(j-k)*counts[k] for k in range(j+1)) for j in range(5)]
    if n*m[2]==m[1]**2:
        t=Q(m[1],n)
        return tuple(counts),(n/t,n/t,n/t**2,n/t**2)
    a,b=A,B-1
    D=Q(6,a*a+4*a*b+b*b); C=(a+b)*D
    T=n-2*C*m[1]+(C*C+2*D)*m[2]-2*C*D*m[3]+D*D*m[4]
    first=2*C*n-(C*C+2*D)*m[1]+2*C*D*m[2]-D*D*m[3]
    second=(3*C*C-2*D)*n-(2*C**3+2*C*D)*m[1]+(4*C*C*D-D*D)*m[2]-2*C*D*D*m[3]
    assert T>=0
    return tuple(counts),(first+T/b,first+T/a,second+(1+2*C*b)*T/b**2,second+(1+2*C*a)*T/a**2)

@cache
def scalar(A,B):
    """S1 and S2 bounds and upper/lower bounds for sum 1/[p(p-1)]."""
    gs=[Q(1,p-1) for p in small if A<p<=B]
    mu=sum(gs,Q(0));s=sum((g*g for g in gs),Q(0))
    corr=sum((g*g/(1+g) for g in gs),Q(0))
    sums=[mu,mu,s,s,corr,corr]
    for a,b in segments(max(A,71),B) if B>71 else ():
        _,p=moments(a,b)
        sums=[x+y for x,y in zip(sums,(*p,p[2]/(1+Q(1,a)),p[3]/(1+Q(1,b-1))))]
    return tuple(sums)

@cache
def volume(B):
    v=prod(Q(p-2,p-1) for p in small if p<=B)
    if B<=71:return v
    _,mu,_,s,_,_=scalar(71,B)
    return v*lower(exp(-mu-s/2-s/(3*70)))

@cache
def volume_upper(B):
    v=prod(Q(p-2,p-1) for p in small if p<=B)
    if B<=71:return v
    mu,_,s,_,_,_=scalar(71,B)
    return v*upper(exp(-mu-s/2))

def rank(B):
    if B<=71:return sum(p<=B for p in small)
    return rough(B)[0]+4

@cache
def prime_at(index):
    assert index>=1
    if index<=len(small):return small[index-1]
    lo,hi=71,3000
    assert index<=rank(hi)
    while hi-lo>1:
        mid=(hi+lo)//2
        if rank(mid)<index:lo=mid
        else:hi=mid
    return hi

def convolution(a,b,j):
    return [sum((a[i]*b[d-i] for i in range(d+1)),I(0)) for d in range(j+1)]

@cache
def signed(A,B,J):
    e=[I(1)]+[I(0)]*J
    for p in small:
        if A<p<=B:
            for j in range(J,0,-1):e[j]+=e[j-1]*Q(1,p-1)
    for a,b in segments(max(A,71),B) if B>71 else ():
        cnt,(u,v,s,t)=moments(a,b); n=cnt[0]
        mu=Interval(I(u).lo,I(v).hi); sq=Interval(I(s).lo,I(t).hi)
        E=exp(v+t/2)*(exp(t/(3*(a-1)))-1)
        q=[I(1),mu]
        for j in range(2,J+1):q.append((mu*q[-1]-sq*q[-2])/j)
        tail=[q[0],mu]
        if J>=2:tail.append(((mu*mu-sq)/2).positive())
        for j in range(3,J+1):tail.append(Interval(max(0,(q[j]-E).lo),(q[j]+E).hi))
        for j in range(n+1,J+1):tail[j]=I(0)
        e=convolution(e,tail,J)
    return e

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def times(a,b):return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+2*a[1]*b[1]+a[2]*b[0])
def coeff(c,a):return tuple(c*x for x in a)
unit=(I(1),I(0),I(0));zero=(I(0),)*3

def small_jet(p,weighted,head=False):
    w=root(Q(2*p-3,p*(p-2))) if weighted else I(1)
    if not head:w*=Q(p-2,p-1)
    return (w,w*log(p),w*log(p)*log(p))

@cache
def group(A,B,weighted):
    c,s=moments(A,B)
    n=c[0]
    if not n:return 0,zero
    mean=Q(c[1],n); lm=log(mean); la=log(A)
    if not weighted:
        return n,tuple(n*v-s[0]*w for v,w in zip((I(1),lm,lm*lm),(I(1),la,la*la)))
    factor=root(Q((B-2)*(2*B-3),B*(B-1)**2))*root(B)
    variance=Q(c[2])-n*mean*mean
    return n,tuple(factor*(n*v/root(mean) +Q(3,8)*w*variance/(A*A*root(A)))
                   for v,w in zip((I(1),lm,lm*lm),(I(1),la,la*la)))

@cache
def marked(A,B,J,weighted,ordinary=0):
    e=[unit]+[zero]*J
    for p in small:
        if A<p<=B:
            if ordinary:
                gp=Q(1,p-1);g=(I(1-ordinary*gp),(1-gp)*log(p),I(0))
            else:g=small_jet(p,weighted)
            for j in range(J,0,-1):e[j]=add(e[j],times(e[j-1],g))
    for a,b in segments(max(A,71),B) if B>71 else ():
        n,marks=group(a,b,weighted)
        if not n:continue
        if ordinary:
            marks=(I(n-ordinary*moments(a,b)[1][0]),marks[1],I(0))
        means=coeff(Q(1,n),marks)
        v=unit; block=[unit]
        for d in range(1,J+1):
            v=times(v,means)
            block.append(coeff(comb(n,d) if d<=n else 0,v))
        new=[zero]*(J+1)
        for d in range(J+1):
            for j in range(d+1):new[d]=add(new[d],times(e[j],block[d-j]))
        e=new
    return e

@cache
def head(B,weighted):
    v=unit
    for p in small:
        if p<=B:v=times(v,add(unit,small_jet(p,weighted,True)))
    return v
