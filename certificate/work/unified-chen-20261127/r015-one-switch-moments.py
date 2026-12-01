"""Finite conductor pricing with the original two long ramps and a sharp short sieve."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import combinations
from math import prod

source=import_module("r015-one-switch-probe")
engine=source.engine
B,I=source.B,source.I
sqrt=engine.sw.root


@cache
def conductor_groups(head,radius):
    # Each group carries upper bounds for its unweighted and spacing-weighted
    # character count. The full head contributes exactly one copy per subset.
    headprimes=[p for p in (3,5,7,11,13) if p<=head]
    supports=[p for n in range(len(headprimes)+1) for p in combinations(headprimes,n)]
    marks=defaultdict(lambda:[0,0])
    scale=10**14
    def integer_upper(x):
        return (scale*x.numerator+x.denominator-1)//x.denominator
    for f,c in source.coefficients(head,radius).items():
        mass=abs(c)*prod(p-2 for p in f)
        for t in supports:
            primes=t+f
            modulus=prod(primes)
            if modulus==1:continue
            spacing=prod((Q(2*p-3,p*(p-2)) for p in primes),start=Q(1))
            key=modulus.bit_length(),len(primes)
            item=marks[key]
            item[0]+=integer_upper(mass)
            item[1]+=integer_upper(mass*spacing)
    return [(k,I(Q(s,scale)),I(Q(t,scale))) for (k,_),(s,t) in marks.items()]


def kernel(L,xi,c,b,fall,half=False):
    ell=I(L)
    u,A=I(c*L),I(b*L)
    end=I((1-xi-c)*L)
    rise=A-u
    fall=I(fall)
    if half:
        end=I((1-xi)/2*L)
    assert end.lo>A.hi
    H=(end/A).log()+rise/(2*u)+fall/(2*end)
    C=2/A
    D=2/(rise*u)+2/(fall*end)+2/(A*A)+2/(end*end)
    assert (H*D-C*C).lo>0
    # The explicit tail for prime powers of degree three and higher.
    p=(u/3).exp()
    tail=(1+3/p)/(6*(1-1/sqrt(B(2))))+(1+1/p)/(3*(1-1/sqrt(p)))
    rem=H*(-u/2).exp()/(1-(-2*u).exp())+(((end+fall)/u).log()
          +engine.sw.rho(u/2)+engine.sw.rho((end+fall)/2))/2+tail*(-u/6).exp()
    v=engine.sw.arithmetic.larger(B("1.25"),sqrt(D/H))
    q=engine.sw.arithmetic.larger(H*v*v+C*C/H,D+C*C*v*v/D)/(2*v)
    h=rem+q*(B(".2")+engine.sw.arithmetic.larger(B(0),((v+B("1.5"))/4).log()))
    J=C*(2+(H*D/(C*C)).log())/B("3.14159")
    Q0=rem+J*(B(".2")+(4+D/C).log())+C/B("3.14159")
    return q,h,J,Q0


def fourth_at(logf,hat):
    q,h,j,constant=hat
    x=h/q+B("4.72").log()+logf
    a=constant+j*logf
    return q*q*q*(a*(x*x*x+3*x*x+6*x+6)+j*(3*x*x+12*x+18))


def price(L,radius,head=7,fall=2):
    L=Q(str(L)); a,c,b=Q(3,32),Q(31,96),Q(65,192)
    V=engine.cut(a*L)[2]
    H=I(prod((Q(p-2,p-1) for p in (3,5,7,11,13) if p<=head),start=Q(1)))
    common=3*I(L)*H/(2*V)*(-I(L)/2).exp()*B(".25457")
    edges=(a,(a+2*(1-2*c))/3,1-2*c)
    result=[]
    groups=conductor_groups(head,radius)
    for xi,eta in zip(edges,edges[1:]):
        harm=I(eta/xi).log()+B(".002")
        assert (2*(-I(eta*L)/2).exp()/I(eta*L)+B(".000222")).hi<B(".002").lo
        hat=kernel(L,xi,c,b,fall)
        values={k:sqrt(fourth_at(k*B(2).log(),hat)) for k,s,t in groups}
        spacing=I(eta*L).exp()/2
        value=sum((values[k]*sqrt(s*(s+spacing*t)) for k,s,t in groups),B(0))
        result.append(common*sqrt(harm)*value)
    return result


if __name__=="__main__":
    from sys import argv
    for entry in argv[1:]:
        L,R,fall=entry.split(",")
        p=price(L,int(R),fall=Q(fall))
        print(entry,*[v.hi for v in p],sum(p,B(0)).hi,flush=True)
