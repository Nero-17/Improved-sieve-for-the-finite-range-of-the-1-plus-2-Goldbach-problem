"""Physical Selberg squares in the existing low two-window distribution bound.

The default is the all-active unit-group model. The full N,q deletions and
their exceptions must be supplied separately before declaring a certificate.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import combinations
from math import isqrt, prod
from unittest.mock import patch

engine=import_module("r012-moving-switch-box")
B,I=engine.B,engine.I


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


@cache
def coefficients(head,radius):
    # Coefficients on products of B_p, after exact character orthogonality.
    primes=[p for p in range(head+1,radius+1) if prime(p)]
    terms={():Q(1)}
    for p in primes:
        terms.update({d+(p,):v/(p-2) for d,v in list(terms.items()) if prod(d)*p<=radius})
    total=sum(terms.values())
    coeff=defaultdict(Q)
    for u,x in terms.items():
        for v,y in terms.items():
            common=set(u)&set(v)
            either=set(u)^set(v)
            for n in range(len(common)+1):
                for k in combinations(common,n):
                    keep=set(k)
                    multiplier=prod(p-2 for p in common-keep)*prod(3-p for p in keep)
                    coeff[tuple(sorted(either|keep))]+=x*y*multiplier
    assert coeff[()] == total
    return {f:c/total**2 for f,c in coeff.items() if c}


def marks(head,radius,l):
    coeff=coefficients(head,radius)
    tau=Q(9,2)/l
    headprimes=[p for p in range(3,head+1) if prime(p)]
    ratio=prod(Q(p-2,p-1) for p in headprimes)/prod(Q(p-2,p-1) for p in (3,5,7,11,13))
    spectrum=[]
    for dec in (False,True):
        single={p:(B(p).log()*I(tau)).exp() for p in headprimes+sorted({p for f in coeff for p in f})}
        if dec:
            for p in single:
                single[p]*=(I(Q(2*p-3,p*(p-2))).log()/2).exp()
        headfactor=prod(1+single[p] for p in headprimes)
        absolute=sum((I(abs(c))*prod((p-2)*single[p] for p in f) for f,c in coeff.items()),B(0))
        spectrum.append(I(ratio)*(headfactor*absolute-I(coeff[()])))
    return I(ratio*coeff[()]),*spectrum


def point(L,head,radius):
    l=Q(str(L))
    value=marks(head,radius,l)
    with engine._session_lock,patch.object(engine,"marks",lambda *_:value):
        # The low kernel uses only the marked triple's physical Q lower bound.
        # This dummy upper endpoint supplies its supported range check.
        w=max(radius,int(I(3*l/32).exp().hi)+1)
        return engine.switch(l,l,weights=[(min(head,13),w,None)])


if __name__=="__main__":
    from sys import argv
    for arg in argv[1:]:
        L,H,R=arg.split(",")
        p=point(L,int(H),int(R))
        print(L,H,R,p.principal[0],p.spectral[0],p.upper,flush=True)
