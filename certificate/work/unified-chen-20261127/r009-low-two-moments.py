"""The low switched sieve with raw reciprocal moments and no log-prime column."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import prod
from unittest.mock import patch

one = import_module('r009-low-shared-inputs')
I,m,log,logi,box=one.I,one.m,one.log,one.logi,one.box
lower,upper=one.lower,one.upper
small=one.base.local_odds(179)
# n, downward-rounded first and second reciprocal moment, above 179. Widths 2,3 units.
table={179:(0,0,0),359:(31,12004069,4840687),661:(80,21803833,6864436),
       941:(119,26686692,7481778)}
ordinary={52:('.179066836828','.183884429562'),60:('.171950422185','.173150511398'),
          68:('.168852574127','.171716727891'),73:('.179610159440','.181447396030')}


@cache
def raw(x,k):
    if x<=179: return I(sum(Q(1,p**k) for p in small if p<=x))
    n,first,second=table[x]
    if k==0: return I(n+len(small))
    return raw(179,k)+(box(Q(first,10**8),Q(first+2,10**8)) if k==1 else
                       box(Q(second,10**10),Q(second+3,10**10)))


def count(x):
    return int(lower(raw(x,0)))


def harmonic(x):
    return Q(1,2)+raw(x,1)


def shifted(l,r,k):
    head=sum((Q(1,(p-1)**k) for p in small if l<p<=r),Q(0))
    if r<=179: return I(head)
    l=max(179,l)
    onep,two=(raw(r,j)-raw(l,j) for j in (1,2))
    dilation=box(1+Q(1,r-1),1+Q(1,l))
    if k==1: return head+onep+two*dilation
    assert k==2
    return head+two*dilation*dilation


def volume(c):
    v=prod(Q(p-2,p-1) for p in small if p<=c)
    if c<=179: return I(v)
    g,t=shifted(179,c,1),shifted(179,c,2)
    return v*one.base.exp(lower(-g-t/2-t/(3*178)))


def theta(l,r):
    exact=sum((log(p) for p in small if l<p<=r),I(0))
    if r<=179: return exact
    l=max(l,179)
    n=count(r)-count(l)
    if not n: return exact
    first,second=(raw(r,k)-raw(l,k) for k in (1,2))
    # Second-degree majorant for -log(1-w), 0 <= w <= 1-(l+1)/r.
    A=l+1
    h=1-Q(A,r)
    coef=(log(Q(r,A))-h)/(h*h)
    top=n*log(A)+n-A*first+coef*(n-2*A*first+A*A*second)
    bot=n*logi(I(n)/first)
    return exact+box(lower(bot),upper(top))


def positive(l,r,nlo,nhi,th,inv,g,degree,weighted):
    x,y=log(l),log(r)
    if weighted:
        avg=upper(inv)/nhi
        v=-logi(I(avg))
        mass=nhi*m.root(2*avg)
        mark=(mass,mass*v,mass*v*v)
    else:
        mark=(I(nhi),th,(x+y)*th-nlo*x*y)
    powers=[one.one_jet]
    for j in range(1,degree+1):
        powers.append(tuple(v/j for v in m.times(powers[j-1],mark)))
    return powers


def marks(l,r,degree,weighted):
    coeff=[one.one_jet]+[one.zero_jet]*degree
    for p in small:
        if l<p<=r:
            atom=m.small_jet(p,weighted)
            for j in range(degree,0,-1):
                coeff[j]=m.add(coeff[j],m.times(coeff[j-1],atom))
    if r<=179: return coeff
    l=max(179,l)
    n=count(r)-count(l)
    return one.multiply(coeff,positive(l,r,n,n,theta(l,r),raw(r,1)-raw(l,1),None,degree,weighted),degree)


def inner(head,middle):
    coeff=[I(1)]+[I(0)]*4
    for p in small:
        if head<p<=middle:
            for j in range(4,0,-1): coeff[j]+=coeff[j-1]/(p-1)
    return coeff


def run():
    # Rosser--Schoenfeld gives theta(T)<T at all four remote endpoints.
    with patch.multiple(one,small=small,odd_block=shifted,ordinary_harmonic=harmonic,volume=volume,
                        marks=marks,positive_block=positive,principal_coefficients=inner,
                        count=count,prefix=lambda c,k:theta(2,c) if k==0 else None,
                        upper_theta=lambda t,prime_count:I(t)):
        assert one.first_row(('.190159832622','.191429293458')).lo>I('.00028915').hi
        for row in one.rows:
            assert one.calculate(row,ordinary[row[0]]).lo>I('.00014490').hi


if __name__=='__main__':
    run()
