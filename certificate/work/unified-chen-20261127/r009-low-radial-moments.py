"""Uniform low-range switched principal cost by two radial moments and one logarithm."""
from fractions import Fraction
from importlib import import_module
from math import factorial

old = import_module('r008-low-inverse-wheel')
prices = old.both.s
B = import_module('r008-long-two-switch').B
Q = Fraction


def kernel(x):
    return (1+x).log()/(1+x/2)


def derivative(x):
    return (1/(1+x)-kernel(x)/2)/(1+x/2)


def continuous(upper, Y, Z):
    """Integral of H((upper-u)/Y) du/u, evaluated by positive atanh moments."""
    if upper.hi <= Z.lo:
        return B(0)
    assert upper.lo > Z.hi
    scale = upper+2*Y
    b = upper/scale
    y = (upper-Z)/(scale-Z)
    moment = (b/(b-y)).log()
    power = B(1)
    total = B(0)
    for j in range(1,6):
        power *= y
        moment = b*moment-power/j
        if j in (1,3):
            total += moment/j
    return 4*Y/scale*(total+moment/(5*(1-y*y)))


def moments(L):
    """Integrate the six exponentials against 1, v and v² over the half-line."""
    coeff = (B(1),-1-1/L,1/(2*L),1/(6*L),1/(12*L),1/(4*L))
    return [factorial(n)*sum((c/k**(n+1) for k,c in enumerate(coeff,2)),B(0))
            for n in range(3)]


def integral(Lval, beta, Zval, gap):
    L,Y,Z= B(Lval), B(beta*Lval), B(Zval)
    T=L-2*Y
    mass,first,second=moments(L)
    mean=first/mass
    variance=second-first*first/mass
    split=B('2.5')
    near=derivative((T-split-Z)/Y)/(Y*(T-split))
    far=1/(Y*Z)
    assert (T-split).lo>Z.hi and mean.hi<split.lo and near.hi<far.lo
    main=mass*continuous(T-mean,Y,Z)+near*variance/2+(far-near)*(-2*split).exp()/8
    x=(T-Z)/Y
    height=kernel(x)
    D=B(gap)
    if D.lo>0:
        main-=D*(mass*kernel((T-Z-mean)/Y)-variance/(Y*Y))
    else:
        assert D.hi<=0
        main-=D*mass*height
    slope=derivative(x)
    h=(1/Z+1/(Z+4))/2
    err=4*(-Z/2).exp()*mass/Y*(slope*h+(1-slope)/(T-Z)*(2/(Z+2)+mean*h))
    if (1-2*beta)*Lval>18:
        err+=B('.12')*18*B(-9).exp()*mass*kernel((T-18)/Y)
    return 3*(main+err)/(2*B(beta))


def run():
    old.activate()
    prices.m.knots={2**j for j in range(7,17)}
    cases=[('42.83','44.5','.35','4.28',41,0,71,41),*prices.cases]
    for l,r,b,Z,h,i,cap,top,*_ in cases:
        b,Z=Q(b),Q(Z)
        m=prices.m
        gap=m.lower(Q(1,2)+m.scalar(2,cap)[0]-m.scalar(2,cap)[5]-prices.log(Z)-Q('.26157'))
        ratio=prices.switching_coefficients(h,i,cap,top)[0]
        row=[]
        for L in map(Q,(l,r)):
            legacy=prices.three_prime_integral(L,b,Z,gap)
            new=integral(L,b,Z,gap)
            difference=(new-B(m.lower(legacy)))*B(m.upper(ratio) if new.hi>B(m.lower(legacy)).lo else m.lower(ratio))
            row.append((round(float(new.hi),9),round(float(difference.hi),9)))
        print(l,r,row,flush=True)


if __name__=='__main__':
    run()
