"""Oriented Hermite cubics for the finite outer prime sum."""
from fractions import Fraction as Q
from importlib import import_module
from math import comb, factorial

outer = import_module('r006-outer-polynomial')
log,I,SCALE = outer.log,outer.I,outer.SCALE


def coefficients(nodes, derivative, upper):
    matrix, values = [], []
    for x,multiplicity in nodes:
        h = 2*log(1+x)/(2+x)
        first = (I(2/(1+x))-h)/(2+x)
        second = (I(-2/(1+x)**2)-2*first)/(2+x)
        matrix.append([x**j for j in range(4)])
        values.append(first if derivative else h)
        if multiplicity==2:
            matrix.append([0,1,2*x,3*x*x])
            values.append(second if derivative else first)
    for i in range(4):
        k=next(k for k in range(i,4) if matrix[k][i])
        matrix[k],matrix[i]=matrix[i],matrix[k]
        values[k],values[i]=values[i],values[k]
        inv=Q(1)/matrix[i][i]
        matrix[i]=[el*inv for el in matrix[i]]
        values[i]*=inv
        for k in range(4):
            if k==i:
                continue
            factor=matrix[k][i]
            matrix[k]=[el-factor*p for el,p in zip(matrix[k],matrix[i])]
            values[k]-=factor*values[i]
    denom=10**7
    return [Q(-(-x.hi*denom//SCALE) if upper else x.lo*denom//SCALE,denom)
            for x in values]


def polynomials():
    doubles = [(Q(1,10),2),(Q(4,7),2)]
    mixed = [(Q(0),1),(Q(1,3),2),(Q(2,3),1)]
    return (coefficients(doubles, False, True),
            coefficients(mixed, False, False),
            coefficients(mixed, True, True))


def exp_integral(lo,hi,degree=4):
    def tail(s):
        coeff=[Q((-1)**k*comb(degree,k),factorial(k)) for k in range(degree+1)]
        at_negative=sum(c*(-s)**k for k,c in enumerate(coeff))
        quotient=-sum(c*sum((-s)**j*factorial(k-1-j) for j in range(k))
                      for k,c in enumerate(coeff) if k)
        error=Q(1)/(s*at_negative**2)
        return outer.exp(-s)*(I(quotient/at_negative)+outer.Interval(0,I(error).hi))
    return tail(lo/2)-tail(hi/2)


def bound(L,beta,Z,cap):
    L,beta,Z=map(Q,(L,beta,Z))
    assert ((1-2*beta)*L-Z)/(beta*L)<=Q(2,3)
    args=[]
    for i,coeff in enumerate(polynomials()):
        coeff=[v/(beta*L)**(n+(i==2)) for n,v in enumerate(coeff)]
        args.append(outer.convolution(L,coeff))
    return outer.outer_from_polynomials(L,beta,Z,cap,*args,exp_integral)


if __name__ == '__main__':
    for coeff in polynomials():
        print(' '.join(str(10**7*v) for v in coeff))
    for L,beta,Z,cap in [('44.5','.35','4.45',83),('52','.35','4.45',83),
                         ('52','.35','5.19',179),('60','.35','5.19',179),
                         ('60','.3525','5.89',359),('68','.3525','5.89',359),
                         ('68','.3525','6.5',661),('73','.3525','6.5',661)]:
        print(L,Z,outer.as_text(bound(L,beta,Z,cap),True,10))
