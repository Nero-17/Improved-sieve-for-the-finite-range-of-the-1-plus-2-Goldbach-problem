"""Closed upper bound for the low-range Abel sum, with no quadrature grid."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import sys

folder = Path(__file__).resolve().parent
sys.path.insert(0, str(folder.parent/'our-proof-chen-source'/'certificate'))
from bounds import I, Interval, SCALE, as_text, exp, log


def poly_moments(L,Y,degree,derivative=False):
    # A polynomial in d=T-u and six coefficients of exp(-kd), k=2,...,7.
    coeff = [Q(0)]
    for n in range(1,degree+1):
        coeff.append(coeff[-1]/2+Q(1,n))
    coeff = [((-1)**(n+1))*c/Y**n for n,c in enumerate(coeff)]
    if derivative:
        coeff = [n*coeff[n] for n in range(1,degree+1)]
    return convolution(L,coeff)


def convolution(L,coeff):
    result = [Q(0)]*len(coeff)
    decays = {}
    for k,fk in [(2,Q(1)), (3,-1-1/L), (4,1/(2*L)), (5,1/(6*L)),
                 (6,1/(12*L)), (7,1/(4*L))]:
        polynomial, tail = [Q(1,k)],Q(-1,k)
        decays[k] = Q(0)
        for n,cn in enumerate(coeff):
            if n:
                polynomial = [-Q(n,k)*c for c in polynomial]+[Q(1,k)]
                tail *= -Q(n,k)
            for j,c in enumerate(polynomial):
                result[j] += fk*cn*c
            decays[k] += fk*cn*tail
    return result,decays


def point(expression,d):
    polynomial,decays = expression
    return I(sum(c*d**j for j,c in enumerate(polynomial)))+sum(
        c*exp(-k*d) for k,c in decays.items())


def exp_log_integral(lo,hi):
    # Integrate exp(-u/2)/u. Taylor's alternating remainder is uniform after term 64.
    power_sum = Q(0)
    for j in range(1,65):
        power_sum += (-1)**j*(hi**j-lo**j)/(2**j*factorial(j)*j)
    error = (hi/2)**65/(65*factorial(65))
    assert hi<=32
    return log(hi/lo)+power_sum+Interval(I(-error).lo,I(error).hi)


def exponential_tail(k,w,T,lo,hi):
    # Integrate exp(-wu-k(T-u))/u. Sum a geometric series in (T-u)/T.
    lam = k-w
    l,h = T-hi,T-lo
    el,eh = exp(-lam*l),exp(-lam*h)
    moment = (el-eh)/lam
    ans = moment/T
    for j in range(1,8):
        moment = (j*moment+l**j*el-h**j*eh)/lam
        ans += moment/T**(j+1)
    remainder = Q(factorial(8),1)/(lo*lam**9*T**8)
    return exp(-w*T)*(ans+Interval(0,I(remainder).hi))


def integrate(expression,T,lo,hi,w,initial_exp_integral=exp_log_integral):
    if lo==hi:
        return I(0)
    polynomial,decays = expression
    term = log(hi/lo) if w==0 else initial_exp_integral(lo,hi)
    ans = polynomial[0]*term
    for n,c in enumerate(polynomial[1:],1):
        if w==0:
            ordinary = ((T-lo)**n-(T-hi)**n)/n
        elif n==1:
            ordinary = (exp(-w*lo)-exp(-w*hi))/w
        else:
            j=n-1
            ordinary = (exp(-w*lo)*(T-lo)**j-exp(-w*hi)*(T-hi)**j-j*ordinary)/w
        term = T*term-ordinary
        ans += c*term
    return ans+sum(c*exponential_tail(k,w,T,lo,hi) for k,c in decays.items())


def outer(L,beta,Z,cap,degree):
    L,beta,Z = Q(L),Q(beta),Q(Z)
    Y,T = beta*L,(1-2*beta)*L
    assert degree>=5 and degree%2==1 and (T-Z)/Y*(degree+1)/degree<1
    up = poly_moments(L,Y,degree)
    low = poly_moments(L,Y,degree-1)
    derivative = poly_moments(L,Y,degree,True)
    return outer_from_polynomials(L,beta,Z,cap,up,low,derivative)


def outer_from_polynomials(L,beta,Z,cap,up,low,derivative,initial_exp_integral=exp_log_integral):
    T = (1-2*beta)*L
    primes = [p for p in range(2,cap+1) if all(p%k for k in range(2,isqrt(p)+1))]
    D = Q((sum(Q(1,p) for p in primes)-log(Z)-Q('.26157')).lo,SCALE)
    total = integrate(up,T,Z,T,0) - D*point(low if D>=0 else up,T-Z)
    # Rosser--Schoenfeld 20 up to exp(18), then use the decreasing GRH bound.
    R = min(Q(18),T)
    total += 2*integrate(derivative,T,Z,R,Q(1,2),initial_exp_integral)
    if R<T:
        total += Q('.12')*R*exp(-R/2)*point(up,T-R)
    return 3*total/(2*beta)


if __name__ == '__main__':
    for L,Z,cap in [('42.83','4.28',71),('44.5','4.45',83),('52','4.45',83),
                    ('52','5.19',179),('60','5.19',179)]:
        print(L,Z,[as_text(outer(L,'.35',Z,cap,n),True,10) for n in (5,7,9,11)])
