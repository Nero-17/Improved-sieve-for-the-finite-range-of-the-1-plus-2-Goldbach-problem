"""Directed upper bounds for the R005 positive smooth-count recurrence."""

from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "our-proof-chen-source" / "certificate"))
from bounds import I, SCALE, Interval, as_text, ceil_div, exp, log


mesh = 48
precision = 10**16
left = Q(sys.argv[1]) if len(sys.argv)>1 else Q(200)
right = Q(sys.argv[2]) if len(sys.argv)>2 else left + Q(1, 10**12)
assert Q(200)<=left<=right
primes = [p for p in range(2, 5004) if all(p % d for d in range(2, isqrt(p)+1))]
small = [p for p in primes if p <= 107]
groups = [(11,11), (13,13), (17,17), (19,31), (37,71), (73,127),
          (131,251), (257,997), (1009,5003)]


def scaled_hi(x):
    return ceil_div(I(x).hi * precision, SCALE)


def low(x):
    return Q(I(x).lo, SCALE)


def high(x):
    return Q(I(x).hi, SCALE)


def min_upper(xs):
    return min(high(x) for x in xs)


def exponential(x):
    return Interval(exp(low(x)).lo, exp(high(x)).hi)


def prime_log_error(s):
    return I(".12") * s*s * exp(-s/2)


@cache
def smooth(r, zlo, zhi, max_index):
    wheel = [p for p in primes if p <= min(r,19)]
    delta = prod(Q(p-1,p) for p in wheel)
    discrepancy = 2**(len(wheel)-2)
    mobius_error = prod((I(1) / (1 - exp_half_inverse(p)) for p in wheel), start=I(1))
    F = []
    for j in range(mesh+1):
        s = Q(j, mesh)*zlo
        rough = [prod(Q(p-1,p) for p in wheel[:k]) + Q(2)**(k-2)*exp(-s)
                 for k in range(1,len(wheel)+1)]
        parity = ((1 + discrepancy*exp(-s)/delta + Q(1,4345)/delta**2
                   + mobius_error*exp(-s/2)/delta)/2)
        value = scaled_hi(min(min_upper(rough)/delta, high(parity)))
        F.append(min(F[-1], value) if F else value)

    low_prime_sum = sum((log(p) / p for p in small if p>2), I(0))
    upper_error = high(prime_log_error(zlo))
    total = 1 - (I("1.57") + low_prime_sum - upper_error)/zhi
    last = low(log(max(107,r))/zhi)
    tails = []
    for i in range(mesh):
        edge = max(Q(i, mesh), last)
        s = max(edge*zlo, Q(4))
        error = min(Q(".261"),high(prime_log_error(s)))
        upper = max(Q(0),min_upper([total, 1-edge+(error+upper_error)/zlo]))
        rounded = scaled_hi(upper)
        tails.append(min(tails[-1], rounded) if tails else rounded)
    tails.append(0)
    coefficients = [tails[i] - tails[i+1] for i in range(mesh)]
    increments = [(ceil_div((mesh*log(p)/zlo).hi,SCALE),scaled_hi(log(p)/(p*zlo)))
                  for p in small if p>r]
    # The coefficients F[j-k-1] increase with k, so stochastic ordering
    # permits using the slower exponential law at zlo throughout.
    kernel = [scaled_hi((exp(-Q(k,mesh)*zlo)-exp(-Q(k+1,mesh)*zlo))/zlo)
              for k in range(max_index)]
    last_mass = [scaled_hi(exp(-Q(j,mesh)*zlo)/zlo) for j in range(max_index+1)]
    for j in range(mesh+1,max_index+1):
        value = sum(b*F[j-i-1] for i,b in enumerate(coefficients))
        value += sum(weight*F[j-offset] for offset,weight in increments)
        value += sum(kernel[k]*F[j-k-1] for k in range(j)) + last_mass[j]*F[0]
        F.append(min(F[-1],ceil_div(mesh*value,j*precision)))
    return tuple(F)


@cache
def exp_half_inverse(p):
    return exponential(-log(p)/2)


@cache
def q_cost(F, j, zlo, ratio):
    value = I(Q(F[j],precision))
    edge = mesh*ratio
    for i in range(mesh,ceil_div(edge.numerator,edge.denominator)):
        endpoint = min(Q(i+1),edge)
        value += log(endpoint/i) * Q(F[max(0,j-i-1)], 2*precision)
    last = max(0,j-ceil_div(edge.numerator,edge.denominator))
    return value + I(".12")*zlo*exp(-zlo/2)*Q(F[last],precision)


@cache
def first_prime_cost(r, j, zlo, zhi, a, b, level, j0, max_index):
    F = smooth(r,zlo,zhi,max_index)
    value = I(Q(F[j],precision))
    cuts = [Q(1)] + [Q(k,5) for k in range(10,18) if k*a<5*b] + [b/a]
    for t0,t1 in zip(cuts,cuts[1:]):
        exact_cap = (level/a-t0)/(3*j0)
        cap = min(Q(1),Q(ceil_div(exact_cap.numerator*10000,exact_cap.denominator),10000))
        other = smooth(r,cap*zlo,cap*zhi,max_index)
        for k in range(12):
            s = t0+(t1-t0)*k/12
            t = t0+(t1-t0)*(k+1)/12
            exponent = (j-mesh*t)/cap
            index = max(0,exponent.numerator//exponent.denominator)
            value += log(t/s)*Q(other[index],2*precision)
        value += I(".12")*(t0*zlo)*exp(-t0*zlo/2)*Q(other[index],precision)
    return value


def evaluate(a, b, level, first=False, label_mean=False, coupled=False):
    zlo,zhi = a*left,a*right
    rho = I(".12")*zlo*exp(-zlo/2)
    j0 = low(1-rho-I("1.531")/(251*log(251)))
    minimum_label = low(I(".74")*(1-rho))
    h = level*right/j0
    h_normal = level*left/j0 if coupled else h
    joint = coupled=="full"
    endpoint = left if joint else right
    normal = 6*a*endpoint/minimum_label*Q(5,2)*exp(h_normal-left/2)
    slope = Q(50,193)
    common = I(".6")+slope*(level*endpoint/j0+log(105)/2)
    if joint:
        t = level/j0
        assert 1/left + 1/(left-26/t) < Q(1,2)-t
    tail = I(".171025")*Q("1.875")/(5003*log(5003)*log(5003))
    max_index = ceil_div((mesh*h/zlo).numerator,(mesh*h/zlo).denominator)
    lower_bound = {}
    for l,u in groups:
        for p in primes:
            if l<=p<=u:
                lower_bound[p]=l
    density = I(0)
    harmonic = I(0)
    moment = I(0)
    V = Q(1)
    for index,r in enumerate(primes,1):
        if r>=11:
            l = lower_bound[r]
            F = smooth(l,zlo,zhi,max_index)
            delta = prod(Q(p-1,p) for p in small if p<=min(l,19))
            log_k = I(-3*minimum_label/(j0*V)) if r<=251 else -3*log(r)
            M = (index-4)-2*min(Q(1),low(harmonic))
            slices = 8 if label_mean and r<=251 else 1
            for k in range(slices):
                scale = 1-Q(k,slices*(r-1))
                log_T = h+log_k/scale
                if joint:
                    assert low(log_k/scale)>-26
                j = ((mesh*(level*left/j0+log_k/scale)/zlo).lo//SCALE if coupled
                     else (mesh*log_T/zhi).lo//SCALE)
                admissible = (first_prime_cost(l,j,zlo,zhi,a,b,level,j0,max_index)
                              if first else q_cost(F,j,zlo,b/a))
                fee = M*(I(".6")+slope*(level*endpoint/j0+log_k/scale+log(r)+log(105)/2))+slope*moment
                density += delta*exponential(log_k/scale)*admissible*fee/slices
            harmonic += Q(1,r-1)
            moment += Q(r-2,r-1)*log(r)
        if 3<=r<=251:
            V *= Q(r-2,r-1)
    answer = normal*(density + (tail+Q(1,10**12))*common) + Q(1,10**13)
    print(a,b,level,first,label_mean,coupled,as_text(answer,upper=True,places=10),flush=True)
    return answer


if __name__ == "__main__":
    if len(sys.argv)>3:
        mode = sys.argv[4] if len(sys.argv)>4 else "full"
        modes = {"basic":(False,False,False), "split":(True,True,False),
                 "coupled":(True,True,True), "full":(True,True,"full")}
        evaluate(Q(sys.argv[3]),Q(".305"),Q(".481"),*modes[mode])
    else:
        for aa in (Q(".0925"), Q(".09")):
            evaluate(aa,Q(".305"),Q(".481"))
        for aa in (Q(".0925"), Q(".09")):
            evaluate(aa,Q(".305"),Q(".481"),first=True,label_mean=True)
