"""Directed short-prime and continuous radial sum for the physical long ramp.

This entry point prices the principal integral after replacing the two
long prime sums by integrals. Add the two long-column errors, Selberg
factor, short-prime collision and nonprincipal terms separately.
"""
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction
from functools import cache
from importlib import import_module
from math import isqrt

ar = import_module("r005-center-ramp-check")
B = ar.Bound
scale = 10**14


def number(x):
    f = Fraction(x)
    return B(f.numerator) / f.denominator


def upper_integer(x):
    return max(0, int((x * scale).hi.to_integral_value(rounding=ROUND_CEILING)))


@cache
def prime_prefix(limit):
    mask = bytearray([1]) * (limit + 1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if mask[p]:
            mask[p*p::p] = bytes((limit-p*p)//p + 1)
    cumulative = [B(0)]
    for n in range(1, limit + 1):
        cumulative.append(cumulative[-1] + B(1)/n if mask[n] else cumulative[-1])
    return cumulative


def convolution(a, b):
    # Pack exact integral coefficients into disjoint base-2^k digits.
    limit = min(sum(a)*max(b), sum(b)*max(a))
    width = max(1, (limit.bit_length() + 7) // 8)
    def packed(values):
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in values), "little")
    count = len(a) + len(b) - 1
    product = (packed(a)*packed(b)).to_bytes(count*width, "little")
    return [int.from_bytes(product[i:i+width], "little") for i in range(0, len(product), width)]


def ramp(s, c, b):
    if s.hi <= (2*c).lo:
        return B(0)
    # Use the upper value of s.  Each sharp kernel is increasing throughout
    # this domain because log((s-c)/c)<1, including its zero extension.
    s = B(max(s.hi, (2*c).hi))
    assert ((s-c)/c).log().hi < 1
    t = ar.smaller(b, s/2)
    area = (s-c)*(s-c).log() + c*c.log() - (s-t)*(s-t).log() - t*t.log()
    return ar.larger(B(0), 3*area/((b-c)*s))


def principal(left, right, step=Fraction(1,40), prefix=20000,
              c=Fraction(31,96), b=Fraction(65,192), kernel=None, short_mark=True):
    left, right, step, c, b = map(Fraction, (left, right, step, c, b))
    base = 3*left/32
    width = (1-2*c)*right - base
    bins = -(-width//step)
    first, low, high = map(number, (base, c, b))
    assert 0 < first.hi < B(prefix).log().lo < (first+number(width)).lo
    sums = prime_prefix(prefix)
    log_prefix = B(prefix).log()
    # The signed Rosser--Schoenfeld discrepancy above the prefix has an
    # upper envelope until 10^8. R009 gives the bound .000222 thereafter.
    error = ar.larger(2*(-log_prefix/2).exp()/log_prefix, B(".000222"))
    jump = ar.larger(B(0), log_prefix.log()+B(".26157")+error-sums[-1])
    q_mass = []
    v_mass = []
    coefficients = [B(1), -B(1)-1/number(right), 1/number(2*right),
                    1/number(6*right), 1/number(12*right), 1/number(4*right)]
    exponential = [B(1)]*6
    ratios = [(-number(k*step)).exp() for k in range(2,8)]
    for i in range(bins):
        lo, hi = number(base+i*step), number(base+(i+1)*step)
        p_lo = min(prefix, int(lo.exp().lo))
        p_hi = min(prefix, int(hi.exp().hi))
        weight = sums[p_hi] - sums[p_lo]
        if hi.hi >= log_prefix.lo:
            weight += ar.larger(B(0), (hi/ar.larger(lo,log_prefix)).log())
            if lo.lo <= log_prefix.hi:
                weight += jump
        mark = (ar.smaller(B(1), ar.larger(B(0), (lo/number(right)-low)/(high-low)))
                if short_mark else B(0))
        q_mass.append(upper_integer(weight*(1-mark/3)))
        moment = sum((v*x*(1-r)/k for k,(v,x,r) in
                      enumerate(zip(coefficients,exponential,ratios), start=2)), B(0))
        v_mass.append(upper_integer(moment))
        exponential = [x*r for x,r in zip(exponential,ratios)]
    diagonal = convolution(q_mass, v_mass)
    result = B(0)
    for i in range(bins):
        s = number(1-(base+i*step)/right)
        result += B(diagonal[i]) * (kernel or ramp)(s, low, high)
    return result / scale**2


if __name__ == "__main__":
    import sys
    for pair in sys.argv[1:]:
        values = pair.split(",")
        answer = principal(*values)
        print(pair, answer.hi, flush=True)
