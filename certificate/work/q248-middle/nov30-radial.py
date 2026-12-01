"""Three fixed knots for the radial principal integral of Q248, R015.

Run beside the extracted R015 proof tree or in its work/q248-middle folder.
Python standard library only. No rectangular mesh in log(q) or v.
"""
from bisect import bisect_right
from decimal import getcontext
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb, factorial, isqrt
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
source = here.parent / "unified-chen-20261127"
if not source.is_dir():
    source = here / "work/unified-chen-20261127"
sys.path.insert(0, str(source))
B = import_module("r005-center-ramp-check").Bound
getcontext().prec = 72
c, b = Q(31, 96), Q(65, 192)
w = 1 - 2*c
D = 8/w**4 - 8/w**2 + 1
loss = 1/D**2
relative = (1-loss)**-2 - 1


def I(x):
    x = Q(x)
    return B(x.numerator)/x.denominator


def shift(p, offset, slope=1):
    """Coefficients of p(offset + slope*x) in ascending powers."""
    return [sum(p[j]*comb(j,i)*offset**(j-i) for j in range(i,len(p)))*slope**i
            for i in range(len(p))]


def mul(p, q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


@cache
def kernel():
    t4 = shift([1,0,-8,0,8], -1/w, 2/w)
    square = mul(t4, t4)
    assert square[0] == D**2
    # Dividing (1-T4^2/D^2) by x*(1-D^-2) yields a majorant.
    reciprocal = [-v/(D**2-1) for v in square[1:]]
    pieces = {}
    for a, i in ((c,1),(b,-1)):
        for h, j in ((c,1),(b,-1)):
            co = pieces.setdefault(a+h, [Q(0)]*18)
            for m, pm in enumerate(shift(reciprocal,a),1):
                for n, pn in enumerate(shift(reciprocal,h),1):
                    degree = m+n+1
                    co[degree] += (Q(3,2)*i*j*pm*pn/(b-c)**2
                                   *factorial(m)*factorial(n)/factorial(degree))
    return pieces


@cache
def radial_primitive(r, knot):
    """After integrating v, return P(log q) + sum d_k*q^k at this knot."""
    cap = (1-knot)*r
    p = [v/r**j for j,v in enumerate(kernel()[knot])]
    weights = (1,-1-1/r,1/(2*r),1/(6*r),1/(12*r),1/(4*r))
    polynomial = [Q(0)]*len(p)
    exponentials = []
    for k, weight in enumerate(weights,2):
        # k*H + H' = P. Its causal integral is H(y)-H(0)*exp(-k*y).
        h = [Q(0)]*(len(p)+1)
        for j in reversed(range(len(p))):
            h[j] = (p[j]-(j+1)*h[j+1])/k
            polynomial[j] += weight*h[j]
        exponentials.append(I(-weight*h[0])*I(-k*cap).exp())
    return shift(polynomial,cap,-1),exponentials


def combined(r, knots):
    pieces = [radial_primitive(r,t) for t in knots]
    return ([sum(v) for v in zip(*(p for p,d in pieces))],
            [sum(v,B(0)) for v in zip(*(d for p,d in pieces))])


def powers(x, n):
    result = [B(1)]
    for _ in range(n):
        result.append(result[-1]*x)
    return result


@cache
def prime_moments():
    cap = 20000
    mask = bytearray([1])*(cap+1)
    mask[:2] = bytes(2)
    for p in range(2,isqrt(cap)+1):
        if mask[p]:
            mask[p*p::p] = bytes((cap-p*p)//p+1)
    primes, moments = [], []
    m = [B(0)]*18
    sums = [0]*6
    for p in range(2,cap+1):
        if mask[p]:
            primes.append(p)
            m = [a+v/p for a,v in zip(m,powers(B(p).log(),17))]
            sums = [a+p**(k-1) for k,a in enumerate(sums,2)]
            moments.append((m,sums))
    return primes,moments


@cache
def ep_integral(lo,hi):
    """Integral of exp(k*u)/u, k=2,...,7, on positive [lo,hi].

    Ei(w) up to an additive constant is log(w) + sum w^j/(j*j!).
    We evaluate each endpoint with a geometric enclosure of the positive tail.
    """
    def e_series(x):
        value,term = x.log(),B(1)
        for j in range(1,1800):
            term = term*x/j
            value += term/j
            if j+1>2*x.hi and term.hi < B("1e-58").lo:
                # The next unscaled term and all successors sum to at most term.
                return value+B(0,term.hi)
        raise ArithmeticError("positive exponential-integral tail exceeded cap")
    return tuple(e_series(hi*k)-e_series(lo*k) for k in range(2,8))


def integrate_piece(r, lo, hi, knots, short_mark):
    # short_mark = m0+m1*u, with u=log(q).
    p,ex = combined(r,knots)
    p = mul(p,short_mark)
    lo_p,hi_p = powers(lo,len(p)-1),powers(hi,len(p)-1)
    value = I(p[0])*(hi/lo).log()
    for j in range(1,len(p)):
        value += I(p[j]/j)*(hi_p[j]-lo_p[j])
    m0,m1 = map(I,short_mark)
    for k,(d,J) in enumerate(zip(ex,ep_integral(lo,hi)),2):
        value += d*(m0*J+m1*((hi*k).exp()-(lo*k).exp())/k)
    return value


def value(r, x, knots):
    p,ex = combined(r,knots)
    result = B(0)
    for coeff in reversed(p):
        result = result*x+I(coeff)
    return result+sum((d*(x*k).exp() for k,d in enumerate(ex,2)),B(0))


def principal(l, r):
    l,r = Q(l),Q(r)
    assert Q("42.83")<=l<=r<=90
    cutoff = I(3*l/32).exp()
    assert int(cutoff.lo)==int(cutoff.hi)
    primes,moments = prime_moments()
    m0,v0 = moments[bisect_right(primes,int(cutoff.lo))-1]
    m1,v1 = moments[-1]
    knots = tuple(sorted(kernel()))
    p,ex = combined(r,knots)
    finite = sum((I(t)*(y-x) for t,x,y in zip(p,m0,m1)),B(0))
    finite += sum((d*(y-x) for d,x,y in zip(ex,v0,v1)),B(0))
    prefix = B(20000).log()
    assert cutoff.hi<20000 and prefix.hi<I(c*r).lo
    error = max((2*(-prefix/2).exp()/prefix).hi,B(".000222").hi)
    raw_jump = prefix.log()+B(".26157")+B(error)-m1[0]
    jump = B(max(0,raw_jump.lo),max(0,raw_jump.hi))
    finite += jump*value(r,prefix,knots)
    # 1-2b=c and 1-b-c=b, so the mark has exactly the same seams.
    assert 1-2*b==c and 1-b-c==b
    mark = (1+c/(3*(b-c)), -1/(3*r*(b-c)))
    return (finite+integrate_piece(r,prefix,I(c*r),knots,(1,0))
            +integrate_piece(r,I(c*r),I(b*r),knots[:2],mark)
            +integrate_piece(r,I(b*r),I(w*r),knots[:1],(Q(2,3),0)))


@cache
def harmonic_envelope():
    """Suffix maximum of sum(1/p)-log log p; analytic tail starts at 20000."""
    ps, ms = prime_moments()
    end = B(20000).log()
    upper = B(".26157")+B(max((2*(-end/2).exp()/end).hi, B(".000222").hi))
    maxima = [upper]*len(ps)
    for j in reversed(range(len(ps))):
        maxima[j] = upper
        after_jump = ms[j][0][0]-B(ps[j]).log().log()
        upper = B(max(upper.hi, after_jump.hi))
    return ps, ms, maxima


def principal_one_atom(l,r):
    """One positive atom at the lower cutoff, no short-prime moment sum."""
    l,r = Q(l),Q(r)
    assert Q("42.83")<=l<=r<=90
    start = I(3*l/32)
    cut = start.exp()
    assert int(cut.lo)==int(cut.hi)
    ps, moments, maxima = harmonic_envelope()
    i = bisect_right(ps,int(cut.lo))-1
    correction = maxima[i]-moments[i][0][0]+start.log()
    correction = B(max(0,correction.lo),max(0,correction.hi))
    knots = tuple(sorted(kernel()))
    mark = (1+c/(3*(b-c)), -1/(3*r*(b-c)))
    return (correction*value(r,start,knots)
            +integrate_piece(r,start,I(c*r),knots,(1,0))
            +integrate_piece(r,I(c*r),I(b*r),knots[:2],mark)
            +integrate_piece(r,I(b*r),I(w*r),knots[:1],(Q(2,3),0)))


if __name__=="__main__":
    print("Relative excess <", I(relative).hi,flush=True)
    for pair in sys.argv[1:]:
        l,r=map(Q,pair.split(","))
        answer=principal(l,r)
        print(l,r,answer.lo,answer.hi,flush=True)
