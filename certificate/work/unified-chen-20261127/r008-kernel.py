"""Nine rational coefficients for all ordinary Chen f and F integrals in R007/R008."""
from fractions import Fraction as Q
from importlib import import_module
from math import comb

B = import_module('r005-center-ramp-check').Bound
K = B('3.562144835', '3.562144837')
LOG_CENTER = 2*sum(Q(1, (2*j+1)*5**(2*j+1)) for j in range(6))
LEFT = Q(-1,4)


def point(q):
    return B(q.numerator)/q.denominator if isinstance(q,Q) else B(q)


def coordinate(v):
    return (5*v/(2+v)-1)/4


def coefficients():
    # Coefficient of y**(n+1) after integrating from y=-1/4.
    current = LOG_CENTER
    result = [Q(0)]
    for n in range(9):
        if n:
            current += (1-(-Q(2,3))**n)/n
        result.append(current/(n+1))
    result[0] = -sum(result[n]*LEFT**n for n in range(1,len(result)))
    return result


POLY = coefficients()
COMPACT = [Q(n,10**5) for n in [5419,11873,7744,1600,385,100,25]]


def compact_certificate():
    # Expand P((1+15*x)/56) minus the printed sextic, then use the Chebyshev basis.
    powers = [-c for c in COMPACT]+[Q(0)]*3
    for n,c in enumerate(POLY):
        for j in range(n+1):
            powers[j] += c*comb(n,j)*15**j/56**n
    chebyshev = [Q(0)]*10
    for j,c in enumerate(powers):
        for i in range(j+1):
            chebyshev[abs(j-2*i)] += c*comb(j,i)/2**j
    return sum(map(abs,chebyshev))


def global_error(s,compact=False):
    r = max(-LEFT, abs(coordinate(s-4)))
    error = Q(2,5)*(r**10/(1-r)+(-LEFT)**10/(1+LEFT))+Q('1.1e-10')
    assert error < Q('.00000255')
    return point(error+(Q('.00000676') if compact else 0))


def upper_sieve(s,compact=False):
    assert 1 <= s <= Q(9,2)
    if s <= 3:
        return K/point(s)
    v = s-3
    y = point((56*coordinate(v)-1)/15 if compact else coordinate(v))
    integral = B(0)
    for coefficient in reversed(COMPACT if compact else POLY):
        integral = point(coefficient)+y*integral
    radius = global_error(4+v,compact)
    return K/point(s)*(1+integral+B(-radius.hi,radius.hi))


def pole_integrals(left,right,pole,compact=False):
    assert left <= right < pole
    polynomial = COMPACT if compact else POLY
    if compact:
        left,right,pole = ((56*y-1)/15 for y in [left,right,pole])
    moment = point((pole-left)/(pole-right)).log()
    mass = moment
    total = point(polynomial[0])*moment
    for n in range(1,len(polynomial)):
        moment = point(pole)*moment-point((right**n-left**n)/n)
        total += point(polynomial[n])*moment
    return total,mass


def polynomial_kernel(s,vlow,vhigh,root,compact=False):
    assert 4 <= s <= Q(11,2) and 0 <= vlow <= vhigh <= s-4
    if vlow == vhigh:
        return B(0)
    left,right = coordinate(vlow),coordinate(vhigh)
    pole = Q(1) if root else (2*s-7)/(2*(s-1))
    value,mass = pole_integrals(left,right,pole,compact)
    other,othermass = pole_integrals(left,right,Q(7,2),compact)
    radius = global_error(s,compact)*(mass-othermass)
    return value-other+B(-radius.hi,radius.hi)


def root(a,theta,compact=False):
    s=theta/a
    return K/point(s)*(point(s-1).log()+polynomial_kernel(s,Q(0),s-4,True,compact))


def half_price(a,theta,left,right,compact=False):
    assert a <= left <= right <= theta-a
    s = theta/a
    vlow,vhigh = (max(Q(0),(theta-x)/a-3) for x in [right,left])
    leading = point(right*(theta-left)/(left*(theta-right))).log()
    return K/point(2*s)*(leading+polynomial_kernel(s,vlow,vhigh,False,compact))


def ordinary(a,b,theta,compact=False):
    # Same-level root with the entire half-weight; the signed correction kernel is positive.
    s,c = theta/a,b/a
    assert 4 <= s <= Q(11,2) and s-3 <= c <= s-1
    left,right = LEFT,coordinate(s-4)
    price,mp = pole_integrals(left,right,(2*s-7)/(2*(s-1)),compact)
    tail,mt = pole_integrals(left,right,Q(7,2),compact)
    root_term,mr = pole_integrals(left,right,Q(1),compact)
    correction = price+tail-2*root_term
    mass = mp+mt-2*mr
    radius = global_error(s,compact)*mass
    leading = point((s-1)*(s-c)/c).log()
    return K/point(2*s)*(leading-correction+B(-radius.hi,radius.hi))


if __name__ == '__main__':
    assert compact_certificate() < Q('.00000676')
    for a,b,t in [('3/32','65/192','.481'),
                  ('.0925','.305','.477'),('.0925','.305','.481'),('.0925','.305','.483')]:
        a,b,t=map(Q,[a,b,t])
        complete = ordinary(a,b,t)
        compact = ordinary(a,b,t,True)
        separate = root(a,t)-half_price(a,t,a,b)
        assert complete.lo <= separate.hi and separate.lo <= complete.hi
        assert complete.hi-complete.lo < B('1e-6').lo
        assert compact.lo <= complete.hi and complete.lo <= compact.hi
        print('a,b,theta',a,b,t,'ordinary',complete.lo,complete.hi,'sextic',compact.lo,compact.hi,
              'separate width',separate.hi-separate.lo)

