"""Directed finite-label gain for the ordinary root and the window ending at t-3a."""
from fractions import Fraction as Q
from importlib import import_module

ordinary = import_module('r007-head-ordinary-main')
kernel = import_module('r008-kernel')
B, point = ordinary.B, ordinary.point
a = Q('.0925')


def continuous(t):
    # The differential form uses only F(s-1) and f(s) at the two endpoints.
    s = t/a
    cut = t-3*a
    root, start = kernel.root(a,t),kernel.upper_sieve(s-1)
    root,start = B(root.lo,root.hi),B(start.lo,start.hi)
    hroot = (start-root)/point(s)
    top = 2*ordinary.eg/3
    mass = point(a)*(top-start)
    first = point(a)*(point(cut)*top-point(a)*start
                      -point(a)*(point(s)*root-2*ordinary.eg*B(3).log()))
    assert mass.lo > 0 and first.lo > 0
    return hroot, mass*mass/first


def elementary_low(t, residual=False):
    u = (t-a)/a
    v = u-3
    w = v/(2+v)
    logv = point(1+v).log()
    upper_I = (point(v)-logv)/2
    result = 2*ordinary.eg*point(a/(t-3*a))*(B(1)/3-(1+upper_I)/point(u))
    if residual:
        lower_h = 2*ordinary.eg/point(u*u)*(1+point(w*w)-point(u/(2+v))*logv)
        result += lower_h*(point((t-3*a)/a).log()-1+point(a/(t-3*a)))
    return result


def gain(left, right, t, quarter=False, elementary=False, residual=False):
    assert 150 <= left <= right <= 250 and Q('.465') <= t <= Q('.483')
    hroot, low = (B(0),elementary_low(t,residual)) if elementary else continuous(t)
    start, end = point(a*left), point(a*right)
    z = start.exp()
    volume = B('.7397')
    T = B(5)/16*end/volume
    pos, neg = ordinary.base.positive_negative(start)
    discrepancy = pos+neg
    missing = 1/(point(a)*(z-1))
    if quarter:
        # T(left)>4 follows already at L=150 by the Mertens upper bound.
        coeff, error = B('.53'),B('1e-7')/16
    else:
        T = T*99/128
        coeff, error = B('.36'),B('.000014')
    # Right endpoint covers the increasing T in both the benefit and error.
    root = coeff*hroot/T-error*T*T
    root = B(max(0,root.lo),max(0,root.hi))
    upper_weight = point((t-3*a)/a).log()+discrepancy+1/(z-1)
    low = coeff/(2*T)*(low-(discrepancy+missing)*2*ordinary.eg/9)
    low -= error*T*T*upper_weight/2
    return root+low


def paper_gain(right,t,residual=False):
    """One formula for every real 155<=L<=right, using the same harmonic errors."""
    assert 155 <= right <= 250
    start = point(a*155)
    z = start.exp()
    pos,neg = ordinary.base.positive_negative(start)
    assert (pos+neg+1/(point(a)*(z-1))).hi < B('.00013').lo
    top = B(99)/128*B(5)/16*point(a*right)/B('.7397')
    integral = elementary_low(t,residual)
    return (B('.18')/top*(integral-B('.000052'))
            -B('.000007')*top*top*(point((t-3*a)/a).log()+B('.00013')))


if __name__ == '__main__':
    for t in map(Q,['.477','.481','.483']):
        print('t',t, 'h(root), integral lower',*(v.lo for v in continuous(t)))
        for left,right in [(155,160),(160,165),(165,175),(175,200),(200,220)]:
            print(left,right,paper_gain(right,t).lo,
                  paper_gain(right,t,True).lo,
                  *(gain(left,right,t,flag).lo for flag in (False,True)))

