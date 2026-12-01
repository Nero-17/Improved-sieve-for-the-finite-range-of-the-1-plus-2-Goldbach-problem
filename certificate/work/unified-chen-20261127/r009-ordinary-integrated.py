"""Common ordinary square cost and elementary low-prime main term for log N >= 108."""
from fractions import Fraction as Q
from importlib import import_module

sq = import_module('r009-square-one-chord')
band = import_module('r009-middle-majorant')
B, point = sq.B, sq.point
a, cut, c, b = sq.a, sq.start, sq.c, sq.b
tau = Q('.4838')


def low_principal(theta):
    # Positive integral bound from R008, with its level left as an argument.
    s = point(theta/a)
    w = (s-4)/(s-2)
    ratio = (s-1)/(s-3)
    integral = -(ratio+1)*w/(3*ratio)
    integral -= (3*ratio-1)*(1-ratio*w).log()/(3*ratio*ratio*(ratio-1))
    integral -= (5*ratio-7)*(1-w).log()/(3*(ratio-1))
    integral -= 4*w/(3*(1-w))
    log_price = point(cut*(theta-a)/(a*(theta-cut))).log()
    return B('3.562144835')/s*((s-1).log()-log_price/2-integral/2)


def common_base(left, theta):
    low, high = point(a*left), point(cut*left)
    recip = lambda u: 1/(u.exp()-1)
    # Increasing superlevel sets end at cut; below 1e8 the harmonic remainder is positive.
    err_low = B('1.78108')*point(a/(theta-cut))*(B('.000222')+
              B('.12')*high*(-high/2).exp()+recip(low))
    err_high = B('1.78108')*point(a/(tau-b))*(B('.24')*high*(-high/2).exp()+recip(high))
    charge = sq.charge(cut,c,tau,tau)+sq.charge(c,b,tau,tau,True)
    endpoints = B('1.5')/B('.70')*recip(low)+B('2.25')*low/(B('.70')*B('.2'))*(-B(left)/5).exp()
    endpoints += 6*low*(left+1)/B('.70')*(-B(3)*left/10).exp()+B('1e-8')
    # Additional squares from the linear taper, not included in the hard-cut endpoints.
    endpoints += 3*point(a)*left*left/(2*B('.70'))*(recip(point(c*left))+(-B(left)/2).exp())
    principal = low_principal(theta)
    print('base',left,'principal',principal.lo,'high cost',charge.hi,
          'errors',(err_low+err_high+endpoints).hi,flush=True)
    return principal-charge-err_low-err_high-endpoints-B('1e-17')


def check():
    switched = ((B('.200909809'),B('.199733044')),
                (B('.199733044'),B('.198652111')),
                (B('.198652111'),B('.198111096')))
    levels = ((108,120,'.475','.01397987916605','.01250427047666'),
              (120,140,'.477','.01213887976','.01026061190'),
              (140,155,'.477','.01031675127','.00919291726'))
    for (left,right,theta,wall0,wall1),sw in zip(levels,switched):
        base = common_base(left,Q(theta))
        _,fee,decay = band.estimate(left,right,theta)
        for at,wall,switch in zip((left,right),(wall0,wall1),sw):
            ordinary = base+B(wall)-fee*(-decay*(at-left)).exp()
            print('ordinary, net', at, ordinary.lo,(ordinary-switch).lo,flush=True)
            assert (ordinary-switch).lo>B('.0001').hi
    # Last section of the positive generating-function proof bounds the residual
    # ordinary spectral charge after the physical low-prime gain.
    base = common_base(155,Q('.477'))
    o = base-B('.0026231')
    print('155..4600 ordinary, net', o.lo,(o-B('.198111096')).lo,flush=True)
    assert (o-B('.198111096')).lo>B('.001').hi


if __name__=='__main__':
    check()
