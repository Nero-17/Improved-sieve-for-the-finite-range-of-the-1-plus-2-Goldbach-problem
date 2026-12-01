"""A single left-frozen two-box switching bound for log N >= 155."""
from fractions import Fraction as F
from importlib import import_module
from math import prod


short = import_module('r008-switch')
def B(value):
    interval = short.low.center.B
    if isinstance(value,F):
        return interval(value.numerator)/interval(value.denominator)
    return interval(value)


def euler_continuation(capacity, deducted):
    """Start from the exact prefix used at the left endpoint."""
    primes = short.mi.ps
    indices = [i for i in range(len(primes))
               if B(prod(primes[:i + 1])).log().hi <= capacity]
    used = len(indices)
    next_prime = primes[used]
    start = B(prod(primes[:used])).log()
    assert B(prod(primes[:used+1])).log().lo > capacity
    # If more wheel primes are deducted than the full prefix already contains,
    # start the continuation at the first genuinely unretained prime.
    if used < deducted:
        next_prime = primes[deducted]
        start = B(prod(primes[:deducted])).log()
    rate = 1 / ((next_prime-2)*B(next_prime).log())
    return next_prime, rate, (rate*B(max(0,(B(capacity)-start).hi))).exp()


def bounds(left=155, wheel=14, shift='-4', verbose=True):
    rho = F(19,80)
    a,b,eta = F(3,32),F(65,192),F(1,80)
    c = (1-a)/4
    s = F(shift)
    start = F(left)
    log_r = rho*start+s
    assert 3*(b-eta/start)>1 and s+F('2.4543')<0
    assert 2*rho<1 and rho<b-eta/start
    principal, d0 = short.shifted_two_main(left,left,str(float(rho)),shift)
    after, d1 = short.shifted_two_main(left,left+1,str(float(rho)),shift)
    assert after.hi < principal.lo and d1.lo > d0.hi
    low, high = short.costs(left,left,str(float(rho)),k=wheel,shift=shift)
    qn, nrate, nprice = euler_continuation(start,0)
    qr, rrate, rprice = euler_continuation(log_r,0)
    _, tail_rate, tail_price = euler_continuation(start,wheel)

    # Upper logarithmic growth rates of the two arithmetic counts and log(U/F).
    E = rho / (1+log_r)
    H = rho / (log_r+F('2.547'))
    arg = B(3*log_r/2-c*start)+B(105).log()/2-B('.8').log()
    U = B(3*rho/2-c)/arg
    assert E+H < rho and E < c-rho/2
    assert (B(3*H)+U).hi < 2*rho-(1-2*b)
    assert 3*H < 2*rho-(1-2*b)
    # Freeze the Fourier majorants themselves. Each of the endpoint-ratio
    # derivatives has numerator h*u-l*v for A=lL+u, B=hL+v.
    j=(1-a)/2
    for l,u,h,v in ((a,0,1-2*b,2*eta),(b,0,j,eta/2),(j,3*eta/2,1-a-b,2*eta)):
        assert h*u-l*v<=0 and h*(u-eta)-l*(v+eta)<=0
        assert l*start+u-eta>4

    prefix = B(105).log()+B(2*log_r)
    long_price = 2*B(rho)/prefix
    high_decay = B(F(1,2)-2*rho)-long_price-tail_rate-B(rho)*rrate/2
    # The short harmonic grows at most linearly and all three column prices
    # may include log(.8), with the constant log D/2 replaced below by zero.
    low_column = B(c+rho/2)/(B((c+rho/2)*start)+B('.8').log())
    low_decay = B(F(1,2)-c-rho/2)-nrate-1/B(start)-3*low_column
    assert high_decay.lo>0 and low_decay.lo>0
    def point(q):
        return B(str(q.numerator))/B(str(q.denominator))
    low0 = point(low)*nprice
    high0 = point(high)*tail_price*(rprice.log()/2).exp()
    if verbose:
        print('next Euler primes',qn,qr,'left premiums',nprice.hi,rprice.hi)
        print('decay',low_decay.lo,high_decay.lo,'principal,low,high,total',
              principal.hi,low0.hi,high0.hi,(principal+low0+high0).hi)
    return principal,low0,high0,low_decay,high_decay


if __name__=='__main__':
    bounds()
