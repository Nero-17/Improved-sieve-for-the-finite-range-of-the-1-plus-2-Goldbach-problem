"""Two radius endpoints, using exact rationals and dyadic log series."""
from fractions import Fraction as F
from functools import cache
from math import gcd


def log_reduced(x):
    # 1 <= x <= 2.
    v = (x - 1) / (x + 1)
    n = 20
    base = 2 * sum(v**(2*i+1)/(2*i+1) for i in range(n))
    return base, base + 2*v**(2*n+1)/((2*n+1)*(1-v*v))


@cache
def logarithm(x):
    x = F(x)
    e = x.numerator.bit_length()-x.denominator.bit_length()
    power = F(2)**e
    if x < power:
        power /= 2
        e -= 1
    lo, hi = log_reduced(x/power)
    a, b = log_reduced(F(2))
    return lo+min(e*a,e*b), hi+max(e*a,e*b)


def lower_exp_positive(x):
    a = F(1)
    out = a
    for k in range(1, 45):
        a *= x/k
        out += a
    return out


primes = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
squares = [(p, n) for p in primes for n in range(1,836)
           if p*p*n <= 835 and gcd(n,30) == 1]
assert len(squares) == 10
density = F(4,15)
shift = F('.57721566490') + logarithm(2)[0] + logarithm(3)[0]/2 + logarithm(5)[0]/4
amplitude = F(409,120)


def small_lower(r):
    r = F(r)
    x, y = logarithm(r)
    bare = density*(x+shift-1)-amplitude/r**2
    positive = sum(F(2,p*(p-2))*(density*(logarithm(r/p)[0]+shift)
                   - F(14,15)*p/r - amplitude*p*p/r**2) for p in primes)
    affine = (1-logarithm(r/430)[1])/430
    negative = sum(max(0,F(1,n*p*(p-2))-affine) for p,n in squares)
    return F('7.0142')*(bare+positive-negative)-2*y


def mass_upper(r):
    return (F(2,15)+F(4,15)*F('.052')+
            (F('2.12')*F('1.17')-3)/r+F(280,r*r))


if __name__ == '__main__':
    for r in (220,835):
        z = small_lower(r)
        mass = mass_upper(r)
        assert z > F('2.4516') and mass < F('.15063')
        assert 24*F('1.46')**2*F(25,193)*mass < 1
        print(r,'denominator lower',float(z),'mass upper',float(mass))
    slope = F(1,2)-F('.485645')
    need = logarithm(90)[1]-2*logarithm(F('1.46'))[0]-90*slope
    assert F(1,90) < slope and need < F('2.4510')
    z = F(3,32)*90
    eps = 2/(z*lower_exp_positive(z/2))
    k = F('3.562144835')*F('.741')*(1-eps)/F(3,8)
    assert k > F('7.01424348006')
    rlog = logarithm(F('1.46'))[0]+(F(1,4)-F(65,384))*90-logarithm(90)[1]/2
    rmin = lower_exp_positive(rlog)
    assert rmin > F('220.11642271885')
    big = F('.28376892310')*(logarithm(835)[0]+shift)-F('.258493')
    assert big > F('2.28108') > F('2.28')
    print('K, R, required minimum, large denominator', *(float(x) for x in (k,rmin,need,big)))
