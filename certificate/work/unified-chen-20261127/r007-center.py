"""Directed estimates for the two switch weights at fixed Chen cutoffs."""

from fractions import Fraction
from pathlib import Path
import runpy


prior = runpy.run_path(str(Path(__file__).with_name('r006-center-check.py')))
Bound = prior['Bound']
positive_negative = prior['published_bounds']


def power(x, n):
    result = Bound(1)
    for _ in range(n):
        result *= x
    return result


a = Bound(3) / 32
b = Bound(65) / 192
theta = Bound('.399')
primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def boundary():
    # Taylor expansion about the midpoint of the first-prime interval.
    end = 1 - 2*b
    mid, radius = (a + end)/2, (end - a)/2
    constant = 1 - mid - b
    first, second = (end/a).log(), ((1-a)/(1-end)).log()
    whole = first + second
    value = (constant/b).log()*whole
    for k in range(1, 13):
        moment = 2*power(radius, k)/k if k % 2 else Bound(0)
        first = moment - mid*first
        second = (1-mid)*second - moment
        value -= (first+second)/(k*power(constant, k))
    ratio = radius/constant
    error = whole*power(ratio, 13)/(13*(1-ratio))
    return (value+Bound(-error.hi, error.hi))/2


def slope():
    end = Bound('.98')-2*b
    value = Bound(0)
    for i in range(32):
        x = a+(end-a)*i/32
        right = a+(end-a)*(i+1)/32
        w = 1-x
        kernel = (w/(w-b)-((w-b)/b).log())/(w*w)
        value += kernel*(right/x).log()/2
    return value


def mass_floor_at_120(quadratic):
    def density_derivative(w):
        return (w/(w-b)-((w-b)/b).log())/(w*w)
    first = density_derivative(2*b)*((Bound('.9')-2*b)/a).log()/2
    second = (density_derivative(Bound('.75'))*(Bound('.15')/a).log()
              +density_derivative(2*b)*((1-2*b)/Bound('.15')).log())/2
    assert max(first.hi,second.hi)<Bound('2.353').lo
    if quadratic:
        output = boundary()*(1-Bound(5)/720)-Bound('2.353')*5/720
    else:
        output = boundary()*(1-Bound(3)/240)-Bound('2.353')/240
    selberg = Bound('1.78107')*a*120/(theta*60+Bound('1.2704')+55*(-theta*24).exp())
    return output,output*2*Bound('1.78107')*a/theta,output*selberg


def ordinary(rate, n=256):
    # The integral and its derivative bound are formula (3) in cutoff-optimization.md.
    s = Bound(rate)/a
    upper = s-4
    coeff = [2*sum((Bound(1)/j for j in range(1,k,2)), Bound(0))/k for k in range(2,21)]
    total = Bound(0)
    for i in range(n):
        t = upper*(2*i+1)/(2*n)
        v = t/(2+t)
        poly = Bound(0)
        for c in reversed(coeff):
            poly = c+v*poly
        integral_i = v*v*poly+Bound(0,(power(v,21)/(1-v)).hi)
        total += integral_i*(1/(s-3-t)-1/(3+t))
    error = 2*power(upper,3)/(24*n*n)
    integral = upper*total/n + Bound(-error.hi,error.hi)
    return Bound('1.78107','1.78108')/s*(((s-1)*(s-b/a)/(b/a)).log()-integral)


def convolution_bound():
    alpha = Bound(2)/5
    value = 1+((alpha-1)*Bound(2).log()).exp()
    for p in primes:
        v = (alpha*Bound(p).log()).exp()
        value *= 1+(2*v+v*v)/(p*(p-2))
    tail = (Bound(32)/30)/3*(2*((alpha-1)*Bound(25).log()).exp()/(1-alpha)
                             + ((2*alpha-1)*Bound(25).log()).exp()/(1-2*alpha))
    return value*tail.exp()


def small_coefficient(n):
    result = Fraction(1)
    for p in primes:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return Fraction(0)
            result /= p-2
    assert n == 1
    return result


def cutoff_loss():
    total = Bound(0)
    zlog = Bound('15.875')
    error = sum(positive_negative(zlog),Bound(0))
    for n in range(1,18,2):
        coefficient = small_coefficient(n)
        mass = ((Bound('23.94')-Bound(n).log())/zlog).log()-error
        total += Bound(coefficient.numerator)/coefficient.denominator*mass
    return total


def normalizers(left, right):
    z = (a*left).exp()
    deleted = (1/(a*(z-2))).exp()*(1+1/(z-2))
    upper_z, _ = positive_negative(a*left)
    _, lower_cut = positive_negative(theta*left/3)
    rosser = 2*Bound('1.78108')*a/theta*(upper_z+lower_cut).exp()*deleted
    available = Bound('1.2703')-55*(-theta*left/5).exp()
    selberg = Bound('1.78108')*a*upper_z.exp()*deleted/(theta/2+available/right)
    return rosser, selberg


def mass(left, right, quadratic):
    harmonic = sum((Bound(1)/j for j in range(1,17)), Bound(0))
    if quadratic:
        expectation = sum((Bound(6)/(j*(j+2)*(j+3)) for j in range(1,17)),Bound(0))
        clipped = Bound(5)/6 - Bound('1.5')*(-left/25).exp() + Bound(2)/3*(-3*left/50).exp()
        variation = Bound('1.55')
    else:
        expectation = Bound(3)/2-Bound(1)/17-Bound(1)/18
        clipped = (1-(-left/25).exp())/2
        variation = Bound(3)
    sharp = boundary()*(1-expectation/right)-Bound('1.19')*(1-harmonic/left)*clipped/right
    ha = sum(positive_negative(a*left),Bound(0))
    hb = sum(positive_negative(b*left),Bound(0))
    first = ((1-2*b)/a).log()+ha
    second = ((1-a)/(2*b)).log()+hb
    error = (ha*((1-a-b)/b).log()/(1-a) + hb*first/b
             + variation*2*left*left*b*(-b*left/2).exp()/25*first*second)/2
    return sharp+error


if __name__ == '__main__':
    print('boundary', boundary().lo, boundary().hi, 'slope', slope().lo)
    print('convolution absolute moment', convolution_bound().hi, 'small cutoff loss', cutoff_loss().lo)
    for quadratic in (False,True):
        print('continuum lower limits', quadratic, *(x.lo for x in mass_floor_at_120(quadratic)))
    for interval in [(80,100),(100,120),(120,140),(140,160),(120,120)]:
        left, right = map(Bound, interval)
        normal = normalizers(left,right)
        print(interval, [[str((mass(left,right,q)*multiplier+Bound('1e-8')).hi)
                          for multiplier in normal] for q in [False,True]])
    for rate in ('.481','.485','.4875','.490','.4925'):
        value = ordinary(rate)
        print(rate,value.lo,value.hi)
