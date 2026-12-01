"""One closed interval for the high physical sieve. Directed Decimal endpoints."""
from bisect import bisect_right
from fractions import Fraction
from importlib import import_module
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'unified-chen-20261127'))
frozen = import_module('fewer-high-from-90')
rates = import_module('r012-high-single-freeze-audit')
rosser = frozen.rosser
src, B = frozen.src, frozen.B
a, d, theta = B(3)/32, B(21)/80, B('.475')


def analytic_square_level(Y):
    """The existing two radial regimes of the ordinary marked square."""
    l, h = 90, 108
    k = B('3.562144835')*Y/(B(3)/8)
    log_scale = B('1.46').log()
    log_radius = lambda x: (B(1)/4-d/2)*x+log_scale-B(x).log()/2
    width = lambda x: log_radius(x)-a*x
    assert width(l).lo > 0 and (k*B('.28376892310')).hi < 2 and k.lo > B('6.96779').hi
    offset = B('.57721566490')+B(2).log()+B(3).log()/2+B(5).log()/4
    lower = (k*B('.28376892310')-2)*log_radius(h)+k*(B('.28376892310')*offset-B('.258493'))
    other = 2*(-a*l/2).exp()/(a*l)*(1-(-width(h)).exp())+1/((a*l).exp()-2)
    levels = []
    for x in (l,h):
        log_upper = B(99).log()+B(x-99)/99
        penalty = (width(x)-1+(-width(x)).exp())/(a*l)+other
        levels.extend((B('.5')+(2*log_scale+lower-k*penalty-log_upper)/x,
                       B('.5')+(2*log_scale+B('2.45237')-log_upper)/x))
    return B(min(x.lo for x in levels))


def endpoints(l=90, h=108, level='.4854', labels=True, check_square=True,
              strong=False):
    _, bare, gain, parts = rosser.bridge(l, h, sigma=Fraction(level),
        pairs=(), half_single=True, exact_labels=labels)
    eps = 2*(-a*l/2).exp()/(a*l)
    Y, k = (frozen.labels.labels(l,h) if labels else
            (B('.741')*(1-eps), 1-eps-B('.000221635')))
    if check_square:
        assert analytic_square_level(Y).lo > B(level).hi
    t = theta/k
    w = (t-d)*l/3
    alpha = B(50)/193
    price = 15*a*l/Y*(B('.600001')+alpha*(t*l+B(105).log()/2)-4*alpha-B('.6575'))*((t-B('.5'))*l).exp()
    tau = B(33)/40*(B(5)/16)*a/Y
    damage = B('.000035')*tau*tau*(1+((d/a).log()+B('.000222')+eps+1/((a*l).exp()-1))/2)
    head = h*gain+damage*h**3
    primes, harmonic = rosser.harmonic_table(l)
    initial_mass = (a*l).log()+B('.261498')+eps
    left_level = t*l
    pair_old, marginal = B(0), B(0)
    aggregate = B(0)
    count_weights = list(src.G.physical_weights())
    for last, mass, dr, reciprocal in count_weights:
        threshold = src.mx(a*l,(t-2*a)*l-dr-4)
        old = rosser.pair_blocks(last,dr,w,threshold,l,frozen.cuts,True,left_level,d*l)
        pair_old += mass*old
        # Every new prime s is larger than primes[-1]. One old prime p
        # contributes no more than min(exp(dr)/primes[-1]^2, 1/p)/s.
        speed = dr.exp()/B(primes[-1]**2)
        total, start = B(0), bisect_right(primes,last)
        for end in (*frozen.cuts, primes[-1]):
            stop = bisect_right(primes,end)
            if stop > start:
                total += src.mn((stop-start)*speed,harmonic[stop]-harmonic[start])
                start = stop
        marginal += mass*total/(2*threshold)
        aggregate += mass/(4*threshold)

    def cosh_terms(L):
        upper_mass = initial_mass+B(L-l)/l
        average = B(0)
        for last, mass, dr, reciprocal in count_weights:
            U = t*l-dr
            v = upper_mass-reciprocal
            average += mass*(B('1.002')/U*(1+1/(U-4))+1/(2*a*l))*(src.prefix.cosh(v)-1-v*v/2)
        log251 = B(251).log()
        ratio = log251/(log251+1)
        W = src.P(log251)/log251/251*(B('1.002')*(2-B(-1).exp()*(1-ratio*ratio))-B(232)/251)
        v = upper_mass-sum((1/B(q) for q in src.primes(251)),B(0))
        nu = theta-3*a
        tail = W*((-nu*l/2).exp()+(B('1.002')/(nu*l)*(1+1/(nu*l-4))+1/(2*a*l))*(src.prefix.cosh(v)-1))
        return average+tail

    assert (initial_mass-harmonic[-1]).lo > 0
    for L in (l,h):
        offset = B(L-l)
        # The 1/L tangent is taken at 94 and the negative quadratic kept.
        mid = B(99 if strong else 94)
        ordinary = bare + head*(2/mid-B(L)/(mid*mid))-damage*L**2
        new_mass = initial_mass+offset/l-harmonic[-1]
        pair = pair_old*l/L + marginal*new_mass+aggregate*new_mass*new_mass
        spectral = (parts[0]+price*(pair+cosh_terms(L))
                    +parts[3]*(-B('.07')*offset).exp()
                    +parts[5]*(-B('.14')*offset).exp())
        assert ((t-d)/3).lo > B('.07').hi
        assert (B('.14')+B(3)/l + t+B(65)/192-1).hi < 0
        switched = rates.switched(B(L),2)+B('.000046381')
        if strong:
            slow, middle, fast = B('.0141'), B('.0831'), B('.105')
            mixing = (fast-middle)/(fast-slow)
            assert (B('.004441')+B('.002683')*mixing*((slow-middle)*3).exp()).hi < B('.004967').lo
            assert (B('.002383')+B('.002683')*(1-mixing)*((fast-middle)*3).exp()).hi < B('.004558').lo
            switched += (B('.004967')-B('.004671'))*(-slow*offset).exp()
            switched += (B('.004558')-B('.005212'))*(-fast*offset).exp()
        margin = ordinary-spectral-switched
        if (l,h) == (90,108):
            assert margin.lo > B('.00004874' if L==l else '.00031292').hi
            if strong:
                assert margin.lo > B('.00029926' if L==l else '.00037522').hi
        print(L, 'ordinary before spectrum',ordinary.lo,'ordinary spectrum', spectral.hi,
              'switched',switched.hi,'net', margin.lo)


if __name__ == '__main__':
    endpoints(strong='--strong' in sys.argv)

