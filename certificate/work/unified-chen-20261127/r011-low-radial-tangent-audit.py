"""Independent evaluation of the low radial lemma and the seven full 632 prices."""
from contextlib import ExitStack
from decimal import Decimal
from fractions import Fraction as Q
from importlib import import_module
from unittest.mock import patch

fourth = import_module("r011-shared-mellin-low-audit")
ordinary = import_module("r011-telescoped-low-audit")
data = fourth.raw
switch = fourth.switch
rows = fourth.rows632
B, rational = switch.B, switch.rational

ordinary_lower = (
    (".1833988521", ".1922469768"), (".1726666838", ".1844738263"),
    (".1698389929", ".1698808309"), (".1620511390", ".1660460356"),
    (".1823391857", ".1826073171"), (".1940151409", ".2010251897"),
    (".2018253036", ".2016045045"),
)
published_upper = (
    (".1788190660", ".1890160144"), (".1659692152", ".1806514321"),
    (".1678877573", ".1654730469"), (".1530292892", ".1643572246"),
    (".1670846144", ".1818966624"), (".1908535573", ".1995144250"),
    (".1952765943", ".2010404236"),
)
published_lower = (".00020288", ".00150045", ".00109340", ".00122703",
                   ".00038612", ".00133386", ".00046135")


def power(x, n):
    value = B(1)
    for _ in range(n):
        value *= x
    return value


locations = []


def radial(point, beta, z, gap):
    length, gate, base, discrepancy = map(rational, (point, beta, z, gap))
    y = gate*length
    top = length-2*y
    x = (top-base)/y
    alpha = base/length
    clip = rational(max(Q(3, 1)/point, Q(1, 25)))
    assert 0 < x.lo and x.hi < 1 and (top-base).lo > 1
    assert (1-clip-alpha-2*gate).lo > 0 and (y-3*base).lo > 0
    assert discrepancy.lo > 0
    boundary_height = 2*(1+x).log()/(2+x)
    # Closed forms for the atanh moments, independently of the inhomogeneous recurrence.
    j = 1-2*gate
    end = (j-alpha)/(1-alpha)
    logarithm = (j/(j-end)).log()
    def moment(degree):
        return power(j, degree)*logarithm-sum(
            (power(j, degree-n)*power(end, n)/n for n in range(1, degree+1)), B(0))
    upper = moment(1)+moment(3)/3+moment(5)/(5*(1-end*end))
    log_bounds = []
    def face(s):
        value = B(0)
        for i,k,m in ((alpha,gate,gate),(gate,alpha,gate),(gate,gate,alpha)):
            t = s-i
            ell = ((t-k)/k).log()+((t-m)/m).log()
            log_bounds.append(ell)
            value += ell/(4*t)
        return value
    right, left = face(1), face(1-clip)
    assert min(v.lo for v in log_bounds) > 0 and max(v.hi for v in log_bounds) < 3
    slope = right-upper
    assert slope.lo > 0
    curvature = switch.arithmetic.larger(B(0), (right-left)/(2*clip)-slope)/(1-clip)
    mass = 1-79/(105*length)
    assert (5/(6*mass)).hi < 1
    cap = length*clip
    mean = B(5)/6-3*(-2*cap).exp()/2+2*(-3*cap).exp()/3
    continuous = mass*upper-mass*slope*mean/length+19*curvature/(18*length*length)
    short = -discrepancy*boundary_height*(1-1/(top-base))
    # Show the derivative chord and its point of maximum separately.
    chord_slope = (2+x)/(y*(1+x)*(1+x))
    at_left = 1-chord_slope*(top-1)
    assert at_left.lo > 0
    short += 4*(-base/2).exp()*(chord_slope+at_left/base)/y
    crossover = 8*B(10).log()
    short += B(".24")*(crossover+2)*(-crossover/2).exp()/y
    locations.append((gap,min(v.lo for v in log_bounds),max(v.hi for v in log_bounds),
                      slope.lo,curvature.hi,(top-base).lo,(y-3*base).lo))
    return continuous+mass*short/(4*gate)


def main():
    setup = [(i,Q(row[0]),Q(row[1]),m,t) for i,(row,m,t) in enumerate(zip(
        switch.rows[:5], (13,22,45,83,118), (179,661,2213,2971,8000)))]
    setup += [(5,Q(80),Q(85),179,32768),(5,Q(85),Q(90),359,65536)]
    originals = []
    old_chord = rows.interval_lower
    def capture(oa,ob,sl,sr,l,r):
        originals.append((sl.hi,sr.hi))
        if ob.hi < oa.lo:
            assert sl.hi < sr.lo
            return ob-sr
        return old_chord(oa,ob,sl,sr,l,r)
    with ExitStack() as stack:
        stack.enter_context(patch.object(switch,"paper",data.table))
        stack.enter_context(patch.object(switch,"block",data.switch_block))
        stack.enter_context(patch.object(switch,"volume",data.switch_volume))
        stack.enter_context(patch.object(switch,"spectral",fourth.spectral))
        stack.enter_context(patch.object(switch.radial.base.first.radial,"integral",radial))
        stack.enter_context(patch.object(rows,"interval_lower",capture))
        for row,ols in zip(setup,ordinary_lower):
            rows.run(*row,*map(B,ols),True)
    for row,actual,ols,upper,threshold,detail in zip(setup,originals,ordinary_lower,
            published_upper,published_lower,locations[::2]):
        i,l,r,_,_=row
        assert all(act <= Decimal(printed) for act,printed in zip(actual,upper))
        net,where = ordinary.net(l,r,*ols,upper,switch.rows[i][7])
        assert net>Decimal(threshold)
        print(l,r,"net",net,where,"discrepancy",rational(detail[0]).lo)
    print("log range",min(v[1] for v in locations),max(v[2] for v in locations),
          "minimum slope",min(v[3] for v in locations),
          "maximum curvature",max(v[4] for v in locations),
          "minimum T-Z and Y-3Z",min(v[5] for v in locations),min(v[6] for v in locations))


if __name__ == "__main__":
    main()
