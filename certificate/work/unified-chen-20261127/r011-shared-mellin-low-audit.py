"""Direct fourth-moment calculation, fixed primitive conductor and seven 632 rows."""
from contextlib import ExitStack
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction
from importlib import import_module
from itertools import pairwise
from unittest.mock import patch

raw = import_module("r011-one-raw-moment-audit")
switch = raw.switch
rows632 = raw.sieve632
B = switch.B

ordinary = (
    (".1853030762", ".1933749983"), (".1778579922", ".1877238908"),
    (".1736834870", ".1744175529"), (".1680570309", ".1722913841"),
    (".1829508066", ".1830307449"), (".1958884184", ".2025901123"),
    (".2033902262", ".2029096862"),
)
published_net = (".00221066", ".00550300", ".00512375", ".00758932",
                 ".00085694", ".00295299", ".00177024")
published_cost = (
    (".1781616410", ".1884558924"), (".1656381028", ".1803612487"),
    (".1677019001", ".1653219623"), (".1528949962", ".1642402810"),
    (".1670068516", ".1818492687"), (".1908298098", ".1995085703"),
    (".1952710993", ".2010367127"),
)
bands = []
costs = []
spectral_values = []


def fourth_moment(l, beta, left, fixed_width=None):
    plateau = beta*l
    bottom = plateau-B(".1")
    top = (1-beta-left)*l+B(".1")
    assert bottom.lo > B("13.9").hi
    height = (top/plateau).log()+B(".05")/bottom+1/(2*top)
    first = 2/plateau
    second = 20/bottom+2*(top+1)/(top*top)+2/(plateau*plateau)
    assert (height*second-first*first).lo > 0
    rem = height*(-bottom/2).exp()/(1-(-2*bottom).exp())
    rem += (((top+1)/bottom).log()+switch.rho(bottom/2)+switch.rho((top+1)/2))/2
    rem += (-bottom/6).exp()
    tilt = B(9)/(4*l)
    assert (3*tilt).hi < 1
    width = fixed_width if fixed_width else switch.arithmetic.larger(B("1.25"),switch.root(second/height))
    assert width.lo >= B("1.25").lo
    # The product of the kernel reciprocal and the envelope has its maximum at a joint.
    value1 = height*(width*width+(first/height)*(first/height))
    value2 = second*(1+width*width*(first/second)*(first/second))
    slope = switch.arithmetic.larger(value1,value2)/(2*width)
    intercept = rem+slope*(B(".2")+switch.arithmetic.larger(B(0),((width+B("1.5"))/4).log()))
    # Price one pointwise factor, then multiply three. The other factor uses the convolution.
    pointwise = slope/(B(1).exp()*tilt)*(tilt*(intercept/slope+B("4.72").log())).exp()
    mass = first*(2+(height*second/(first*first)).log())/B("3.14159")
    zeroconv = rem+mass*(B(".2")+(4+second/first).log())+first/B("3.14159")
    remaining = mass/((1-3*tilt)*B(1).exp()*tilt)
    remaining *= (tilt*(zeroconv/mass+3*tilt/(1-3*tilt))).exp()
    bands.append((width.lo,width.hi,(height*second/(first*first)).lo))
    return B(".25457")*switch.root(pointwise*pointwise*pointwise*remaining)


def spectral(l,r,z,beta,m,u,t,stops,cap,masses=None,classical_power=None,*,width=None):
    assert masses is not None and m==stops[0] and u==t
    left_l,right_l,logz,exponent = map(switch.rational,(l,r,z,beta))
    low,high = logz/right_l,1-2*exponent
    knots = [low+(high-low)*B(w) for w in ("0",".4",".75","1")]
    total = [B(0),B(0)]
    for bottom,top in pairwise(knots):
        upper = fourth_moment(left_l,exponent,bottom,fixed_width=width)
        harmonic = (top/bottom).log()+switch.rho(top*left_l)+switch.rho(bottom*left_l)
        common = 3*switch.volume(13)/(2*switch.volume(cap))*switch.root(harmonic)*upper
        for j,L in enumerate((left_l,right_l)):
            flat = masses[0]*(-L/2).exp()
            spaced = masses[1]*(-(1-top)*L/2).exp()/switch.root(2)
            total[j] += L*common*(flat+spaced)
    spectral_values.append(tuple(x.hi for x in total))
    return total


def chord(oa,ob,sl,sr,l,r):
    # Work from printed upper costs, each rounded up before the analytic minimum.
    cost = [x.hi.quantize(Decimal("1E-10"),rounding=ROUND_CEILING) for x in (sl,sr)]
    costs.append(tuple(cost))
    sl,sr=map(B,cost)
    if ob.hi <= oa.lo and sl.hi <= sr.lo:
        return ob-sr
    return rows632.interval_lower_original(oa,ob,sl,sr,l,r)


def main(width=None):
    intervals = [(idx,Fraction(z[0]),Fraction(z[1]),m,t)
                 for idx,(z,m,t) in enumerate(zip(
                     switch.rows[:5], (13,22,45,83,118),(179,661,2213,2971,8000)))]
    intervals.extend(((5,Fraction(80),Fraction(85),179,32768),
                      (5,Fraction(85),Fraction(90),359,65536)))
    result = []
    with ExitStack() as stack:
        stack.enter_context(patch.object(switch,"paper",raw.table))
        stack.enter_context(patch.object(switch,"block",raw.switch_block))
        stack.enter_context(patch.object(switch,"volume",raw.switch_volume))
        stack.enter_context(patch.object(switch,"spectral",lambda *args,**kw:spectral(*args,**kw,width=width)))
        stack.enter_context(patch.object(rows632,"interval_lower_original",rows632.interval_lower,create=True))
        stack.enter_context(patch.object(rows632,"interval_lower",chord))
        for row,(oa,ob) in zip(intervals,ordinary):
            result.append(rows632.run(*row,B(oa),B(ob),True))
    if width is None:
        assert all(rate>Decimal(required) for rate,required in zip(result,published_net))
        assert costs==[tuple(map(Decimal,v)) for v in published_cost]
    for (idx,l,r,m,t),cost,price,lower in zip(intervals,costs,spectral_values,result):
        print(l,r,'nonprincipal',*price,'total',*cost,'net',lower)
    print('21 widths',min(x[0] for x in bands),max(x[1] for x in bands),
          'minimum HD/C^2',min(x[2] for x in bands))


if __name__=="__main__":
    import sys
    main(B(sys.argv[1]) if len(sys.argv)>1 else None)
