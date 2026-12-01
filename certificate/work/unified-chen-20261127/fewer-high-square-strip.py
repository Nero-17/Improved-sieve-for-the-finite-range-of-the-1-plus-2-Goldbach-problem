"""Physical Selberg square, all 72 <= log N <=108. Rational small-radius tests."""
from fractions import Fraction as Q
from importlib import import_module

src = import_module('fewer-high-square-probe')
B, I = src.B, src.I
a = Q(3, 32)


def small_radii():
    terms = src.divisors(835, 835)
    count, sum_u, sum_h = 0, 0, Q(0)
    minimum, maximum = Q(100), Q(0)
    n_cuts = 0
    low = Q(115, 2)
    for j, (left, u) in enumerate(terms):
        count += 1
        sum_u += u
        sum_h += Q(1, u)
        right = Q(terms[j+1][0] if j+1 < len(terms) else 835)
        left = max(Q(left), low)
        if right < left:
            continue
        n_cuts += 1
        for radius in (left, right):
            dyadic = radius.numerator.bit_length() - radius.denominator.bit_length()
            if 2**dyadic > radius:
                dyadic -= 1
            v = (radius-2**dyadic)/(radius+2**dyadic)
            assert 0 <= v <= Q(1,3)
            upper_log = dyadic*Q('.693147180560')+2*sum(
                v**(2*k+1)/(2*k+1) for k in range(4))
            upper_log += 2*v**9/(9*(1-v*v))
            lower = Q('6.96779')*(sum_h-count/radius)-2*upper_log
            minimum = min(minimum, lower)
            maximum = max(maximum, count/radius-sum_u/radius**2)
        vertex = Q(2*sum_u,count)
        if left <= vertex <= right:
            maximum = max(maximum, Q(count*count,4*sum_u))
    assert minimum>Q('2.45237') and maximum<Q('.141529')
    print('small radius',n_cuts,'rational intervals; lower and upper',float(minimum),float(maximum))


def scalar():
    slope = B('.28376892310')
    shift = B('.57721566490')+B(2).log()+B(3).log()/2+B(5).log()/4
    alpha = I(a)
    r0 = B('1.46')
    def r(L,x):
        return r0*((B('.25')-x/2)*L-B(L).log()/2).exp()
    assert r(72,I(Q(65,192))).lo>B('57.5').hi
    assert (B(108)/40+r0.log()-B(108).log()/2).hi<B(7).log().lo
    assert (alpha*72).exp().lo>835
    assert B('.0162').lo>1/B(72).lo
    assert (B('.0162')*72-B(72).log()+2*r0.log()+B('2.45237')).lo>B('.098').hi
    assert (24*r0*r0*(B(25)/193)*B('.150175')).hi<B('.99518').lo
    for l,h in ((72,87),(87,108),(96,98),(98,102),(96,102),(102,108),(104,108)):
        width=alpha*l
        eps=2*(-width/2).exp()/width
        k=B('3.562144835')*B('.741')*(-eps).exp()/(B(3)/8)
        v=B(h)/40+r0.log()-B(h).log()/2
        sign = k*slope-2
        assert sign.hi<0 and k.lo>B('6.96779').hi
        derivative=B('.0162')+sign*alpha-1/B(l)
        assert derivative.lo>0
        baseline=B('.0162')*l-B(l).log()+2*r0.log()+sign*width+k*(slope*shift-B('.258493'))
        loss=-sign*v+k*((v-1+(-v).exp())/width+eps*(1-(-v).exp())+1/(width.exp()-2))
        slack=baseline-loss
        assert slack.lo > B('.00274').hi
        small_l=B('.0162')*l-B(l).log()+2*r0.log()+B('2.45237')
        level=B('.4838')+B(min(slack.lo,small_l.lo))/h
        if l==102: assert level.lo>B('.48535').hi
        if l==104: assert level.lo>B('.4855').hi
        if (l,h)==(96,98): assert level.lo>B('.48569').hi
        if (l,h)==(96,102): assert level.lo>B('.48533').hi
        if l==98: assert level.lo>B('.48548').hi
        print('radii',l,h,'k, derivative, lower on the level',k.lo,derivative.lo,level.lo)


if __name__=='__main__':
    small_radii()
    scalar()
