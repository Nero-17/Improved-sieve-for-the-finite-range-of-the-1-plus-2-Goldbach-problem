"""Independent low switched upper weight. Only the old radial integral is imported.

The square-prefix enclosure has the printed width three. The analytic blocks
above 2971 use finite Rosser--Schoenfeld endpoints, never an infinite tail.
Run without arguments for the pure fourth-degree weight. Pass --old-ratio to
check the earlier degree-six prefix and its original higher-power allowance.
"""
from contextlib import redirect_stdout
from fractions import Fraction
from functools import cache
from importlib import import_module
from io import StringIO
from itertools import pairwise
from math import ceil, isqrt
from pathlib import Path
import sys

directory = Path(__file__).resolve().parent
sys.path.insert(0, str(directory / "r009-low-common-switch"))
with redirect_stdout(StringIO()):
    radial = import_module("common")
    last_radial = import_module("r009-low-switch-merge")
arithmetic = import_module("r005-center-ramp-check")
B = arithmetic.Bound
old_ratio = "--old-ratio" in sys.argv

paper = {
    179: (0, 0, 0), 359: (31, 12004069, 4840687),
    383: (35, 13069594, 5124598), 587: (66, 19569626, 6507429),
    641: (75, 21037582, 6746995), 661: (80, 21803833, 6864436),
    941: (119, 26686692, 7481778), 2213: (289, 38230909, 8314287),
    2971: (388, 42072492, 8464456),
}
rows = (
    ("42.83", "52", "4.45", ".35", 83, ".185303076244", ".193374998391", ".002249586"),
    ("52", "60", "5.19", ".35", 179, ".177857992251", ".187723890898", ".001766029"),
    ("60", "68", "5.89", ".3525", 359, ".174080944196", ".174843791164", ".000857828"),
    ("68", "73", "6.50", ".3525", 661, ".168448895921", ".172696189282", ".000461775"),
    ("73", "80", "6.85", ".3475", 941, ".183346964082", ".183438910731", ".000324532"),
    ("80", "90", "8", "65/192", 2971, ".196600701476", ".203532605354", ".000102725"),
)
published_endpoint_pairs = (
    (17339405, 19046567), (15957809, 18247429), (14908818, 16890028),
    (14742503, 15731388), (16507157, 18290577), (19609162, 20340250),
)
published_net = (".00065973", ".00348357", ".00508567", ".01492052", ".00020860", ".00002737")
small = tuple(p for p in range(3, 180, 2) if all(p % n for n in range(3, isqrt(p)+1, 2)))
remote_ends = (8000, 32768, 65536, 80000)


def rational(x):
    q = Fraction(x)
    return B(q.numerator) / q.denominator


def enclosed(v):
    return B(rational(radial.lo(v)).lo, rational(radial.hi(v)).hi)


def power(x, s):
    return (B(x).log()*s).exp()


def root(x):
    return power(x, B(".5"))


def rho(x):
    return B(".12")*x*(-x/2).exp()


@cache
def harmonic(n):
    if n <= 179:
        return B(".5") + sum((1/B(p) for p in small if p <= n), B(0))
    if n in paper:
        j = paper[n][1]
        return harmonic(179) + B(j, j+2)/10**8
    assert n in remote_ends
    return B(n).log().log()+B(".26149", ".26157")+B(0, (2/(root(n)*B(n).log())).hi)


def count(n):
    if n in paper:
        return B(41+paper[n][0])
    assert n in remote_ends
    ell = B(n).log()
    upper = B(n)*(1+B("1.2762")/ell)/ell
    if n >= 60184:
        upper = arithmetic.smaller(upper, B(n)/(ell-B("1.1")))
    return B(ceil((n/(ell-1)).lo), int(upper.hi))


@cache
def block(a, b):
    assert 179 <= a < b and a in (*paper, *remote_ends) and b in (*paper, *remote_ends)
    n = count(b)-count(a)
    s = harmonic(b)-harmonic(a)
    qlo = s*s/B(n.hi)
    qhi = (1/B(b)+1/B(a+1))*s-B(max(0, n.lo))/(b*(a+1))
    qhi = arithmetic.smaller(qhi, (1+4/(3*root(a)))/(a*B(a).log()))
    if a in paper and b in paper:
        j = paper[b][2]-paper[a][2]
        qlo = arithmetic.larger(qlo, B(j-3)/10**10)
        qhi = arithmetic.smaller(qhi, B(j+3)/10**10)
    assert 0 < qlo.lo < qhi.hi
    return n, s, B(qlo.lo, qhi.hi)


def pieces(a, b):
    # 384 is between consecutive odd primes 383 and 389.
    a, b = (383 if x == 384 else x for x in (a, b))
    if b <= 179 or a >= b:
        return ()
    points = [max(179, a), *(p for p in paper if max(179, a) < p < b), b]
    return tuple(pairwise(points))


@cache
def shifted(a, b):
    atom = squared = collision = B(0)
    for p in small:
        if a < p <= b:
            g = 1/B(p-1)
            atom += g
            squared += g*g
            collision += g/p
    for left, right in pieces(a, b):
        _, s, q = block(left, right)
        scale = B((1+1/B(right-1)).lo, (1+1/B(left)).hi)
        atom += s+scale*q
        squared += scale*scale*q
        collision += scale*q
    return atom, squared, collision


def multiply(x, y, k):
    return [sum((x[i]*y[j-i] for i in range(j+1)), B(0)) for j in range(k+1)]


@cache
def coeff(a, b, k, mode, srat):
    """Powers from exact small factors, then Newton or positive tuple bounds."""
    s = rational(srat)
    e = [B(1)]+[B(0)]*k
    for p in small:
        if not a < p <= b:
            continue
        g = 1/B(p-1)
        m = g if mode == "principal" else (1-g)*power(p, s)
        if mode == "decaying":
            m *= root(B(2*p-3)/(p*(p-2)))
        for j in range(k, 0, -1):
            e[j] += m*e[j-1]
    for left, right in pieces(a, b):
        n, h, _ = block(left, right)
        z = [B(1)]
        if mode == "principal":
            g, q, _ = shifted(left, right)
            moment = [B(0), g, q]
            for j in range(3, k+1):
                moment.append(q*B(power(right-1, 2-j).lo, power(left, 2-j).hi))
            for j in range(1, k+1):
                v = sum(((-1)**(i-1)*moment[i]*z[j-i] for i in range(1, j+1)), B(0))/j
                z.append(arithmetic.larger(B(0), v))
        else:
            n = B(n.hi)
            if mode == "flat":
                secant = (power(right, s)-power(left, s))/(1/B(left)-1/B(right))
                mass = n*power(right, s)-secant*(B(h.lo)-n/right)
            else:
                mass = root(2)*power(n, B(".5")+s)*power(B(h.hi), B(".5")-s)
            for j in range(1, k+1):
                z.append(z[-1]*mass/j)
        e = multiply(e, z, k)
    return e


def profile(c):
    allowed = (*paper, 8000, 80000)
    def nearest(x):
        return x if x <= 179 else min(allowed, key=lambda y: (max(Fraction(x,y), Fraction(y,x)),y))
    m = nearest(max(13, ceil(Fraction(2*(c-83),9))))
    t = nearest(c*c//42)
    u = min(t, nearest(max(383, isqrt(c**3//378))))
    d = min(m, 383 if old_ratio else 384)
    if old_ratio:
        cap = [ceil(d*Fraction(7,17)**j) for j in range(3)]
    else:
        cap = [d, isqrt(3*d*d//16)+1, ceil(Fraction(3*d,16))]
    return m, u, t, cap


def alternating(end, k):
    return sum(((-1)**i*x for i, x in enumerate(coeff(13,end,k,"principal",0))), B(0))


def density(m, u, t, cap):
    b0, b1, b2 = (alternating(end, 2) for end in cap)
    outer, _, _ = shifted(m, t)
    far, diag_far, _ = shifted(u, t)
    _, diag_near, _ = shifted(m, u)
    assert shifted(13, cap[0])[0].hi < 1 and shifted(13, t)[0].hi < 2
    deriv = alternating(m,3)-b0*B(outer.hi)-(b1-b0)*B(far.hi)
    assert deriv.lo > 0 and outer.lo >= far.hi
    first, second = B(outer.lo)-B(far.hi), B(far.hi)
    expect = alternating(m,4)-B(outer.lo)*alternating(m,3)
    if old_ratio:
        e = coeff(13,cap[0],6,"principal",0)
        expect += e[6]-e[5]
    expect += (b0*(first*first-diag_near)+2*b1*first*second+b2*(second*second-diag_far))/2
    return expect, deriv.lo


def marked(m,u,t,cap,mode,srat):
    inner = coeff(13,m,4,mode,srat)
    a = coeff(m,u,2,mode,srat)
    b = coeff(u,t,2,mode,srat)
    v = sum(inner,B(0))+(a[1]+b[1])*sum(inner[:4],B(0))
    if old_ratio:
        v += sum(coeff(13,cap[0],6,mode,srat)[5:],B(0))
    for e,pair in zip(cap,(a[2],a[1]*b[1],b[2])):
        v += pair*sum(coeff(13,e,2,mode,srat),B(0))
    for p in (3,5,7,11,13):
        atom = power(p,rational(srat))
        if mode == "decaying":
            atom *= root(B(2*p-3)/(p*(p-2)))
        v *= 1+atom
    return v-1


def volume(c):
    v = B(1)
    for p in small:
        if p <= c:
            v *= 1-1/B(p-1)
    if c > 179:
        _, s, q = block(179,c)
        v *= (-s-B("1.52")*q).exp()
    return v


def spectral(l,r,z,beta,m,u,t,cap,c,masses=None,classical_power=None):
    rate = Fraction(9,2)/l
    s = rational(rate)
    l,r,z,beta = map(rational,(l,r,z,beta))
    a = beta*l
    first,top = z/r,1-2*beta
    knots = [first+q*(top-first) for q in (B(0),B(".4"),B(".75"),B(1))]
    if masses is None:
        masses = [marked(m,u,t,cap,mode,rate) for mode in ("flat","decaying")]
    if classical_power is None:
        classical_power = old_ratio
    tilt = B(".25457")*power(B("4.72"),s)/(1-s)
    total = [B(0),B(0)]
    for left,right in pairwise(knots):
        upper = (1-beta-left)*l+B(".1")
        start = a-B(".1")
        h = (upper/a).log()+B(".05")/start+1/(2*upper)
        b = 2/a
        d = 20/start+2*(upper+1)/(upper*upper)+2/(a*a)
        x,y = b/h,d/b
        def poisson(w,v):
            return 2*w/(w*w+v*v)
        c1,c2 = (poisson(B("1.25"),v) for v in (x,y))
        d1,d2 = (poisson(B(7),v) for v in (x,y))
        det = c1*d2-c2*d1
        narrow = arithmetic.larger(B(0),(h*d2-d1*b/y)/det)
        wide = arithmetic.larger(B(0),(c1*b/y-c2*h)/det)
        slope = narrow+wide
        intercept = slope/5+wide*(B("8.5")/4).log()
        intercept += h*(-start/2).exp()/(1-(-2*start).exp())
        intercept += (((upper+1)/start).log()+rho(start/2)+rho((upper+1)/2))/2
        intercept += B(".22") if classical_power else (-start/6).exp()
        fixed = 3*volume(13)/(2*volume(c))*root((right/left).log()+rho(left*l)+rho(right*l))
        fixed *= tilt*(2*slope/(B(1).exp()*s))*(2*slope/(B(1).exp()*s))*(s*intercept/slope).exp()
        for j,v in enumerate((l,r)):
            total[j] += fixed*(masses[0]*v*(-v/2).exp()
                            +masses[1]*v*(-(1-right)*v/2).exp()/root(2))
    return total


def row(index, row):
    l,r,z,beta = map(Fraction,row[:4])
    c = row[4]
    oa,ob,square = map(B,row[5:])
    m,u,t,cap = profile(c)
    assert m <= c <= t and B(t).log().hi < (rational(l)*B(".158")).lo
    assert l/8 >= 2+Fraction(7,2)*(1-2*beta)/beta
    assert beta*(beta-Fraction(1,8))*l > 2*beta-Fraction(1,8)
    expect, derivative = density(m,u,t,cap)
    gap = Fraction((harmonic(c)-rational(z).log()-B(".26157")).lo)
    if l == 80:
        last_radial.gap = gap
        last_radial.monotone_ramp.cache_clear()
        ramp,k = last_radial.monotone_ramp()
    else:
        ramp = radial.kernel["pair_error"](l,r,beta*l,beta*r,z,gap)
        qmass = radial.log(((1-2*beta)*r+Fraction(1,5))/z)+radial.kernel["rho"]((1-2*beta)*l+Fraction(1,5))-gap
        k = ramp/qmass
    x = (1-2*beta-z/r)/beta
    collision = shifted(c,t)[2]*enclosed(radial.log(1+x)/(1+x/2)/(4*beta)+k)/volume(c)
    main = [expect*volume(13)/volume(c)*(B(radial.base.first.radial.integral(v,beta,z,gap).hi)+enclosed(ramp)) for v in (l,r)]
    assert max(x.hi for x in main)*rational(r/(z*(c-1))).exp().hi < B(".5").lo
    fee = spectral(l,r,z,beta,m,u,t,cap,c)
    left,right = [B(a.hi)+B(e.hi)+B(collision.hi) for a,e in zip(main,fee)]
    if l == 80:
        test = ((B(fee[0].hi)-B(fee[1].hi))*(1-B("3.2")/(B("3.2").exp()-1))
                -(B(main[1].hi)-B(main[0].hi))*(1-B("1.25")/(B("1.25").exp()-1)))
        assert test.lo > 0 and left.hi < right.lo
        assert beta*(beta-Fraction(8,25))*l > 2*beta-Fraction(8,25)
        net = min((oa-left).lo,(ob-right).lo,(B(".203318720842")-(left+right)/2).lo)
    else:
        h = rational((r-l)/8)
        net = min((oa-left).lo,(ob-right).lo)
        assert ob.lo > oa.hi
        if right.lo > left.hi:
            den = 1-(-h).exp()
            stationary = h*(right-left)/((ob-oa)*den)
            if stationary.lo > 1 and stationary.hi < h.exp().lo:
                v = oa-left-(right-left)/den+(ob-oa)*(1+stationary.log())/h
                net = min(net,v.lo)
            else:
                assert stationary.hi <= 1 or stationary.lo >= h.exp().hi
    net = (B(net)-square-B("1e-12")).lo
    if not old_ratio:
        printed_left, printed_right = [B(q)/10**8 for q in published_endpoint_pairs[index]]
        assert left.hi < printed_left.lo and right.hi < printed_right.lo
        lower_left, lower_right = [B(int(v.lo*10**10))/10**10 for v in (oa,ob)]
        if l < 80:
            slope = (printed_right-printed_left)*h/(h.exp()-1)-(lower_right-lower_left)
            assert slope.lo > B(".00104").hi
            paper_min = lower_right-printed_right
        else:
            assert main[0].hi < B(".174884921").lo and main[1].hi < B(".203064414").lo
            assert fee[0].hi < B(".021070804").lo and fee[1].hi < B(".000202190").lo
            printed_test = ((B(".021070804")-B(".000202190"))*(1-B("3.2")/(B("3.2").exp()-1))
                           -(B(".203064414")-B(".174884921"))*(1-B("1.25")/(B("1.25").exp()-1)))
            assert printed_test.lo > B(".00399574").hi
            paper_min = lower_right-printed_right
            assert (lower_left-printed_left).lo > paper_min.hi
            assert (B(".20331872")-(printed_left+printed_right)/2).lo > paper_min.hi
        assert (paper_min-square-B("1e-12")).lo > B(published_net[index]).hi
    print(f"{l}: {m,u,t,cap}  derivative > {derivative:.8f}  principal upper {main[0].hi:.12f}, {main[1].hi:.12f}  "
          f"spectrum upper {fee[0].hi:.12f}, {fee[1].hi:.12f}  collision {collision.hi:.12f}  net {net:.12f}",flush=True)
    return net


if __name__ == "__main__":
    assert (count(8000).lo,count(8000).hi,count(80000).lo,count(80000).hi) == (1002,1016,7775,7851)
    power_min = (B("13.9")/3).exp()
    cost = (1+3/power_min)/(6*(1-1/root(2)))+(1+1/power_min)/(3*(1-1/root(power_min)))
    assert cost.hi < B(".96").lo
    print("higher-power relative cost", cost.hi)
    threshold = B(".00019627") if old_ratio else B(".00002738")
    assert min(row(i,line) for i,line in enumerate(rows)) > threshold.hi
