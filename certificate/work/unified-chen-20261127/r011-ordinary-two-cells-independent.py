"""Independent ordered-rank series and endpoint ledger for the two Rosser cells."""
from fractions import Fraction as Q
from importlib import import_module
from functools import cache
from math import isqrt

B = import_module("r005-center-ramp-check").Bound


def enclose(x):
    x = Q(x)
    return B(x.numerator) / x.denominator


def pair(lo, hi):
    return B(enclose(lo).lo, enclose(hi).hi)


def power(x, n):
    y = B(1)
    for i in range(n):
        y *= x
    return y


@cache
def ordered_coeff(j, n):
    if j == 0:
        return Q(n == 0)
    if n < j:
        return Q(0)
    c = 1 - Q(2, j)
    cosk = [1, c]
    for k in range(2, n + 1):
        cosk.append(2 * c * cosk[-1] - cosk[-2])
    return sum(2 * (1 - cosk[k]) * ordered_coeff(j - 1, n - k)
               for k in range(1, n - j + 2)) / n


def rank_enclosure(j, s):
    if j == 0:
        return B(1)
    v = s - j - 1
    if v <= 0:
        return B(0)
    scale = 10 ** 21
    m = isqrt(((1 + v) * scale * scale).__floor__())
    w = pair(Q(m - scale, m + scale), Q(m + 1 - scale, m + 1 + scale))
    wsum = B(0)
    for n in range(38, j - 1, -1):
        wsum = wsum * w + enclose(ordered_coeff(j, n))
    finite = wsum * power(w, j)
    return B(finite.lo, (finite + 4 ** j * power(w, 39) / (1 - w)).hi)


@cache
def deviation(s, lower=False):
    s = Q(s)
    v = sum((rank_enclosure(j, s) for j in range(int(lower), 6, 2)), B(0))
    z = B("3.562144835","3.562144837") * v / enclose(s) - 1
    return -z if lower else z


@cache
def derivative(s, lower=False, n=1):
    s = Q(s)
    if n == 0:
        return deviation(s,lower)
    if not lower and s < 3:
        if n == 1:
            return B("3.562144835","3.562144837") / enclose(s*s)
        return n * derivative(s,False,n-1) / enclose(s)
    if lower and s < 2:
        return B(0)
    return (n * derivative(s,lower,n-1) + derivative(s-1,not lower,n-1)) / enclose(s)


def coefficients(theta):
    theta = Q(theta)
    a, d = Q(3,32), Q(21,80)
    s = theta/a
    I = B(0)
    J = B(0)
    nodes = [Q(1),s-Q(7,2),s-3]
    for left, right in zip(nodes,nodes[1:]):
        length = enclose(right/left).log()
        g0, g1 = [deviation(s-x) for x in (left,right)]
        h0, h1 = [derivative(s-x) for x in (left,right)]
        k0, k1 = [derivative(s-x,False,2) for x in (left,right)]
        dx, dy = enclose(left), enclose(right)
        I += length*(2+g0+g1)/2 + length*length*(dx*h0-dy*h1)/10
        I += power(length,3)*(dx*h0+dx*dx*k0+dy*h1+dy*dy*k1)/120
        J += length*(h0+h1)/2 + length*length*(dx*k0-dy*k1)/12
    x0 = theta-3*a
    low = 1-deviation(s,True)-I/2
    low -= B("3.562144835","3.562144837") * enclose(d*(theta-x0)/(x0*(theta-d))).log()/(2*enclose(s))
    return low,J,derivative(s,True)


def regular_rows(common_square=False):
    a,d,c,b = map(enclose,(Q(3,32),Q(21,80),Q(31,96),Q(65,192)))
    level = B(".4838")
    high = B("1.78108")*a/level*((c*(level-d)/(d*(level-c))).log()
             +(b*(b/c).log()+(b-level)*((level-c)/(level-b)).log())/(b-c))
    pole = B(50)/193
    v = lambda x: 1/(x.exp()-1)
    r = lambda x: B(".12")*x*(-x/2).exp()
    spectral_fees = [".011311740",".012845861",".009841860"]
    bare_floors = [".19918657",".20207245",".20210617",".20211069"]
    if common_square:
        bare_floors=[".1992602454",".2020963597",".2021098441",".2021115979"]
    proposed=((".2013252154",".2003101454"),(".2006763297",".1999732597"),
              (".2017074341",".2015694941"))
    A_floors = ["1.5159575","1.4774700","1.4802248","1.4785778"]
    B_ceilings = ["5.657751e-8","5.649670e-8","5.644041e-8","5.656884e-8"]
    fees = {108:".2012221035",120:".2000787061",140:".1988799038",155:".1982559726"}
    for i,(l,h,t,mass) in enumerate((
        (108,120,".475","59.142655"),(120,140,".477","59.044084"),
        (140,155,".477","53.530787"),(155,4600,".477","50.393545"))):
        lo,J,df = coefficients(t)
        x = B(l); theta = B(t); x0 = theta-3*a
        eps = (2*(-a*x/2).exp()/(a*x)) if l<155 else B(".000223")
        Y = B(".741")*(1-eps) if l<155 else B(".740")
        tau = B(33)/40*(B(5)/16)*a/Y
        prim = lambda u: (u/(theta-u)).log()/(theta*theta)+1/(theta*(theta-u))
        J += B("3.56214")*a*a*(prim(d)-prim(x0))
        J -= B("3.56216")*a*a*(B(".000222")+eps+v(a*x)/a)/((theta-d)*(theta-d))
        A = B(3)/(8*tau)*(df+J/2)
        C = B(".000035")*tau*tau*(1+((d/a).log()+B(".000222")+eps+v(a*x))/2)
        base = lo-high-B("1.78108")*a*((B(".000222")+r(d*x)+v(a*x))/(theta-d)
                                      +(2*r(d*x)+v(d*x))/(level-b))
        old_fee = B("1.5")*v(a*x)/B(".70")+B("2.25")*a*x*(-x/5).exp()/B(".14")
        old_fee += 6*a*x*(x+1)*(-3*x/10).exp()/B(".70")
        old_fee += 3*a*x*x*(v(c*x)+(-x/2).exp())/B("1.40")+B("1e-8")+B("1e-17")
        active_fee = B(".306")*(-a*x).exp() if common_square else old_fee
        base -= active_fee
        if common_square:
            print("old cost minus new",l,(old_fee-active_fee).lo)
        assert base.lo>B(bare_floors[i]).hi and A.lo>B(A_floors[i]).hi and C.hi<B(B_ceilings[i]).lo
        print("independent rank bounds",l,base.lo,A.lo,C.hi)
        if l==155:
            continue
        t = theta/(1-eps-B(".000221635"))
        K = B(".600001")+pole*(t*x+B(105).log()/2)
        discounted = K-4*pole-B(".6575")
        err = 15*a*x/Y*(discounted*B(mass)*B("1e-6")*((t-B(".5"))*x).exp()
              +K*(64*((2*a-B(".5"))*x).exp()+(-x/2).exp()+((d-B(".5"))*x).exp()))
        err += 48*a*x*((3*x*x+30*x+50)*((t-1)*x).exp()+x/4*((t+b-1)*x).exp())/Y
        err += 40*a*x*x*(-x).exp()/Y
        assert err.hi<B(spectral_fees[i]).lo and (1+pole*t*x/discounted).hi<B("2.05").lo
        m = x if l==108 else B(l+h)/2
        values = []
        for j,p in enumerate((l,h)):
            L=B(p)
            ordinary=B(bare_floors[i])+B(A_floors[i])*(2*m-L)/(m*m)-B(B_ceilings[i])*L*L
            ordinary-=B(spectral_fees[i])*(-(B(".5")-t-B("2.05")/l)*(L-l)).exp()
            values.append((ordinary.lo,(ordinary-B(fees[p])).lo))
            if common_square:
                assert ordinary.lo>B(proposed[i][j]).hi
        print("printed inputs, ordinary and gap",l,values)
        assert min(y for _,y in values)>B(".00002943").hi
        if common_square:
            assert min(y for _,y in values)>B(".00010311").hi


def final_row(common_square=False):
    # Confirm the fixed envelope with the downstream printed coefficients.
    A=B("1.4785778")
    C=B("5.656884e-8")
    k=B("3.46875")/155
    def E(x):
        x=B(x)
        return B(".010728")*power(x/155,3)*(-k*(x-155)).exp()
    top=4/k
    assert (top*E(top)).hi<B("1.729").lo
    for x in (155,200):
        assert ((B("1.729")-A)/x+C*x*x).hi<B(".003515").lo
    slope=215*E(215)*(B(4)/215-k)
    intercept=215*E(215)-215*slope
    assert intercept.lo>A.hi
    assert (intercept+285*slope-285*E(285)).lo>B(".14").hi
    for x in (200,285):
        assert ((intercept-A)/x+slope+C*x*x).hi<B(".003557").lo
    assert E(285).hi<B(".003636").lo
    floor=B(".2021115979" if common_square else ".20211069")-B(".003636")-B("1.541e-8")
    assert floor.lo>B(".1984755779" if common_square else ".19847467").hi
    print("final ordinary and gap",floor.lo,(floor-B(".1982559726")).lo)


if __name__=="__main__":
    import sys
    common_square="--common-square" in sys.argv
    regular_rows(common_square)
    final_row(common_square)
