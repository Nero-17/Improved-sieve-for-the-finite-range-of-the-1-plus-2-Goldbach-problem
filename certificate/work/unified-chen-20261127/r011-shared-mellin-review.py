"""Independent enclosures for the two frozen switched Mellin estimates.

Only the interval arithmetic is imported. The inputs below are the printed
physical windows and the two pointwise Poisson bounds of the Selberg lemma.
"""
from importlib import import_module

arith = import_module("r005-center-ramp-check")
I, rho = arith.Bound, arith.rho
pi_below = I("3.14159")


def sqrt(x):
    return (I(x).log() / 2).exp()


def power_constant(u):
    p = (u / 3).exp()
    return ((1 + 3 / p) / (6 * (1 - 1 / sqrt(2)))
            + (1 + 1 / p) / (3 * (1 - 1 / sqrt(p))))


def column(u, start, end, extra, rise, fall, L):
    mass = ((end + extra) / start).log() + rise / (2 * u) + fall / (2 * end)
    slope = 2 / start
    curvature = 2 / (rise * u) + 2 / (fall * end) + 2 / (start * start)
    assert (mass * curvature - slope * slope).lo > 0
    powers = I(1) if u.lo > I("13.9").hi else I(7) / 6
    assert power_constant(u).hi < powers.lo
    base = (mass * (-u / 2).exp() / (1 - (-2 * u).exp())
            + (((end + extra + fall) / u).log() + rho(u / 2) + rho(end / 2)) / 2
            + (2 * L + I(105).log()) * (-u / 2).exp() / u
            + powers * (-u / 6).exp())
    return mass, slope, curvature, base


def pointwise(col, v, error):
    h, c, d, base = col
    q = arith.larger(h * v * v + c * c / h, d + c * c * v * v / d) / (2 * v)
    return base + q * error, q


def review(s, small_cap, large_cap, ratio_floor):
    L = I(s)
    a, b, c, eta = I(3) / 32, I(65) / 192, I(31) / 96, I(1) / 80
    mid = (1 - a) / 2
    end, span = (1 - a - c) * L, (b - c) * L
    M = column(a * L - eta, a * L, (1 - 2 * c) * L, 0, eta, 1, L)
    H = column(c * L, b * L, end, eta, span, span, L)
    K = column(mid * L, mid * L, end, eta, I(1) / 5, span, L)
    h, q = pointwise(H, I(".7"), I("7.322"))
    k, p = pointwise(K, I(1), I("1.326"))
    rr = I(19) * L / 80 - 4
    ell = I(".8").log() + (1 - a) * L / 4 + (I(105).log() + rr) / 2
    big_ell = I(105).log() + 2 * rr
    A = h + q * (ell + I("4.72").log())
    tilt = 9 / (2 * L)
    assert (A / q).lo > I(ratio_floor).hi > (2 / tilt).hi
    mass, slope, curvature, base = M
    J = (2 + (mass * curvature / (slope * slope)).log()) * slope / pi_below
    Q = base + J * (ell + I(".2") + (4 + curvature / slope).log()) + slope / pi_below
    low = I(".25457") * A * A * (Q / (1 - tilt)
                                  + tilt * J / ((1 - tilt) * (1 - tilt))) / 4
    x, y = a * L - eta, (1 - 2 * c) * L
    short = (y / x).log() + rho(x) + rho(y)
    x, y = c * L, mid * L + eta / 2 + I(".2")
    long = (y / x).log() + 3 * rho(x) + rho(y) - 2 * (b - c) / (3 * b)
    high = sqrt(short * long) * I(".25457") * (
        h + k + (q + p) * (big_ell + I("9.44").log())) / 4
    assert low.hi < I(small_cap).lo and high.hi < I(large_cap).lo
    print(s, "A/q", A.lo / q.hi, "J", J.hi, "Q", Q.hi, "T3", low.hi, "T1", high.hi)


def compare_low_columns(left, right, z, beta):
    """Compare the old and new frozen prices before any conductor sums."""
    l, r = I(left), I(right)
    b = (I(65)/192 if beta == "65/192" else I(beta))
    m = I(9)/(4*l)
    short_start, short_end = I(z)/r, 1-2*b
    ratios = []
    for fraction in ("0", ".4", ".75"):
        xi = short_start + I(fraction)*(short_end-short_start)
        u, A, top = b*l-I(".1"), b*l, (1-b-xi)*l+I(".1")
        mass = (top/A).log()+I(".05")/u+1/(2*top)
        slope = 2/A
        curve = 20/u+2*(top+1)/(top*top)+2/(A*A)
        err = (mass*(-u/2).exp()/(1-(-2*u).exp())
               +(((top+1)/u).log()+rho(u/2)+rho((top+1)/2))/2+(-u/6).exp())
        assert u.lo > I("13.9").hi and (mass*curve-slope*slope).lo > 0
        x, y = slope/mass, curve/slope
        def poisson(width, t):
            return 2*width/(width*width+t*t)
        v = I("1.25")
        p, q, u1, v1 = poisson(v,x),poisson(I(7),x),poisson(v,y),poisson(I(7),y)
        det = p*v1-q*u1
        pair_a = arith.larger(I(0),(mass*v1-q*slope/y)/det)
        pair_b = arith.larger(I(0),(p*slope/y-u1*mass)/det)
        pair = pair_a+pair_b
        old = (pair*pair*(2*m*(err/pair+I(".2")+pair_b*(I("8.5")/4).log()/pair
                               +I("4.72").log())).exp()/(1-2*m))
        width = arith.larger(v, sqrt(curve/mass))
        charge = arith.larger(mass*width*width+slope*slope/mass,
                              curve+width*width*slope*slope/curve)/(2*width)
        h = err+charge*(I(".2")+arith.larger(I(0),((width+I("1.5"))/4).log()))
        j = slope*(2+(mass*curve/(slope*slope)).log())/pi_below
        intercept = err+j*(I(".2")+(4+curve/slope).log())+slope/pi_below
        t = 3*m
        new = sqrt(charge*charge*charge*j/(1-t)*
                   (m*(3*h/charge+intercept/j+t/(1-t)+3*I("4.72").log())).exp())
        ratios.append(new/old)
    print(left,right,"new/old frequency weights",*[f"{v.hi:.10f}" for v in ratios])
    return ratios


if __name__ == "__main__":
    assert ((1 + 4 / sqrt(3)) / 13).hi < I(".25457").lo
    assert (I("4.72") * I("4.72")).lo > I("22.25").hi
    assert power_constant(I("8.4")).hi < (I(7) / 6).lo
    assert power_constant(I("13.9")).hi < 1
    review(90, "118.360898", ".692183", "41.5751")
    review(105, "144.774343", ".781225", "46.7421")
    for row in (("42.83","52","4.45",".35"),("52","60","5.19",".35"),
                ("60","68","5.89",".3525"),("68","73","6.5",".3525"),
                ("73","80","6.85",".3475"),("80","85","8","65/192"),
                ("85","90","8","65/192")):
        compare_low_columns(*row)
