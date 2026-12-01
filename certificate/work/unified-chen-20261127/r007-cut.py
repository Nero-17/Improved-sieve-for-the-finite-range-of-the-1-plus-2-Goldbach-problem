"""Scalar checks for the one-family switched main term, including all window ramps."""
from importlib import import_module

center = import_module("r007-center")
Bound = center.Bound
power = center.power
published_bounds = center.positive_negative


def full_boundary(a, b):
    end = 1-2*b
    midpoint, radius = (a+end)/2, (end-a)/2
    constant = 1-midpoint-b
    first, second = (end/a).log(), ((1-a)/(1-end)).log()
    total = first+second
    value = (constant/b).log()*total
    for j in range(1, 13):
        moment = 2*power(radius, j)/j if j % 2 else Bound(0)
        first = moment-midpoint*first
        second = (1-midpoint)*second-moment
        value -= (first+second)/(j*power(constant, j))
    ratio = radius/constant
    return (value+total*power(ratio, 13)/(13*(1-ratio)))/2


def slope_lower(a, b):
    end = Bound(".98")-2*b
    value = Bound(0)
    for j in range(16):
        x = a+(end-a)*j/16
        x1 = a+(end-a)*(j+1)/16
        w = 1-x
        value += (w/(w-b)-((w-b)/b).log())/(w*w)*(x1/x).log()/2
    return value


def main_bound(left, right, level, ramp, edges=None):
    L0, L1, theta = map(Bound, (left, right, level))
    alpha, beta = (Bound(3)/32, Bound(65)/192) if edges is None else edges
    a, b = alpha-Bound(ramp)/L0, beta-Bound(ramp)/L0
    assert (alpha+3*beta).lo>1 and (a+2*b).hi<Bound(".98").lo
    assert (1-a).hi<(3*b).lo
    slope = slope_lower(a,b)
    expectation = sum((Bound(6)/(j*(j+2)*(j+3)) for j in range(1,17)),Bound(0))
    clipped = Bound(5)/6-Bound("1.5")*(-L0/25).exp()+Bound(2)/3*(-3*L0/50).exp()
    continuous = (full_boundary(a,b)*(1-expectation/L1)
                  -(1-expectation/L0)*slope*clipped/L1)
    ha = sum(published_bounds(a*L0),Bound(0))
    hb = sum(published_bounds(b*L0),Bound(0))
    first = ((1-2*b)/a).log()+ha
    second = ((1-a)/(2*b)).log()+hb
    error = (ha*((1-a-b)/b).log()/(1-a) + hb*first/b
             + (Bound("1.5")+2/L0)*2*L0*L0*b*(-b*L0/2).exp()/25*first*second)/2
    z = (alpha*L0).exp()
    local = (1/(alpha*(z-2))).exp()*(1+1/((a*L0).exp()-2))
    product = (published_bounds(alpha*L0)[0]+published_bounds(Bound(".158")*L0)[1]).exp()
    diagonal = 3*L0/(8*((b*L0).exp()-1))
    if (3*b).lo<=1:
        diagonal *=3
    normalized = 2*Bound("1.78108")*alpha/theta*product*local*(continuous+error+diagonal)
    return slope, continuous, error, normalized


if __name__ == "__main__":
    for t in (".399", ".44", ".45"):
        for low,high in ((120,120),(120,130),(120,140)):
            for ramp in ("0",".0125"):
                v,c,e,answer = main_bound(low,high,t,ramp)
                print(t,low,high,ramp,
                      "slope>", v.lo, "continuous<", c.hi, "prime errors<", e.hi,
                      "total<", answer.hi)
        Z=Bound(t)*120/3
        rs=2*(-Z/2).exp()/Z
        print("fresh cutoff at 120", t, "scale>", (1-rs-Bound(".000221635")).lo,
              "product>",(Bound(".741")*(1-rs)).lo)
