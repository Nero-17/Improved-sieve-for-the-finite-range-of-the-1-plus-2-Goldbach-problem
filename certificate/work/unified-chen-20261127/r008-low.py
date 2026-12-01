"""Directed endpoint verification for the six ordinary weights on 42.83 <= log N <= 60."""

from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt, prod
from pathlib import Path
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "our-proof-chen-source" / "certificate"))
from bounds import I, SCALE, as_text, exp, log, log_interval


primes = tuple(p for p in range(3, 181, 2) if all(p % d for d in range(3, isqrt(p) + 1, 2)))
beta, speed, slope = Q(7, 20), Q(9, 20), Q(50, 193)
bands = [(2, 1), (1, 1), (Q(3, 4), Q(5, 8)), (Q(3, 4), Q(1, 3)),
         (Q(1, 2), Q(1, 5)), (Q(1, 2), Q(1, 10))]
stages = [
    ("42.83", "44.5", "4.28", 71, ".191429822", ".198644900"),
    ("44.5", "52", "4.45", 83, ".176908132", ".184467227"),
    ("52", "60", "5.19", 179, ".175293267", ".180109307"),
]


def polynomial_sum(values, degree):
    coefficients = [Q(1)] + [Q(0)] * degree
    for value in values:
        for j in range(degree, 0, -1):
            coefficients[j] += value * coefficients[j - 1]
    return sum(coefficients)


@cache
def coefficients(head, end, degree):
    whole = [p for p in primes if p <= head]
    part = [p for p in primes if head < p <= end]
    density = prod(Q(p - 2, p - 1) for p in whole)
    probability = [Q(1, p - 1) for p in part]
    assert sum(probability) < 1
    positive = [1 - 2 * g for g in probability]
    main = density * polynomial_sum([-g for g in probability], degree)
    fourier = 2**len(whole) * density
    mass = fourier * polynomial_sum(positive, degree)
    moment = mass * sum((log(p) for p in whole), I(0)) / 2
    for j, p in enumerate(part):
        moment += fourier * (1 - probability[j]) * log(p) * polynomial_sum(
            positive[:j] + positive[j + 1:], degree - 1)
    return main, mass, moment


def verify(stage):
    left, right, log_z = map(Q, stage[:3])
    cap = stage[3]
    switched = list(map(Q, stage[4:]))
    assert log(cap).hi < I(log_z).lo
    assert I(log_z).hi < log(next(p for p in (*primes, 181) if p > cap)).lo
    assert I(log_z).hi <= I(left / 10).lo and 12 * log_z > right
    assert exp(log_z).lo > I(72).hi
    cuts = [8 * cap, *(6**j * cap**2 for j in range(4))]
    assert log(cuts[-1]).hi + I(speed * (right - left)).hi < I(beta * right).lo
    rows = [(max(p for p in primes if p*p <= a*a*cap), max(p for p in primes if p <= b*cap))
            for a, b in bands]
    root_main, _, root_moment = coefficients(7, cap, 5)
    mean, mass, moment = zip(*(coefficients(h, t, 2) for h, t in rows))
    assert all(mean[i] < mean[i+1] and mass[i] > mass[i+1]
               and moment[i].lo > moment[i+1].hi for i in range(5))

    variation = [mean[i+1] - mean[i] for i in range(5)]
    density = prod(Q(p-2, p-1) for p in primes if p <= cap)
    restoration = 6*41*right*(1+right/(2*log_z))*exp(-left)/(4*density)
    assert restoration.hi < I(Q(1,10**12)).lo
    initial_mertens = Q(1, 2) + sum(Q(1, p) for p in primes if p <= cap)
    initial_mertens -= log_interval(log(cap)) + Q(".261497213")
    tail = Q(".002584") - sum(Q(1, p*(p-1)) for p in primes if 71 < p <= cap)
    constant = mean[0] * (tail - initial_mertens)
    for delta, t in zip(variation, cuts):
        constant += I(delta * Q("1.52")) / (I(t) * log(t))
        if (log(t) + speed * (right-left)).hi >= log(10**8).lo:
            constant += delta * Q(".000222")
    end_error = 2 * exp(-beta * left / 2) / (beta * left)
    if beta * right > Q("18.42"):
        other = Q(".12") * Q("18.42") * exp(-Q("18.42") / 2)
        end_error = max((end_error, other), key=lambda a: a.hi).upper()
    constant += mean[-1] * end_error
    all_q = log_interval(I(beta * right)/log(cap)) + tail - initial_mertens + end_error
    principal_cost = Q(3,5)*(1+mean[-1]*all_q/(2*density))
    assert principal_cost.hi < I(2).lo

    main_curvature = I(mean[-1] / left**2)
    log_curvature = I(0)
    for delta, t in zip(variation, cuts):
        top = log(t) + speed * (right-left)
        log_curvature += I(delta * speed**2) / (top * top)
    spectral_curvature = 6 * slope * (Q(1, 2) - beta)**2 * mass[-1] * exp(-(Q(1, 2) - beta)*right)
    curvature_room = log_curvature + spectral_curvature - main_curvature
    assert curvature_room.lo > 0
    ordinary = []
    for L in (left, right):
        moving = [log(t) + speed * (L-left) for t in cuts]
        logs = [log(cap), *moving, I(beta*L)]
        harmonic = constant + sum(m * log_interval(b/a) for m, a, b in zip(mean, logs, logs[1:]))
        def spectral(t, u, total, conductor):
            return t * (Q("1.002")*total + conductor*(I(1)/u + I(Q(3,2))/(u*u)))
        spectrum = spectral(exp(beta*L), I(beta*L), mass[-1], moment[-1])
        for j, t in enumerate(cuts):
            spectrum += spectral(t*exp(speed*(L-left)), moving[j],
                                 mass[j] - mass[j+1], moment[j] - moment[j+1])
        ordinary.append((root_main-harmonic/2)/density
                        - 6*exp(-L/2)*(2+slope*(root_moment+spectrum/2)/density))
    common_charge = Q(".00231022") + Q(1,10**12)
    net = [v - f - common_charge for v, f in zip(ordinary, switched)]
    if cap == 71:
        slab_net = min(net, key=lambda x: x.lo)
    elif cap == 83:
        slab_net = min(ordinary, key=lambda x: x.lo) - max(switched) - common_charge
    else:
        assert right - left == 8 and switched[1] > switched[0]
        t = 1 - exp(-1)
        max_bulge = I(1)/t - 1 + log_interval(t)
        assert max_bulge.hi < I(Q(1,8)).lo
        slab_net = min(net, key=lambda x: x.lo) - (switched[1] - switched[0])/8
        exact_chord = mixed_chord([I(Q(".1783704665")),I(Q(".1838716750"))],switched,Q(1)) - common_charge
        assert exact_chord.lo > I(Q(".00044084495")).hi
    assert slab_net.lo > I({71: ".00104946", 83: ".00202719", 179: ".00016497"}[cap]).hi
    fmt = lambda x: as_text(x, False, 10)
    print(cap, "curvature", fmt(curvature_room), "ordinary", *(fmt(v) for v in ordinary),
          "endpoint net", *(fmt(v) for v in net), "slab net", fmt(slab_net),
          "principal multiplier", as_text(principal_cost, True, 4))


middle_rows = [(2,3,11,410),(2,5,19,430),(2,7,81,652),(2,8,145,652),
               (2,11,255,652),(3,14,0,652),(3,6,31,430),(3,23,0,652),
               (4,8,52,430),(5,44,0,632),(7,72,0,432)]
middle_cases = [
    (60,68,"5.89",Q(".3525"),7,".1699461",".1714056",".00079319"),
    (68,73,"6.5",Q(".3525"),17,".1637046",".1707514",".00061460"),
    (73,80,"6.85",Q(".3475"),23,".17146826",".17966496",".00055605"),
    (80,85,"8",Q(65,192),17,".193626017",".201728803",".000456093"),
    (85,90,"8",Q(65,192),29,".200346113",".202007006",".000455929"),
]


def upward_six(x):
    offset = x*10**6 + Q(1,3)
    a = 1 + offset.lo//SCALE
    b = 1 + offset.hi//SCALE
    assert a == b, (x,a,b)
    return Q(b,10**6)


def closest_integer(x):
    x = x + Q(1,2)
    assert x.lo // SCALE == x.hi // SCALE
    return x.lo // SCALE


def two_block_coefficients(primes, row, arrays, volume):
    k,l,m,orders = row
    left = {key: arrays(primes[k:l],key) for key in ("g","h","x")}
    right = {key: arrays(primes[l:m],key) for key in ("g","h","x")}
    mu, mu2 = left["g"][0][1], right["g"][0][1]
    assert (mu + mu2).hi < I(3).lo
    main = mass = marked = I(0)
    for j, top in enumerate(orders):
        if j > m-l:
            break
        for i in range(min(top,l-k)+1):
            main += (-1)**(i+j) * left["g"][0][i] * right["g"][0][j]
            extra = 2*((mu if i<top else I(0)) +
                       (mu2 if j+1<len(orders) and i<=orders[j+1] else I(0))-1).positive()
            for key, factor in (("x",I(1)),("h",extra)):
                le, lt = left[key]
                re, rt = right[key]
                mass += factor * le[i] * re[j]
                marked += factor * (lt[i]*re[j]+le[i]*rt[j])
    head = volume(primes[:k])
    mass = 2**k * head * mass
    moment = 2**k * head * marked + mass * sum((log(p) for p in primes[:k]), I(0))/2
    return tuple(upward_six(x) for x in (head*main,mass,moment))


def mixed_chord(ordinary, switched, width):
    a,b = (Q(v.lo,SCALE) for v in ordinary)
    c,d = switched
    best = I(min(a-c,b-d))
    if d <= c or b <= a:
        return best
    t = 1 - exp(-width)
    ratio = I(width*(d-c)) / ((b-a)*t)
    if ratio.hi <= I(1).lo or ratio.lo >= exp(width).hi:
        return best
    assert ratio.lo > I(1).hi and ratio.hi < exp(width).lo
    interior = a - c - I(d-c)/t + (b-a)/width*(1+log_interval(ratio))
    return min((best,interior), key=lambda x:x.lo)


def verify_middle(case, library):
    left,right = map(Q,case[:2])
    Z,beta,head = Q(case[2]),case[3],case[4]
    switched = list(map(Q,case[5:7]))
    square = Q(case[7])
    nu = Q(15,32)
    base = library["base"]
    ps = tuple(p for p in base["primes"] if log(p).hi < I(Z).lo)
    cap = ps[-1]
    volume = base["V"](ps)
    arrays = library["ordinary"]["fixed"]["block_arrays"]
    lengths = I(Z/8) * base["root"](I(Z/8))
    rows = []
    for k,l,m,digits in middle_rows:
        u = min(len(ps),max(k,closest_integer(l*lengths)))
        v = min(len(ps),max(u,closest_integer(m*lengths))) if m else len(ps)
        rows.append((k,u,v,tuple(map(int,str(digits)))))
    data = {row:two_block_coefficients(ps,row,arrays,base["V"]) for row in rows}
    # Intersections of the lower envelope in its common, unscaled coordinate.
    means = {row:values[0] for row,values in data.items()}
    slopes = {row:(left+right)*values[1]/8+values[2] for row,values in data.items()}
    hull, starts = [], []
    for row in sorted(data,key=lambda row:(means[row],slopes[row])):
        while hull and slopes[hull[-1]] > slopes[row]:
            previous = hull[-1]
            crossing = (means[row]-means[previous])/(slopes[previous]-slopes[row])
            if crossing > starts[-1]:
                break
            hull.pop()
            starts.pop()
        if not hull:
            hull.append(row)
            starts.append(Q(0))
        elif slopes[hull[-1]] > slopes[row]:
            hull.append(row)
            starts.append(crossing)
    common = Q(193,300)*exp((left+right)/4-nu*(right-left)/2)
    cuts = [closest_integer(common*x) for x in starts[1:]]
    while cuts and cuts[0]<=cap:
        cuts.pop(0)
        hull.pop(0)
    while cuts and log(cuts[-1]).lo + I(nu*(right-left)).lo >= I(beta*right).hi:
        cuts.pop()
        hull.pop()
    assert cuts == sorted(set(cuts)) and cuts[0] > cap
    assert log(cuts[-1]).hi + I(nu*(right-left)).hi < I(beta*right).lo

    mean = [data[row][0] for row in hull]
    mass = [max(data[row][1] for row in hull[j:]) for j in range(len(hull))]
    moment = [max(data[row][2] for row in hull[j:]) for j in range(len(hull))]
    positive = {row:(mean[j],mass[j],I(moment[j])) for j,row in enumerate(hull)}
    assert max(mean) < Q(2)*volume
    all_q = log_interval(I(beta*right)/log(cap)) + Q(".002584") + Q(".000222")
    assert all_q.hi < I(Q("1.42")).lo
    for k,l,m,orders in hull:
        for j,inner in enumerate(orders):
            if j>m-l:
                break
            i = min(inner,l-k)
            factors = ps[:k]+ps[l-i:l]+ps[m-j:m]
            assert 1+len(factors) <= 13 and (log(prod(factors))+beta*right).hi < I(85).lo
    max_factors = next(j for j in range(len(ps)) if log(prod(ps[:j+1])).lo > I(right).hi)
    root_size = ps.index(head)+1
    assert root_size+5 <= 14 and log(prod(ps[:root_size])*cap**5).hi < I(85).lo
    restored = (6*(len(ps)+2)*right*(2+right/Z)*sum(comb(max_factors+1,j) for j in range(9))
                *exp(-left)/volume)
    assert restored.hi < I(Q(1,10**12)).lo
    moving = base["ordinary_moving"]
    moving.__globals__["ordlib"]["sieve_data"] = lambda h,c,d:library["ordinary_root"](h,c,d,ps)
    ordinary = moving(left,right,beta,cap,1,nu,(cuts[:],hull[:],(head,5)),
                      lambda row:positive[row],False)
    raw_drift = mean[-1]/left**2
    drift = I(raw_drift)
    for j,t in enumerate(cuts):
        top = log(t)+nu*(right-left)
        drift -= I((mean[j+1]-mean[j])*nu**2)/(top*top)
    drift -= 6*slope*(Q(1,2)-beta)**2*exp((beta-Q(1,2))*right)*mass[-1]
    assert drift.hi < 0
    replacement = I(raw_drift)*(right-left)**2/(16*volume)
    ordinary = [x+replacement for x in ordinary]
    net = mixed_chord(ordinary,switched,(right-left)/8)-square-Q(1,10**12)
    print(left,right,"rows",len(hull),"ordinary",*(as_text(x,False,12) for x in ordinary),
          "slab net",as_text(net,False,9))
    assert net.lo > I(Q(".00025")).hi


if __name__ == "__main__":
    for stage in stages:
        verify(stage)
    if "--middle" in sys.argv:
        old = runpy.run_path(str(Path(__file__).with_name("r007-review-low.py").resolve()))
        for case in middle_cases:
            verify_middle(case,old)
