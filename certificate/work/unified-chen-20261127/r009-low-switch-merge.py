"""Joint 80--90 switching test, using the directed R008 three-weight wheel."""
from fractions import Fraction as F
from functools import cache
from importlib import import_module

low = import_module("r008-low-inverse-wheel")
low.activate()
low.m.knots = {2**j for j in range(7, 17)}
m, s = low.m, low.both.s
from bounds import I, as_text, exp, log

b, Z, cap = F(65, 192), F(8), 2971
volume = m.volume(cap)
reciprocals = m.scalar(2, cap)
gap = m.lower(F(1, 2) + reciprocals[0] - reciprocals[5] - log(Z) - F(".26157"))
ordinary = {(80, 85): (F(".195592605"), F(".202399734")),
            (85, 90): (F(".201295474"), F(".202696071"))}
square = F(".000463870")

# Repeated thresholds are determined solely by the sum of the two box indices.
def by_index_sum(head, middle, edges, cutoffs):
    assert len(cutoffs) == 2*len(edges)-1
    return head, middle, edges, tuple(cutoffs[i+j] for i in range(len(edges))
                                     for j in range(i,len(edges)))


three = by_index_sum(13,640,(4000,24000,87557),(640,320,160,80,40))
four = by_index_sum(13,500,(2000,8000,32000,87557),(500,500,331,191,109,67,41))
two = (*by_index_sum(13,470,(7500,82000),(470,176,66)),470)
two_prefix = (*by_index_sum(13,600,(8000,80000),(450,168,63)),432)
four_original = by_index_sum(13,576,(2000,8000,32000,87557),(576,576,334,191,109,62,35))
five_original = by_index_sum(13,480,(1536,4608,13824,41472,87557),
                             (480,480,444,296,197,131,87,58,39))


@cache
def kernel_prices(left, right, point):
    left, right, point = map(F, (left, right, point))
    assert left <= point <= right
    assert left / 8 >= 2 + F(7, 2) * (1 - 2*b) / b
    assert 1 - 2*b - Z/right <= b and b*(b-F(1,8))*left > 2*b-F(1,8)
    external = s.three_prime_integral(point, b, Z, gap)
    joint = s.kernel["pair_error"](left, right, b*left, b*right, Z, gap)
    qmass = log(((1 - 2*b)*right + F(1, 5))/Z) + s.kernel["rho"]((1 - 2*b)*left + F(1, 5)) - gap
    x = (1 - 2*b - Z/right) / b
    collision = (log(1 + x)/(1 + x/2)/(4*b) + joint/qmass) / volume
    weights = []
    s.kernel["survival"] = lambda _: I(1)
    for j in range(6):
        marks = [I(int(i == j)) for i in range(6)]
        s.kernel["log_moments"] = lambda _, marks=marks: (marks[:3], marks[3:])
        fee, _ = s.kernel["spectral"](3, b, Z/right, base=left, threshold=point, exact_volume=volume)
        weights.append(fee)
    return external + joint, collision, weights


@cache
def coefficients(head, middle, last):
    principal, marks = s.switching_coefficients(head, middle, cap, last)
    spectrum = tuple(x*m.volume(head) for row in marks for x in row)
    return principal, m.scalar(cap, last)[5], spectrum


def charges(shape, left, right, point):
    principal, collision, spectrum = coefficients(*shape)
    main_price, collision_price, moment_prices = kernel_prices(left, right, point)
    main = principal * main_price
    assert m.upper(main*exp(F(right, 8*(cap-1)))) < F(1, 2)
    fee = sum((x*y for x,y in zip(spectrum, moment_prices)), I(0))
    return main, collision*collision_price, fee


def total(shape, left, right, point):
    return sum(charges(shape, left, right, point), I(0))


def alternating(entries, degree):
    return sum(((-1)**i * e for i,e in enumerate(entries[:degree+1])), I(0))


def positive(entries, degree):
    total = m.zero
    for e in entries[:degree+1]:
        total = m.add(total,e)
    return total


@cache
def boxed_coefficients(head, middle, edges, thresholds, sixth=0):
    """T_{ij} is the last allowed third prime for two outer factors."""
    assert edges[0] > middle >= max(thresholds) and min(thresholds) >= head
    assert len(thresholds) == len(edges)*(len(edges)+1)//2
    assert m.scalar(head,edges[-1])[1] < 2
    lower_edges = (middle, *edges[:-1])
    ranges = tuple(zip(lower_edges,edges))
    g = m.signed(head,middle,4)
    outer = [m.signed(lo,hi,2) for lo,hi in ranges]
    principal = alternating(g,4) - sum((row[1] for row in outer),I(0))*alternating(g,3)
    if sixth:
        assert head <= sixth <= middle
        prefix=m.signed(head,sixth,6)
        principal += prefix[6]-prefix[5]
    pairs = tuple((i,j) for i in range(len(edges)) for j in range(i,len(edges)))
    for (i,j), cut in zip(pairs,thresholds):
        pair = outer[i][2] if i==j else outer[i][1]*outer[j][1]
        principal += pair*alternating(m.signed(head,cut,2),2)
    spectra = []
    for weighted in (False,True):
        h = m.marked(head,middle,4,weighted)
        outer = [m.marked(lo,hi,2,weighted) for lo,hi in ranges]
        total = positive(h,4)
        if sixth:
            prefix=m.marked(head,sixth,6,weighted)
            total=m.add(total,m.add(prefix[5],prefix[6]))
        for row in outer: total=m.add(total,m.times(row[1],positive(h,3)))
        for (i,j),cut in zip(pairs,thresholds):
            pair = outer[i][2] if i==j else m.times(outer[i][1],outer[j][1])
            total = m.add(total, m.times(pair,positive(m.marked(head,cut,2,weighted),2)))
        total = m.times(m.head(head,weighted),total)
        spectra.extend(m.coeff(m.volume(head),(total[0]-1,total[1],total[2])))
    return principal*m.volume(head)/volume, m.scalar(cap,edges[-1])[5], tuple(spectra)


def boxed_charges(shape,left,right,point):
    principal, collision, spectrum = boxed_coefficients(*shape)
    main_price, collision_price, moment_prices = kernel_prices(left,right,point)
    main = principal*main_price
    assert m.upper(main*exp(F(right,8*(cap-1)))) < F(1,2)
    return main,collision*collision_price,sum((x*y for x,y in zip(spectrum,moment_prices)),I(0))


def margins(shape):
    results = []
    for (left, right), endpoints in ordinary.items():
        converted = tuple(total(shape, left, right, point) for point in (left, right))
        results.append(s.mixed(F(left), F(right), endpoints, converted, square))
    return results


def print_case(shape):
    fees = [total(shape, l, r, x) for l, r in ordinary for x in (l,r)]
    print(*shape, "switch", *(as_text(x, True, 10) for x in fees),
          "net", *(as_text(x, False, 10) for x in margins(shape)), flush=True)


@cache
def monotone_ramp():
    # Work with rational t to retain the exact R008 differential polynomial.
    l = F(80)
    t = b*l-F(1,10)
    right_q = (1-2*b)*l+F(1,5)
    q = log(right_q/Z)+s.kernel["rho"](right_q)-gap
    assert m.lower(log(right_q/Z)-gap)>1
    # 6/5 bounds the long reciprocal mass on the entire interval.
    assert m.upper(log((90-Z-t)/t)+2*s.kernel["rho"](t)) < F(6,5)
    gamma=t*exp(-t/2)/25
    coefficients=(1,1+1/l,1/(2*l),1/(6*l),1/(12*l),1/(4*l))
    poly=1+F(4,27)/t+sum(v*(k-1+((k-1)*(k-2)+abs(3-2*k)/t+2/t**2)/(k-F(1,2)))
                            for k,v in enumerate(coefficients,2))
    error=F(47,1000)*exp(-t/2)/t*poly
    k=3*l/2*(gamma/(3*t)+F(4,27)*gamma*gamma
             +error*(F(12,5)+gamma)+F(1,60)/t**2)
    return k*q,k


def verify_full(shape, ordinary_ends, improved, ordinary_midpoint=None):
    radial=import_module("r009-low-radial-moments")
    ratio, collision, _=boxed_coefficients(*shape)
    slope, k=monotone_ramp()
    x=(1-2*b-Z/90)/b
    new_collision=I(collision)*(log(1+x)/(1+x/2)/(4*b)+k)/volume
    def costs_at(point):
        old_main,old_collision,fee=boxed_charges(shape,80,90,point)
        if improved:
            upper=radial.integral(F(point),b,Z,gap)
            main=ratio*(I(F(upper.hi))+slope)
            coll=new_collision
        else:
            main,coll=old_main,old_collision
        assert m.upper(main*exp(F(90,8*(cap-1))))<F(1,2)
        return main,coll,fee
    left,right=costs_at(80),costs_at(90)
    principal,coll,spectral=(left[0],right[0]),left[1],(left[2],right[2])
    p0,p1=map(m.upper,principal)
    s0,s1=map(m.upper,spectral)
    # Both convexity tests are performed on upper endpoint chords.
    assert b*(b-F(8,25))*80 > 2*b-F(8,25)
    sharp=1-I(F(16,5))/(exp(F(16,5))-1)
    slow=1-I(F(5,4))/(exp(F(5,4))-1)
    assert s0>s1>0 and p1>p0
    assert m.lower((s0-s1)*sharp-(p1-p0)*slow)>0
    net=[I(F(o)-p-v-F(".000114052")-F("1e-12"))-coll
         for o,p,v in zip(ordinary_ends,(p0,p1),(s0,s1))]
    assert min(map(m.lower,net))>0
    print("improved" if improved else "R008 principal",shape[:3],
          "principal",*(as_text(x,True,12) for x in principal),
          "collision",as_text(coll,True,12),
          "nonprincipal",*(as_text(x,True,12) for x in spectral),
          "net",*(as_text(x,False,12) for x in net),flush=True)
    if ordinary_midpoint:
        point=sum(costs_at(85),I(0))
        margin=I(F(ordinary_midpoint)-F(".000114052")-F("1e-12"))-point
        print("85 switch",as_text(point,True,12),"net",as_text(margin,False,12))
    return net


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 4:
        print_case(tuple(map(int, sys.argv[1:])))
    else:
        for shape in ((13,151,35000),(17,251,70000)):
            print_case(shape)
        a12=(".1959840231",".2029291498")
        a14=(".1967810333",".2032660386")
        mid14=".2053902869" if "--midpoint" in sys.argv else None
        mid12=".2048646292" if "--midpoint" in sys.argv else None
        assert m.lower(verify_full(two,a14,True,mid14)[1])>F(".00026414008")
        assert m.lower(verify_full(two_prefix,a14,True,mid14)[1])>F(".00038126728")
        assert m.lower(verify_full(three,a14,True,mid14)[0])>F(".00015257885")
        assert m.lower(verify_full(four,a12,True,mid12)[0])>F(".00010010771")
        assert m.lower(verify_full(four_original,a14,False)[1])>F(".0000002782")
        assert m.lower(verify_full(five_original,a14,False)[1])>F(".0001066834")
