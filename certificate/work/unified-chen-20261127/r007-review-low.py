"""Directed endpoint comparisons for the lower-range double-block sieve."""
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise
from math import comb, isqrt, prod
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
ordinary = runpy.run_path(str(here/"r006-low-twoblock.py"))
base = ordinary["R"]
two_blocks = runpy.run_path(str(here/"r006-low-switched-two.py"))["data"]
outer = runpy.run_path(str(here/"r006-outer-polynomial.py"))["outer"]
I, exp, log, fmt = (base[k] for k in ("I", "exp", "log", "as_text"))
scale = base["scale"]


@cache
def prime_sums(limit):
    small = isqrt(limit)
    quotients = list(range(1, small+1))+sorted({
        limit//j for j in range(1, small+1) if limit//j > small
    })
    counts = {v:v-1 for v in quotients}
    sums = {v:v*(v+1)//2-1 for v in quotients}
    for p in range(2, small+1):
        if counts[p] == counts[p-1]:
            continue
        for v in reversed(quotients):
            if v < p*p:
                break
            counts[v] -= counts[v//p]-counts[p-1]
            sums[v] -= p*(sums[v//p]-sums[p-1])
    return counts[limit], sums[limit]


@cache
def prime_boxes(start, end):
    edges = [start]
    while edges[-1] < end:
        edges.append(min(end, 7*edges[-1]//5))
    boxes = []
    for left, right in pairwise(edges):
        n0, m0 = prime_sums(left)
        n1, m1 = prime_sums(right)
        n = n1-n0
        if n:
            mean = Q(m1-m0, n)
            boxes.append((left, right, n, mean, n*(right-mean)/(right-left),
                          n*(mean-left)/(right-left)))
    return boxes


@cache
def ordinary_row(shape, sieve_primes):
    return ordinary["abc"](shape, sieve_primes)


@cache
def ordinary_root(head, cutoff, degree, sieve_primes):
    assert cutoff == sieve_primes[-1]
    count = sieve_primes.index(head)+1
    symmetric = ordinary["fixed"]["block_arrays"](sieve_primes[count:],"g")[0]
    principal = base["V"](sieve_primes[:count])*sum(
        (-1)**j*symmetric[j] for j in range(degree+1)
    )
    _, mass, moment = ordinary_row((count, len(sieve_primes), len(sieve_primes),
                                    (degree,)), sieve_primes)
    return Q(principal.lo, scale), mass, moment


def ordinary_limits(lo, hi, first, head, thresholds, beta, sieve_primes,
                    selected=None, speed=Q(".488")):
    moving = base["ordinary_moving"]
    moving.__globals__["monotone_majorant"] = True
    moving.__globals__["ordlib"]["sieve_data"] = (
        lambda h, c, d:ordinary_root(h,c,d,sieve_primes))
    rows = []
    templates = ordinary["template"]["source"]
    source = templates[2][first:]
    if selected is not None:
        combined = templates[2]+templates[3]
        source = [combined[i] for i in selected]
    for k, l, m, digits in source:
        m = min(m, len(sieve_primes)) if m else len(sieve_primes)
        rows.append((k, min(l,m), m, tuple(map(int,str(digits)))))
    assert len(thresholds)+1 == len(rows)
    volume = base["V"](sieve_primes)
    mass_bound = Q("1.85") if hi<=90 else Q("2.2")
    assert max(ordinary_row(row,sieve_primes)[0] for row in rows) < mass_bound*volume
    for k,l,m,orders in rows:
        for j,inner in enumerate(orders):
            if j > m-l:
                continue
            i = min(inner,l-k)
            primes = sieve_primes[:k]+sieve_primes[l-i:l]+sieve_primes[m-j:m]
            assert 1+len(primes)<=(13 if hi<=90 else 15 if hi<=95 else 17)
            assert (log(prod(primes))+beta*hi).hi < I(77 if hi<=90 else 90 if hi<=95 else 110).lo
    return moving(lo, hi, beta, sieve_primes[-1], 1, speed,
                  (thresholds, rows, (head,5)),
                  lambda row:ordinary_row(row,sieve_primes), True)


def improved_long_spectrum(lo, hi, length, Z, beta, moments, head_volume, volume):
    kernel = base["old"]
    alpha = Q(9,8)
    A, B = beta*lo, (1-beta-Z/hi)*lo+Q(".1")
    u = A-Q(".1")
    H = log(B/A)+Q(".05")/u+1/(2*B)
    C = 2/A
    D = 2/(Q(".1")*u)+2*(B+1)/B**2+2/A**2
    d = max(Q((I(C*C)/H+H*alpha**2).hi,scale),
            D+C*C*alpha**2/D)/(2*alpha)
    c = (Q(".64")*d+H*exp(-u/2)/(1-exp(-2*u))+
         (log((B+1)/u)+kernel["rho"](u/2)+kernel["rho"]((B+1)/2))/2+Q(".22"))
    end = 1-2*beta
    qmass = log(end/(Z/hi))+kernel["rho"](Z*lo/hi)+kernel["rho"](end*lo)
    coeff = [Q(".255")*c*c+Q("1.022")*c*d+Q("1.15")*d*d,
             2*d*(Q(".255")*c+Q(".511")*d), Q(".255")*d*d]
    value = sum(
        factor*sum(x*y for x,y in zip(coeff,row))
        for factor,row in zip((I(1),exp(end*length/2)/base["root"](I(2))),moments)
    )
    return Q(3,2)*length*exp(-length/2)*head_volume/volume*base["root"](qmass)*value


def verify_poisson_constant():
    sigma = Q(13,8)
    def power(n):
        root = base["root"]
        return I(1)/(n*root(root(root(I(n**5)))))
    top = sum(power(n)*log(n) for n in range(1,5))
    top += 4*power(4)*(log(4)/(sigma-1)+1/(sigma-1)**2)
    bottom = sum(power(n) for n in range(1,5))+5*power(5)/(sigma-1)
    assert (2*top/bottom+1/(3*sigma**2)-log(Q("6.28318"))).hi < I(Q(".64")).lo


def switched_limits(lo, hi, head, middle, end, Z, beta, sieve_primes,
                    degree, factors, improved=False):
    # The R006 proof uses only the first two prime moments beyond cap.
    cap = sieve_primes[-1]
    ratio, moments = two_blocks(dict(base, tail_boxes=prime_boxes), head, middle,
                               cap, end)
    kernel = base["old"]
    kernel["log_moments"] = moments
    kernel["survival"] = lambda _:base["V"]([p for p in sieve_primes if p<=head])
    volume = base["V"](sieve_primes)
    discrepancy = Q((Q(1,2)+sum(Q(1,p) for p in sieve_primes)-log(Z)
                      -Q(".26157")).lo,scale)
    pair_error = kernel["pair_error"](lo, hi, beta*lo, beta*hi, Z, discrepancy)
    qmass = log((hi-2*beta*hi+Q(".2"))/Z)+kernel["rho"]((1-2*beta)*lo+Q(".2"))
    qmass -= discrepancy
    upper_excess = sum(
        left/(a*(a-1))+right/(b*(b-1))
        for a,b,_,_,left,right in prime_boxes(cap,end)
    )
    x = (1-2*beta-Z/hi)/beta
    correction = upper_excess*(log(1+x)/(1+x/2)/(4*beta)+pair_error/qmass)/volume
    assert lo/8 >= 2+Q(7,2)*(1-2*beta)/beta and (1-2*beta)/beta<=1
    assert 1-2*beta-Z/hi <= beta and beta*(beta-Q(1,8))*lo > 2*beta-Q(1,8)
    out = []
    for length in (lo,hi):
        principal = (outer(length,beta,Z,cap,degree)+pair_error)*ratio
        assert (principal*exp(hi/(Z*(cap-1)))).hi < I(Q(1,2)).lo
        if improved:
            head_volume = base["V"]([p for p in sieve_primes if p<=head])
            spectrum = improved_long_spectrum(lo,hi,length,Z,beta,moments(),
                                              head_volume,volume)
        else:
            spectrum, _ = kernel["spectral"](head,beta,Z/hi,base=lo,
                                            threshold=length,exact_volume=volume,
                                            factors=factors)
        out.append((principal+correction,spectrum))
    return out


def verify():
    cases = [
        (80,85,3,13,[12330,66156,286072,738684,2100420,9109760,35552940,
                     162256890,785777808,3606730286,14466869348,55038242784],
         (13,151,35000),Q(8),Q(65,192)),
        (85,90,1,19,[6520,24912,141260,756836,3274922,8452256,24040168,
                     104111514,406388636,1854432012,8982346422,41218940672,
                     165339100444,628188977062],(17,251,70000),Q(8),Q(65,192)),
        (90,95,0,23,[10544,42756,187000,969286,4956858,23931636,74984924,
                     276137460,1194313098,4662585540,21273769352,103061476046,
                     472833800342,1896719463660,7197934639356],
         (17,467,145000),Q("8.4"),Q(".345")),
    ]
    for left,right,first,head,cuts,switched,Z,beta in cases:
        lo, hi = Q(left), Q(right)
        sieve_primes = tuple(p for p in base["primes"] if log(p).hi < I(Z).lo)
        cap = sieve_primes[-1]
        next_prime = next(p for p in base["primes"] if p>cap)
        assert log(cap).hi < I(Z).lo and I(Z).hi < log(next_prime).lo
        volume = base["V"](sieve_primes)
        hits = hi.numerator*100//109
        restore = (6*(len(sieve_primes)+2)*hi*13*sum(comb(hits,j) for j in range(9))
                   *Q(exp(-lo/2).hi,scale)**2/volume)
        assert restore < Q("1e-12")
        lower = ordinary_limits(lo,hi,first,head,cuts,beta,sieve_primes)
        degree, factors = (9, (Q(".4"),Q(".75"))) if hi<=90 else (13, ())
        upper = switched_limits(lo,hi,*switched,Z,beta,sieve_primes,degree,factors)
        squares = base["square"](lo,hi,Z,cap)
        total = [a+b for a,b in upper]
        if left==80:
            slope = Q(hi-lo,8)
            chord = (I(Q(total[1].hi-total[0].hi,scale))*slope**2
                     /(8*(1-exp(-slope))))
            margin = min(Q(v.lo-c.hi,scale) for v,c in zip(lower,total))
            margin -= Q(chord.hi,scale)
        else:
            margin = Q(min(v.lo for v in lower)-max(c.hi for c in total),scale)
        margin -= Q(squares.hi,scale)+Q("1e-12")
        print(left, right, "ordinary", *(fmt(x,False,9) for x in lower),
              "switched", [(fmt(a,True,9),fmt(b,True,9)) for a,b in upper],
              "square",fmt(squares,True,9),"net",fmt(I(margin),False,9))
        required = {80:".00122",85:".00222",90:".00068388"}
        assert margin > Q(required[left])


def verify_last():
    verify_poisson_constant()
    Z, beta = Q("8.75"), Q(".345")
    lo, mid, hi = Q(95), Q("97.5"), Q(100)
    sieve_primes = tuple(p for p in base["primes"] if log(p).hi < I(Z).lo)
    next_prime = next(p for p in base["primes"] if p>sieve_primes[-1])
    assert log(sieve_primes[-1]).hi < I(Z).lo and I(Z).hi < log(next_prime).lo
    selected = [16,17,0,18,1,19,2,20,3,21,4,22,5,6,24,7,25,8,26,9,27,
                10,28,11,29,12,30,13,31,14,15]
    cuts = [7218,26686,61818,78870,198744,428452,1028758,2115476,5168124,
            9815662,24165226,55221532,178549722,417040498,1095326562,
            2014137400,4015611700,10534676414,22400611108,36267539282,
            74403269348,194415305204,418311304474,915873166928,2074841998238,
            4318769081740,9063564445928,20026897967188,37452585398830,82761547751378]
    O = ordinary_limits(lo,hi,0,37,cuts,beta,sieve_primes,selected,Q(".489"))
    middle = (O[0]+O[1])/2
    squares = base["square"](lo,hi,Z,sieve_primes[-1])
    restore = (6*(len(sieve_primes)+2)*hi*13*sum(comb(92,j) for j in range(9))
               *Q(exp(-lo/2).hi,scale)**2/base["V"](sieve_primes))
    assert restore < Q("1e-12")
    for a,b,values,shape in [
        (lo,mid,[O[0],middle],(19,503,280000)),
        (mid,hi,[middle,O[1]],(19,751,360000)),
    ]:
        upper = switched_limits(a,b,*shape,Z,beta,sieve_primes,13,(),True)
        total = [m+r for m,r in upper]
        if a==lo:
            margin = Q(min(v.lo for v in values)-max(v.hi for v in total),scale)
        else:
            delta = (b-a)/8
            chord = (I(Q(total[1].hi-total[0].hi,scale))*delta**2/
                     (8*(1-exp(-delta))))
            margin = min(Q(v.lo-t.hi,scale) for v,t in zip(values,total))
            margin -= Q(chord.hi,scale)
        margin -= Q(squares.hi,scale)+Q("1e-12")
        print(a,b,"ordinary",*(fmt(v,False,9) for v in values),
              "switched",[(fmt(m,True,9),fmt(r,True,9)) for m,r in upper],
              "square",fmt(squares,True,9),"net",fmt(I(margin),False,9))
        assert margin > (Q(".00026") if a==lo else Q(".000007"))


if __name__ == "__main__":
    verify()
    verify_last()
