"""Seven 632 switching intervals, original ordinary (30), one exponential coordinate."""
from fractions import Fraction as Q
from importlib import import_module
from math import comb, factorial
import sys

audit = import_module("r011-switch-law-audit")
B = audit.B
small_refund = B("1e-12")


def integral_power(x, n):
    result = B(1)
    for _ in range(n):
        result *= x
    return result


def root_coefficients(m, common_product):
    if m <= 179 or not common_product:
        return audit.coeff(13,m,6,"principal",0)
    # Only (179,359] occurs. This is the ordinary repeated-pair formula.
    exact = audit.coeff(13,179,6,"principal",0)
    s,q,_ = audit.shifted(179,m)
    tail = [B(1),s,(s*s-q)/2]
    for j in range(3,7):
        pairs = comb(j,2)
        base = integral_power(s,j)-pairs*q*integral_power(s,j-2)
        extra = comb(pairs,2)*q*integral_power(s,j-3)/179
        tail.append((base+B(0,extra.hi))/factorial(j))
    return audit.multiply(exact,tail,6)


def main_coefficient(m,t,use_common_product):
    e = root_coefficients(m,use_common_product)
    def alternating(k):
        return sum(((-1)**i*e[i] for i in range(k+1)),B(0))
    s,v,_ = audit.shifted(m,t)
    assert audit.shifted(13,t)[0].hi < 2
    derivative = alternating(3)-alternating(2)*B(s.hi)
    assert derivative.lo > 0
    return alternating(6)-alternating(3)*B(s.lo)+alternating(2)*(B(s.lo)*B(s.lo)-B(v.lo))/2


def positive_coefficient(m,t,rate,mode):
    inner = audit.coeff(13,m,6,mode,rate)
    outer = audit.coeff(m,t,2,mode,rate)
    total = sum(inner,B(0))+outer[1]*sum(inner[:4],B(0))+outer[2]*sum(inner[:3],B(0))
    for p in (3,5,7,11,13):
        atom = audit.power(p,audit.rational(rate))
        if mode == "decaying":
            atom *= audit.root(B(2*p-3)/(p*(p-2)))
        total *= 1+atom
    return total-1


def interval_lower(oa,ob,sl,sr,l,r):
    assert oa.hi <= ob.lo
    min_cost = min((oa-sl).lo,(ob-sr).lo)
    if oa.hi == ob.lo or sr.hi < sl.lo:
        return B(min_cost)
    assert sr.lo > sl.hi
    h = audit.rational((r-l)/8)
    den = 1-(-h).exp()
    stationary = h*(sr-sl)/((ob-oa)*den)
    if stationary.lo > 1 and stationary.hi < h.exp().lo:
        return B(min(min_cost,(oa-sl-(sr-sl)/den+(ob-oa)*(1+stationary.log())/h).lo))
    assert stationary.hi <= 1 or stationary.lo >= h.exp().hi
    return B(min_cost)


def run(i,l,r,m,t,oa,ob,use_common_product,check_reference=False):
    source = audit.rows[i]
    z,beta,c = Q(source[2]),Q(source[3]),source[4]
    l,r = map(Q,(l,r))
    zq,bq = map(audit.rational,(z,beta))
    gap = Q((audit.harmonic(c)-zq.log()-B(".26157")).lo)
    if i == 5:
        audit.last_radial.gap = gap
        audit.last_radial.monotone_ramp.cache_clear()
        ramp,k = audit.last_radial.monotone_ramp()
    else:
        ramp = audit.radial.kernel["pair_error"](l,r,beta*l,beta*r,z,gap)
        qmass = audit.radial.log(((1-2*beta)*r+Q(1,5))/z)+audit.radial.kernel["rho"]((1-2*beta)*l+Q(1,5))-gap
        k = ramp/qmass
    x = (1-2*beta-z/r)/beta
    charge = audit.shifted(c,t)[2]*audit.enclosed(audit.radial.log(1+x)/(1+x/2)/(4*beta)+k)/audit.volume(c)
    ratio = main_coefficient(m,t,use_common_product)*audit.volume(13)/audit.volume(c)
    principal = [ratio*(B(audit.radial.base.first.radial.integral(v,beta,z,gap).hi)+audit.enclosed(ramp)) for v in (l,r)]
    allowed = max(v.hi for v in principal)*audit.rational(r/(z*(c-1))).exp().hi
    assert m <= c <= t and B(t).log().hi < (B(".158")*audit.rational(l)).lo and allowed < B(".5").lo
    assert l/8 >= 2+Q(7,2)*(1-2*beta)/beta and beta*(beta-Q(1,8))*l > 2*beta-Q(1,8)
    marks = [positive_coefficient(m,t,Q(9,2)/l,mode) for mode in ("flat","decaying")]
    spectral = audit.spectral(l,r,z,beta,m,t,t,(m,m,m),c,masses=marks,classical_power=True)
    left,right = [B((a+b+charge).hi) for a,b in zip(principal,spectral)]
    lower = interval_lower(oa,ob,left,right,l,r)-B(source[7])-small_refund
    if check_reference and i == 5 and l == 80:
        h = audit.rational((r-l)/8)
        assert ((right-left)*h/(h.exp()-1)-(ob-oa)).lo > B(".00120").hi
    if i == 5 and l == 85:
        assert left.hi < right.lo
    print(l,r,(m,t),"upper",left.hi,right.hi,"lower",lower.lo,flush=True)
    return lower.lo


if __name__ == "__main__":
    use_common_product = "--newton" not in sys.argv
    thresholds = (".00216866",".00541981",".00138669",".00795766",".00125938",".00033520",".00232")
    limits = (179,661,2213,2971,8000)
    results = []
    for i,entry in enumerate(audit.rows[:5]):
        l,r,z,b,c,a,e,_ = entry
        m = max(13,(c+4)//8)
        t = max(q for q in limits if 9*q*q <= c**3)
        results.append(run(i,l,r,m,t,B(a),B(e),use_common_product))
    left,right = map(B,audit.rows[5][5:7])
    middle = (left+right)/2
    assert middle.hi < B(".203318720842").lo < B(".203998156716").lo
    assert right.hi < B(".203998156716").lo
    results.append(run(5,80,85,179,32768,left,middle,use_common_product,check_reference=True))
    results.append(run(5,85,90,359,65536,right,right,use_common_product))
    assert all(v > B(w).hi for v,w in zip(results,thresholds))
    print("remote counts",[(n,audit.count(n).lo,audit.count(n).hi) for n in (8000,32768,65536)])
