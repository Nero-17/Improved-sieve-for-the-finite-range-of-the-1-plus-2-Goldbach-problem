"""One rational comparison for the R015 physical sieve above log N=90."""
from fractions import Fraction as Q
from functools import reduce
from importlib import import_module
from math import factorial
from math import gcd,lcm


def add(*polynomials):
    result = [Q(0)] * max(map(len, polynomials))
    for p in polynomials:
        for i, a in enumerate(p):
            result[i] += a
    return result


def mul(p, q):
    result = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return result


def times(p, c):
    return [a*Q(c) for a in p]


def power(p, n):
    return reduce(mul, [p]*n, [Q(1)])


def polynomial(margin='.0003', order=3, damping=4, center=450):
    # t=(L-90)/90. Each denominator is positive on this entire ray.
    L = [Q(90), Q(90)]
    def shift(c):
        return add(L, [-Q(c)])
    def taylor(rate):
        return [(90*Q(rate))**k/factorial(k) for k in range(order+1)]
    terms = [
        ([Q('.1990149')-Q('.000046382')-Q(margin)], [Q(1)]),
        (add([Q('1.53211')], times(power(L, 3), '-.00000002')),
         mul(L, add([Q(1)], power(times(L, Q(1, center)), damping)))),
        (times(add(times(shift(66), '1.157'), times(shift(108), '.69')), -1),
         mul(shift(66), add(L, times(mul(shift(90),shift(108)), '.0007')))),
        (times(add(times(L, '.27629'), [-Q('1.345')]), -Q('1.78108')*Q(3, 32)),
         times(add(times(L, '.2375'), [-Q('1.465')]), 1-Q('.000222'))),
        ([-90*Q('.001193')], mul(L,taylor(Q(3,64)))),
        ([-Q('.004671')], taylor('.0141')),
        ([-Q('.005212')], taylor('.105')),
    ]
    numerators = []
    for k,(num,_) in enumerate(terms):
        numerators.append(reduce(mul, [den for j,(_,den) in enumerate(terms) if k!=j], num))
    # Two denominators share L=90(1+t); remove its redundant positive factor.
    p = add(*numerators)
    q = []
    for c in p[:-1]:
        q.append(c-(q[-1] if q else 0))
    assert q[-1]==p[-1]
    return q


def primitive(p):
    while p and p[-1]==0:
        p.pop()
    if not p:
        return []
    den = lcm(*(Q(x).denominator for x in p))
    integers = [int(den*x) for x in p]
    divisor = gcd(*integers)
    return [Q(x//divisor) for x in integers]


def sturm(p):
    p = primitive(p)
    q = primitive([j*x for j,x in enumerate(p) if j])
    seq = [p,q]
    while q:
        r = p.copy()
        while len(r)>=len(q):
            c = r[-1]/q[-1]
            j = len(r)-len(q)
            for i,b in enumerate(q):
                r[i+j] -= c*b
            while r and r[-1]==0:
                r.pop()
        p,q = q,primitive([-x for x in r])
        if q:
            seq.append(q)
    signs = lambda terms: ''.join('+' if v>0 else '-' for v in terms if v)
    return signs([f[0] for f in seq]), signs([f[-1] for f in seq])


def budgets():
    common = import_module('nov30-high-one-range-probe')
    B = common.B
    _,_,_,_,_,_,bare,A,D,*_ = common.state(90,'.4838')
    bare_high = common.state(90,'.485645')[6]
    assert bare.lo > B('.1990149').hi
    assert (A*B('1.024')).lo > B('1.53211').hi
    assert (D*45/128).hi < B('.00000002').lo
    saving = bare_high-bare
    assert saving.lo > B('.00205567').hi
    for l,quoted in [(90,'.00908610'),(108,'.01217801')]:
        parts = common.certificate(l,94,94,True,90,'.485645',True,3)[2]
        total = sum(parts[1:], B(0))
        assert total.hi < B(quoted).lo
        cap = (B('1.157')+B('.69')*(l-108)/(B(l)-66))/l
        assert (cap+saving-total).lo>0
        print('L / distribution / square saving / joint cap',l,total.hi,saving.lo,cap.hi)


if __name__ == '__main__':
    budgets()
    p = polynomial()
    zero,infinity = sturm(p)
    changes = lambda s: sum(x!=y for x,y in zip(s,s[1:]))
    assert p[0]>0 and changes(zero)==changes(infinity)
    print('degree / signs at zero and infinity / variation counts',
          len(p)-1,zero,infinity,changes(zero),changes(infinity))
