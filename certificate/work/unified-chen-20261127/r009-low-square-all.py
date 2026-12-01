"""One square cutoff and the same four local primes on all six lower intervals."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod

B = import_module('r009-low-square-single').B
primes_83 = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83)


def verify_constants():
    pi = Q(3141593,10**6)
    euler = pi*pi/6*prod((1-Q(1,p*p) for p in primes_83))
    assert Q(85,84)*(euler-1) < Q('.00208')
    # For z < 114 the finite Euler upper bound is the smaller one.
    assert (B('.00208')*114*B(114).log()).hi < B('1.52').lo
    assert Q(3,2)*Q(114,113) < Q('1.52')
    L = B('42.83')
    square_spectrum = B(Q(675,8))*(B(Q(20,193))+
             (B('.6')+B(Q(25,193))*B(1155).log())/L+
             (3*L+30+50/L)*(-L/2).exp())
    wheel_error = B(Q(1215,4))*(-L/5).exp()
    restore = 6*((3*L*L+L)*(-7*L/10).exp()+
                 L/4*((-L/5).exp()+(-B('.542')*L).exp()))
    assert (square_spectrum+wheel_error+restore).hi < B(12).lo
    multiplier = B(Q(27,616))*(5+3*(-2*L/15).exp())
    assert multiplier.hi < B('.22').lo
    assert (L/5).exp().lo > B(114).hi
    assert B(1155).log().hi < (L/5).lo
    print('two exponential constants',(square_spectrum+wheel_error+restore).hi,multiplier.hi)


def price(left, log_z):
    L, Z = B(left), B(log_z)
    tail = B(min(B('.00208').hi, (B('1.52')/(Z.exp()*Z)).hi))
    # The ordinary table needs V(83) already; all other rows use the same published floor.
    volume = B(prod((Q(p-2,p-1) for p in primes_83 if p!=2))) if Z.hi < 5 else B('.70')/Z
    return (B(Q(9,64))*tail+B(12)*(-3*L/10).exp()+B('.22')*(-L/5).exp())/volume


def compare():
    # Old budgets rounded DOWN for the subtraction from the new budget.
    # The older proof already rounded the first-row payment to .002013248204.
    old = import_module('r009-low-square-single')
    rows = (('42.83','4.45','.35','.000365412505'),(52,'5.19','.35','.000149445054'),
            (60,'5.89','.3525','.000006131375'),(68,'6.5','.3525','.000415010917'),
            (73,'6.85','.3475','.001673996584'),(80,8,Q(65,192),'.000250753987'))
    for left, Z, beta, margin in rows:
        before = B('.002013248204') if left=='42.83' else old.price(left,Z,beta)
        current = price(left,Z)
        lower = B(margin)+before-current
        print(left,'one-cut price',current.hi,'available margin',lower.lo,flush=True)
        assert lower.lo > B('.0001').hi
    # Direct comparison in the row where the old and new squared budgets matter most.
    lo = B('.171888021776')-B('.170917055400')
    hi = B('.173117240057')-B('.171546182371')
    assert (hi-lo).lo>0
    assert ((B('.173117240057')-B('.171888021776'))-
            (B('.171546182371')-B('.170917055400'))/(1-(-B(1)).exp())).lo>0
    new = lo-price(60,'5.89')-B('1e-12')
    assert new.lo>B('.00011313').hi
    print('60--68 simplified ordinary and published switch',new.lo)


if __name__=='__main__':
    verify_constants()
    compare()
