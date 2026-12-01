"""Rational endpoint for the classical comparison at L=280."""
from fractions import Fraction as Q
from math import factorial


def taylor(x, degree):
    return sum(x**i/factorial(i) for i in range(degree+1))


def switched(L, degree):
    t = L-90
    radial = Q('1.78108')*Q(3,32)*(Q('.27629')*L-Q('1.345'))
    radial /= (1-Q('.000222'))*(Q('.2375')*L-Q('1.465'))
    return (radial+Q('.000046382')+Q('.001193')*90/L/taylor(Q(3,64)*t,degree)
            + Q('.004671')/taylor(Q('.0141')*t,degree)+Q('.005212')/taylor(Q('.105')*t,degree))


def classical(L, degree=3, late=False):
    """R009 high ordinary bound at 108 with its positive correction set to zero."""
    L = Q(L)
    fee, rate = (Q('1.214'), Q('.0015')) if late else (Q('1.157'),Q('.0007'))
    assert not late or L>=136
    return Q('.1992602454')-fee/L/taylor(rate*(L-108),degree)-switched(L,degree)



if __name__ == '__main__':
    assert Q('.2375') * Q('1.345') < Q('.27629') * Q('1.465')
    bound = classical(280, 5, True)
    assert bound > Q('.00031064')
    print('Classical comparison at 280 exceeds 0.00031064.')
