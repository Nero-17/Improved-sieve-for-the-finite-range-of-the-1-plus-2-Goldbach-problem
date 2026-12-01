"""All complementary squares on the upper five low ranges, with a single split."""
from fractions import Fraction as Q
from importlib import import_module

B=import_module('r008-long-two-switch').B


def price(l,zlog,beta):
    s,z,b=B(l),B(zlog),B(beta)
    assert z.exp().lo>114 and s.lo>=52 and b.lo>B('.25').hi
    assert (s/10).exp().lo>105
    # Common head at 3,5,7; normalization by (N/6)V_N(z).
    main=B('1.52')*B(Q(5,16))/(B('1.40')*z.exp())
    remainder=B('.6')+B(Q(50,193))*(s+B(105).log())/2+(3*s*s+30*s+50)*(-s/2).exp()
    spectral=15*8*B(Q(5,16))*z/(B('.70')*s)*(-s/4).exp()*remainder
    large=B(Q(9,8))*z/B('.70')*(4*(-s/4).exp()+(-b*s).exp()/b)
    # Restore the small bases with a square mark; allow n a proper power, n<=w, or m=1.
    restore=6*z/B('.70')*(3*s*s*(-s).exp()+s/4*((-s/2).exp()+(-B('.842')*s).exp())+s*(-s).exp())
    return main+spectral+large+restore


if __name__=='__main__':
    for l,z,b in ((52,'5.19','.35'),(60,'5.89','.3525'),(68,'6.5','.3525'),
                  (73,'6.85','.3475'),(80,'8',Q(65,192)),(85,'8',Q(65,192))):
        print(l,float(price(l,z,b).hi))
