"""A fixed theta=.475 and fixed marked split 21/80 from log N=108 to 4600.

The proof only evaluates the distribution at two endpoint tangents and at
one global power-exponential maximum per summand.  All decimal operations
use the outward intervals of the frozen proof.
"""
from fractions import Fraction
from importlib import import_module

groups_source = import_module('r011-ordinary-three-groups')
rank = import_module('r011-ordinary-two-cells-independent')
B = groups_source.B
a, d, c, b = B(3)/32, B(21)/80, B(31)/96, B(65)/192
theta, Y = B('.475'), B('.7397')
first, seam, last = 108, 136, 300
eta = B('.0015')
eps0 = 2*(-a*first/2).exp()/(a*first)
k = 1-eps0-B('.000221635')
t = theta/k
alpha = B(50)/193
nu = theta-3*a
kappa = a*B('.0013').exp()/B(251).log()
base, head, loss = B('.1992602454'), B('1.5159575'), B('5.657751e-8')


def power(x, n):
    y = B(1)
    for _ in range(n):
        y *= x
    return y


def larger(x, y):
    return B(max(x.lo,y.lo), max(x.hi,y.hi))


def P(v):
    return (1+B('1.2762')/v)/v


def average(x,y,weight):
    return (1-weight)*x+weight*y


def harmonic(j, length):
    return (a*length).log()+B('.261498')+eps0-j


def kernel(x):
    ex, em = x.exp(), (-x).exp()
    return (ex+em)/2-1-x*x/2, (ex-em)/2-x


def basic_inputs():
    assert k.hi < B('.9987').lo and eps0.lo > B('.000222').hi
    assert (Y/k).lo > (Y/B('.9987')).hi
    assert (B('.600001')+alpha*B(105).log()/2-4*alpha-B('.6575')).hi < 0
    assert (t-d).lo > (2*a).hi and (t-d).hi < (3*a).lo
    # Check the printed two-cell inputs against the rank values and the
    # old physical .475 branch, with harmonic and square errors at 108.
    x0 = theta-3*a
    principal, deriv_int, deriv = rank.coefficients(Fraction(19,40))
    assert principal.lo > B('.4065696748').hi
    assert deriv_int.lo > B('.1006108822').hi
    lvl = B('.4838')
    hi = B('1.78108')*a/lvl*((c*(lvl-d)/(d*(lvl-c))).log()
          +(b*(b/c).log()+(b-lvl)*((lvl-c)/(lvl-b)).log())/(b-c))
    error = lambda v: B('.12')*v*(-v/2).exp()
    reciprocal = lambda v: 1/(v.exp()-1)
    top = a*first
    bare = principal-hi-B('1.78108')*a*((B('.000222')+error(d*first)+reciprocal(top))/(theta-d)
                             +(2*error(d*first)+reciprocal(d*first))/(lvl-b))-B('.306')*(-top).exp()
    tau = B(33)/40*(B(5)/16)*a/(B('.741')*(1-eps0))
    primitive = lambda v: (v/(theta-v)).log()/(theta*theta)+1/(theta*(theta-v))
    term = deriv_int+B('3.56214')*a*a*(primitive(d)-primitive(x0))
    term -= B('3.56216')*a*a*(B('.000222')+eps0+reciprocal(top)/a)/((theta-d)*(theta-d))
    gain = 3/(8*tau)*(deriv+term/2)
    damage = B('.000035')*tau*tau*(1+((d/a).log()+B('.000222')+eps0+reciprocal(top))/2)
    assert bare.lo > base.hi and gain.lo > head.hi and damage.hi < loss.lo
    print('ordinary inputs, lower/lower/upper', bare.lo, gain.lo, damage.hi)


def secondary(left):
    x = B(left)
    K = B('.600001')+alpha*(t*x+B(105).log()/2)
    z = 15*a*x/Y*K*(64*((2*a-B('.5'))*x).exp()+(-x/2).exp()+((d-B('.5'))*x).exp())
    z += 48*a*x/Y*((3*x*x+30*x+50)*((t-1)*x).exp()+x/4*((t+b-1)*x).exp())
    z += 40*a*x*x/Y*(-x).exp()
    assert (4/B(first)+eta+t+b-1).hi < 0 and (4/B(first)+eta+d-B('.5')).hi < 0
    return x*((x-first)*eta).exp()*z


def exponential_bound(value, anchor, elasticity, at, short, rate):
    """For Phi exp(-rate L) from its value and elasticity at anchor.

    Short range uses the tangent of log(Phi exp(-rate L)) as a function
    of L.  On the half-line use the tangent of log Phi in log L and
    maximize the resulting power times exp(-rate L).
    """
    anchor, at = B(anchor), B(at)
    if short:
        return value*(-rate*anchor+(elasticity/anchor-rate)*(at-anchor)).exp()
    return value*(elasticity*((elasticity/(rate*anchor)).log()-1)).exp()


def support(groups, left, at, decay=eta):
    short = (left == first)
    rate = B('.5')-t-decay
    constant = 15*a*alpha*t/Y*(-decay*first).exp()
    assert decay.hi <= eta.hi
    s, x = B(left), B(at)
    w, z = (t-d)*s/3, a*s
    # Harmonic tail of all physical last primes r>251.
    v = B(251).log()
    W = P(v)/v/251*(B('1.002')*(2-B(-1).exp()*(1-power(v/(v+1),2)))-B(232)/251)
    other = B('1.5')*(-w).exp()*P(w)*(P(w)+(-w).exp())*((-d*s/6).exp()+P(d*s/2))
    other += W*(-nu*s/2).exp()
    five, layer, pair = B(0), B(0), B(0)
    ac, ap, ar = (125,125,125) if short else (185,150,175)
    for index,(mass,weight,exp_mass,d0,d1,j0,j1) in enumerate(groups):
        def D(dd):
            u=t*s-dd
            return B('1.002')*(1+1/(u-4))/u+1/(2*z)
        def ell(dd):
            return (t-2*a)*s-dd-4
        den = ell(d1)
        assert den.lo > z.hi and harmonic(j1,first).lo > 0
        u=t*s-d1
        other += mass*((-u/2).exp()+((3*a-t)*s+d1).exp()*power(P(z),3)/6
                       +B(-4).exp()*P(den)*power(P(z),2)/4)
        for j,share in [(j0,1-weight),(j1,weight)]:
            h=harmonic(j,ac)
            val,der=kernel(h)
            five += constant*mass*s*average(D(d0),D(d1),weight)*share*exponential_bound(
                B(ac*ac)*val,ac,2+der/val,x,short,rate)
        if index == 0 or (not short and index == 1):
            # P(w)^2/ell is bounded by its left value times (s/L)^3.
            q = x if short else s
            layer += constant*exp_mass*power(s,3)*power(P(w),2)/(4*den)*3*(-rate*q-w*q/s).exp()
        else:
            for j,share in [(j0,1-weight),(j1,weight)]:
                h=harmonic(j,ap)
                pair += constant*mass*s/4*average(1/ell(d0),1/ell(d1),weight)*share*exponential_bound(
                    B(ap*ap)*h*h,ap,2+2/h,x,short,rate)
    polynomial = B(ar)*power(B(ar)-1/kappa,2)
    elasticity = 1+2*B(ar)/(B(ar)-1/kappa)
    tail = constant*W*kappa/2*(B('1.002')/nu*(1+1/(nu*s-4))+1/(2*a))
    tail *= exponential_bound(polynomial,ar,elasticity,x,short,rate)
    elementary = constant*power(s,3)*other*(-rate*(x if short else s)).exp()+B('.004')
    assert secondary(first).hi < B('.004').lo
    return [five,layer,pair,tail,elementary]


def principal_switch(L):
    x=B(L)
    z=a*x
    unit=((1/(a*(z.exp()-2))).exp()/power(1-1/((z-B(1)/80).exp()-2),2))
    eps=larger(2*(-z/2).exp()/z,B('.000222'))
    return B('1.78108')*a*unit*(B('.27629')*x-B('1.345'))/((1-eps)*(B(19)/80*x-B('1.465')))+B('1e-58')


def switch(L, freeze):
    x=B(L)
    if freeze == 105:
        return principal_switch(L)+B('.000332889')*(-B('.105')*(x-105)).exp()+B('.003930863')*(-B('.0114')*(x-105)).exp()
    if freeze == '90-pure':
        return principal_switch(L)+B('.004671')*(-B('.0141')*(x-90)).exp()+B('.005212')*(-B('.105')*(x-90)).exp()
    # Positive exponential upper envelope of the single-90 square root.
    high=B('.006764049')/((B('2.435').log()/2).exp())
    return (principal_switch(L)+B('.002331662')*(-B('.105')*(x-90)).exp()
            +high*(-B('.0095')*(x-90)).exp()+B('.7175')*high*(-B('.0695')*(x-90)).exp())


def conclusions(groups):
    for start,x,cap in ((first,first,'1.076'),(first,seam,'1.206'),(seam,seam,'1.214')):
        row=support(groups,start,x)
        total=sum(row,B(0))
        print('weighted distribution',start,x,*[v.hi for v in row],total.hi)
        assert total.hi < B(cap).lo
    # L times the slow switched exponential can have negative curvature below 2/r.
    assert (B('.27629')*B('1.465')-B('1.345')*B(19)/80).lo > 0
    for freeze,price,r in [(105,B('.003930863'),B('.0114')),(90,B('.006764049')/(B('2.435').log()/2).exp(),B('.0095')),
                           ('90-pure',B('.004671'),B('.0141'))]:
        at = 90 if freeze=='90-pure' else freeze
        bad=price*(-r*(first-at)).exp()*r*(2-r*first)
        print('curvature',freeze,bad.hi,(6*loss*first).lo)
        assert bad.hi < (6*loss*first).lo
        for x,cap in ((first,'1.076'),(120,'1.132'),(seam,'1.214'),(last,'1.214')):
            if x==120:
                assert (B('1.076')+B(x-first)/B(seam-first)*B('.130')).hi < B(cap).lo
            z=B(x)
            ordinary=base+head/z-loss*z*z-B(cap)*(-eta*(z-first)).exp()/z
            net=ordinary-switch(x,freeze)
            print('ordinary, switched, gap',freeze,x,ordinary.lo,switch(x,freeze).hi,net.lo)
            assert net.lo > B('.000447').hi
            if freeze=='90-pure':
                assert net.lo > B('.00079479').hi
        assert (head/B(last)-loss*last*last).hi < 0


def two_endpoints(groups):
    # A smaller exponential tilt gives a single price even at the first
    # endpoint. There is no internal check of the final ordinary-minus-switch gap.
    local_seam, decay, bound = 134, B('.0007'), B('1.157')
    for left,x in [(first,first),(first,local_seam),(local_seam,local_seam)]:
        mass=sum(support(groups,left,x,decay),B(0))
        print('two-point weighted certificate',left,x,mass.hi)
        assert mass.hi<bound.lo
    for x in (first,last):
        z=B(x)
        ordinary=base+head/z-loss*z*z-bound*(-decay*(z-first)).exp()/z
        gap=ordinary-switch(x,'90-pure')
        print('two-point ordinary and global gap',x,ordinary.lo,gap.lo)
        assert gap.lo>B('.0004378').hi


def fifth_cut_comparison():
    # The old 1/5 square and its normalization are separate from the proof
    # of the uniform 21/80 certificate.
    fifth=import_module('r010-ordinary-fifth-cut')
    pieces,tail,secondary,_=fifth.costs(108,108,'.475')
    low,_,other,restore=fifth.allowances(108,'.475')
    available=fifth.low_principal('.475')-low-other-restore-sum(pieces,fifth.B(0))-tail-secondary
    physical=B(available.lo,available.hi)
    x=B(18)
    square_root=(((1+B('1.435')*(-B('.06')*x).exp())/B('2.435')).log()/2).exp()
    original90=principal_switch(108)+B('.002331662')*(-B('.105')*x).exp()+B('.006764049')*(-B('.0095')*x).exp()*square_root
    for name,sw in [(105,switch(108,105)),('old 90',original90),('90-pure',switch(108,'90-pure'))]:
        print('1/5 high-square allowance at 108',name,(physical-sw).lo)


if __name__ == '__main__':
    basic_inputs()
    groups=groups_source.group_constants()
    conclusions(groups)
    two_endpoints(groups)
    fifth_cut_comparison()
