"""One cutoff in the odd-prefix tail and the resulting ordinary margins."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from importlib import import_module
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
odd = import_module('r009-middle-majorant')
whole = import_module('r009-ordinary-integrated')
B = odd.B
a = B(3)/32


def cutoff_mass(power):
    y = 251
    d = B(y).log()
    power = B(power)
    assert sum((B(p).log() for p in odd.primes), B(0)).lo > 232
    return ((1+B('1.2762')/d)*(B('1.002')-B(232)/y+B('1.002')/power)
            /((power*d).exp()*d*d))


def prime_ratio(v):
    return (1+B('1.2762')/v)/v


def tail(l,h,theta):
    theta = B(theta)
    c = B(21)/80
    nu = theta-3*a
    kappa = a*B('.0013').exp()/B(251).log()
    assert (kappa*l).lo>1 and (nu*l-4).lo>0
    assert (2*(-a*108/2).exp()/(a*108)).hi<B('.0013').lo
    weight = 1-1/(kappa*h)
    nonprime = kappa/2*weight*weight
    nonprime *= B('1.002')/nu*(1+1/(nu*l-4))+1/(2*a)
    small_single = prime_ratio(a*l)*((a-nu)*l).exp()/2
    interpolated = (((prime_ratio(c*l)/prime_ratio(nu*l)).log()-(theta-c)*l)/6).exp()
    single = cutoff_mass('.5')*prime_ratio(nu*l)*interpolated/2
    return cutoff_mass(1)*(nonprime+small_single+(-nu*l/2).exp())+single


def small_groups(l,h,theta,high=False):
    """The retained eleven groups and the full character bill, before adding the large-r tail."""
    if high:
        k,Y=B('.9987'),B('.7397')
    else:
        k,Y=map(odd.point,odd.ordinary.publication.published(l,h,Q(3,32)))
    odd.ordinary.high.check_log_saving(k)
    t=B(theta)/k
    c=B(21)/80
    w=(t-c)*l/3
    width=a*l
    error=2*(-w/2).exp()/w
    harmonic_error=B('.000222') if high else 2*(-a*h/2).exp()/(a*h)
    B0,Bhalf,B2=[odd.upper_exp_harmonic(w,width,j,error) for j in (0,'.5',2)]
    parts=[B(0),B(0),B(0)]
    first=second=B(0)
    for mass,d,J in odd.masses():
        U=t*l-d
        ell=U-2*width-4
        assert (ell-width).lo>0
        S=(a*h).log()+B('.261498')+harmonic_error-J
        D=B('1.002')/U*(1+1/(U-4))+1/(2*width)
        linear=prime_ratio(w)
        factor=(d-w).exp()
        triples=factor*(linear*linear/2+linear*B2)+odd.minimum(B0*B0,factor*Bhalf*Bhalf)/2
        if not high:
            triples=odd.minimum(S*S/2,triples)
        root_single=((c-t)*l+d).exp()*prime_ratio(c*l)
        root_three=((3*a-t)*l+d).exp()*prime_ratio(width)*prime_ratio(width)*prime_ratio(width)/6
        small_tag=B(-4).exp()*prime_ratio(ell)*prime_ratio(width)*prime_ratio(width)/4
        parts[0]+=mass*(root_single+root_three+small_tag+(-U/2).exp())
        parts[1]+=mass*D*(odd.cosh(S)-1-S*S/2)
        parts[2]+=mass*triples/(2*ell)
        if high:
            assert S.lo>1
            first+=mass*D*(odd.sinh(S)-S)
            second+=mass*D*(odd.cosh(S)-1)
    K=B('.600001')+B(50)/193*(t*l+B(105).log()/2)
    scale=15*width/Y*(K-B(200)/193)*((t-B('.5'))*l).exp()
    secondary=15*width/Y*K*(64*((2*a-B('.5'))*l).exp()+(-B(l)/2).exp()+((c-B('.5'))*l).exp())
    secondary+=48*width/Y*((3*l*l+30*l+50)*((t-1)*l).exp()
                           +B(l)/4*((t+B(65)/192-1)*l).exp())
    secondary+=40*width*l/Y*B(-l).exp()
    return t,parts,scale,(parts[1],first,second),secondary


def finite():
    switched = [(B('.200909809'),B('.199733044')), (B('.199733044'),B('.198652111')),
                (B('.198652111'),B('.198111096'))]
    terms = [(108,120,'.475','.01397987916605','.01250427047666'),
             (120,140,'.477','.01213887976','.01026061190'),
             (140,155,'.477','.01031675127','.00919291726')]
    for (l,h,theta,wall0,wall1),sw in zip(terms,switched):
        t,parts,coeff,_,secondary=small_groups(l,h,theta)
        with redirect_stdout(StringIO()):
            base = whole.common_base(l,Q(theta))
        paid = tail(l,h,theta)
        decay=B('.5')-t-2/B(l)
        fee=coeff*(sum(parts,B(0))+paid)+secondary
        nets = [(base+B(w)-fee*(-decay*(x-l)).exp()-s).lo
                for x,w,s in zip((l,h),(wall0,wall1),sw)]
        print('new',l,h,'tail',paid.hi,'fee',fee.hi,'net',*nets)
        assert paid.hi<B('7e-6').lo
        assert min(nets)>B('.00032534').hi


def two_small_groups():
    l,h=108,120
    k,Y=map(odd.point,odd.ordinary.publication.published(l,h,Q(3,32)))
    t=B('.475')/k
    small=B(0)
    for mass,loss,harmonic in odd.masses()[:2]:
        S=(a*h).log()+B('.261498')+2*(-a*h/2).exp()/(a*h)-harmonic
        U=t*l-loss
        small+=mass*(B('1.002')/U*(1+1/(U-4))+1/(2*a*l))*(odd.cosh(S)-1)
    scale=(15*a*l/Y)*(B('.600001')+B(50)/193*(t*l+B(105).log()/2-4))*((t-B('.5'))*l).exp()
    with redirect_stdout(StringIO()):
        ceiling=whole.common_base(l,Q('.475'))+B('.01397987916605')-B('.200909809')
    print('uniform three-factor charge of groups 11,13 alone', (small*scale).lo,
          'available',ceiling.hi)
    assert (small*scale).lo>ceiling.hi


def high():
    l=155
    t,parts,scale,derivatives,secondary = small_groups(l,l,'.477',high=True)
    reserve = B('1.541e-8')
    assert (secondary+B('1e-13')+B('1e-18')).hi<reserve.lo
    paid = tail(l,4600,'.477')
    curvature=derivatives[2]-3*derivatives[1]+2*derivatives[0]
    slope=derivatives[1]-derivatives[0]
    assert curvature.hi<0
    cap=B('60.4e-6')
    constant=parts[0]+parts[1]+parts[2]+paid
    assert max(constant.hi,slope.hi)<cap.lo
    assert tail(l,l,'.477').hi<B('9e-6').lo
    assert (scale*(sum(parts,B(0))+tail(l,l,'.477'))+secondary).hi<B('.00895023891').lo
    assert (B('.741')*(-B('.000222')).exp()).lo>B('.740').hi
    deg=B(4)
    rate=B(l)*(B('.5')-t)
    maximum=(deg*(deg/rate).log()-deg+rate).exp()
    coefficient=l*scale*cap*maximum-B('1.35628518758')
    assert coefficient.lo>0 and rate.lo>3
    prices=[coefficient/j+B('.0000000067607090')*j*j+reserve for j in (155,320)]
    r=B(320)/l
    prices.append(scale*cap*r*r*r*(-rate*(r-1)).exp()+reserve)
    with redirect_stdout(StringIO()):
        base=whole.common_base(l,Q('.477'))
    net=base-B(max(p.hi for p in prices))-B('.198111096')
    print('new 155+', 'tail',paid.hi,'tail at 155',tail(l,l,'.477').hi,
          'group slope',slope.hi,'concavity test',curvature.hi,'total at start',constant.hi,
          'rate',rate.lo,'scale',scale.hi,'peak',maximum.hi,'residuals',*[p.hi for p in prices],
          'net',net.lo)
    assert max(p.hi for p in prices)<B('.0026231').lo
    assert net.lo>B('.00032534').hi
    rounded_rate=B('3.46875')
    rounded_peak=(deg*(deg/rounded_rate).log()-deg+rounded_rate).exp()
    rounded_coefficient=l*B('.010728')*rounded_peak-B('1.35628518758')
    assert rounded_coefficient.lo>0
    paper=[rounded_coefficient/x+B('.0000000067607090')*x*x+reserve for x in (155,320)]
    paper.append(B('.010728')*r*r*r*(-rounded_rate*(r-1)).exp()+reserve)
    print('rounded cubic residuals',*[p.hi for p in paper])
    assert max(p.hi for p in paper)<B('.002565').lo


if __name__=='__main__':
    print('mass bounds',cutoff_mass(1).hi,cutoff_mass('.5').hi)
    finite()
    two_small_groups()
    high()
