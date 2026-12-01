"""R006 point audits. Normalization is X V_N(z), with X=N/6."""
from fractions import Fraction as Q
from importlib import import_module
import sys

# The imported checker initializes its command-line endpoints on import.
arguments=sys.argv[1:]
sys.argv=[sys.argv[0]]
sieve=import_module('r005-smooth-directed')
center=import_module('r005-center-ramp-check')
unlabelled_grid=sieve.smooth

def finite_center(L,a,sw):
    D=center.Bound
    b,o=map(D,('.305','.481'))
    a,sw,L=map(D,(a,sw,str(L)))
    is_a=a.lo==D('.0925').lo
    positive=D('.96139546' if is_a else '.97417191')+D('.26106')
    endpoint=D('.38935166' if is_a else '.39964572')
    continuous=D('.00837728' if is_a else '.00863550')
    avg=D(79)/105
    gain=2*D('1.78107')*a/sw*(avg*endpoint+(1-avg/L)*positive*(D(5)/6-D('1.5')*(-D('.04')*L).exp()))
    finite=center.finite(a,b,o,sw,L)[-1]
    return (continuous+gain/L-finite).lo,finite.hi,gain.lo

def audit(L,a,mesh,labelled=False,right=None,level=Q('.481')):
    I=sieve.I
    sieve.left=Q(L)
    sieve.right=Q(right) if right is not None else sieve.left
    sieve.mesh=mesh
    a=Q(a);b=Q('.305');level=Q(level)
    z=a*L;rho=I('.12')*z*sieve.exp(-z/2)
    j0=sieve.low(1-rho-I('1.531')/(251*sieve.log(251)))
    sieve.smooth=(import_module('r006-labelled-grid').make_grid(j0,sieve.low(I('.74')*(1-rho)),mesh,
                                                              parity_base=labelled=='parity')
                  if labelled else unlabelled_grid)
    sieve.first_prime_cost.cache_clear()
    price=sieve.evaluate(a,b,level,first=True,label_mean=True,coupled='full' if right else False)
    h=level*L/j0
    normal=I(6*z*Q(5,2))/(I('.74')*(1-rho))*sieve.exp(h-Q(L,2))
    common=I('.600001')+Q(50,193)*(h+sieve.log(105)/2)
    # Restore the H^(2/3) tail, uncompared empty terms and deleted prime-power chains.
    extra=normal*common*(64*sieve.exp(-h/3)+sieve.exp(-h)+sieve.exp(b*L-h))
    deleted=I(48*z)/(I('.74')*(1-rho))*((3*L*L+30*L+50)*sieve.exp(h-L)
                                      +Q(L,4)*sieve.exp(h-(1-b)*L))
    recovery=I(40*z*L)/(I('.74')*(1-rho))*sieve.exp(Q(-L))
    return sieve.as_text(price+extra+deleted+recovery,upper=True,places=9)

if __name__=='__main__':
    labelled='--labels' in arguments
    if labelled: arguments.remove('--labels')
    if '--base' in arguments: arguments.remove('--base');labelled='parity'
    if '--wide' in arguments:
        arguments.remove('--wide')
        left,right,mesh=map(int,arguments[:3]); rest=arguments[3:]
        for a in ['.0925','.09']:
            for t in (rest or ['.481','.483','.485']):
                print(left,right,mesh,a,t,audit(left,a,mesh,labelled,right,Q(t)),flush=True)
        sys.exit(0)
    mesh=int(arguments[0]) if arguments else 32
    for L in (list(map(int,arguments[1:])) or [190,175,150,120]):
        for a,sw in [('.0925','.460'),('.09','.462')]:
            values=finite_center(L,a,sw)
            if mesh:
                fee=audit(L,a,mesh,labelled)
            else:
                fee='skipped'
            print(L,a,fee,*[format(v,'.12f') for v in values],flush=True)
