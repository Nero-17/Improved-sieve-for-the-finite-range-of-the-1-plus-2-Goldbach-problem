"""Prime moments through 87557 using seven ordinary integer sums on the 30 wheel."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import product
from math import comb,gcd,isqrt,prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'our-proof-chen-source'/'certificate'))
from bounds import I,Interval,SCALE,log,as_text

cap=87557
largest_half_width={1:0,2:0}
divisors=[(1,1)]
for p in (2,3,5,7):
    divisors.extend([(p*d,-mu) for d,mu in tuple(divisors)])
divisors.sort()
small=tuple(n for n in range(11,isqrt(cap)+1) if gcd(n,30)==1 and n%7)


def floor_root(x,k):
    if k==1: return x
    if k==2: return isqrt(x)
    if k==4: return isqrt(isqrt(x))
    lo,hi=0,1
    while hi**k<=x: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=x: lo=m
        else: hi=m
    return lo


@cache
def elementary(n,s):
    if s==0: return n
    if n==0: return I(0)
    if n<=64: return elementary(n-1,s)+Q(1,n**s)
    def end(m):
        t=Q(1,m)
        first=log(m) if s==1 else I(t**(s-1)/(1-s))
        return first+t**s/2-s*t**(s+1)/12+prod(range(s,s+3))*t**(s+3)/720-prod(range(s,s+5))*t**(s+5)/30240
    error=I(Q(prod(range(s,s+5)),30240*64**(s+5))).hi
    return elementary(64,s)+end(n)-end(64)+Interval(-error,error)


@cache
def unit_sum(x,s):
    if x<11: return I(0) if s else 0
    return -1+sum((mu*elementary(x//d,s)/(d**s) if s else mu*(x//d)) for d,mu in divisors if d<=x)


@cache
def tuples(x,j,s):
    if x<11**j: return I(0) if s else 0
    if j==1: return unit_sum(x,s)
    y=floor_root(x,j)
    ns=[n for n in small if n<=y]
    all_small=prod([unit_sum(y,s)]*j)
    total=(-1)**(j+1)*all_small
    for i in range(1,j):
        subtotal=0
        for group in product(ns,repeat=i):
            d=prod(group)
            v=tuples(x//d,j-i,s)
            subtotal+=v/(d**s) if s else v
        total+=(-1)**(i+1)*comb(j,i)*subtotal
    return total


@cache
def prime(x,s):
    assert 0<=x<=cap and s in (0,1,2)
    units=12*tuples(x,1,s)-6*tuples(x,2,s)+4*tuples(x,3,s)-3*tuples(x,4,s)
    squares=-6*tuples(isqrt(x),1,2*s)+3*tuples(isqrt(x),2,2*s)
    cubes=-4*tuples(floor_root(x,3),1,3*s)
    if s:
        ans=(units+squares+cubes)/12
        largest_half_width[s]=max(largest_half_width[s],Q(ans.hi-ans.lo,2*SCALE))
        assert Q(ans.hi-ans.lo,2*SCALE)<(Q('7e-11') if s==1 else Q('7e-12'))
        return ans
    assert (units+squares+cubes)%12==0
    return (units+squares+cubes)//12


def verify_six(only=None):
    """Use the seven integer sums in the actual six low-row endpoint formulas."""
    low=import_module('r008-low-inverse-wheel')
    inverse=low.inverse
    @cache
    def above17(x):
        values=[]
        for j in (1,2):
            v=prime(x,j)+1-sum(Q(1,p**j) for p in (11,13,17))
            values.append(inverse.B(inverse.frac(Q(v.lo,SCALE)).lo,inverse.frac(Q(v.hi,SCALE)).hi))
        return prime(x,0)-2,*values
    inverse.rough=above17
    low.activate()
    m,both=low.m,low.both
    m.knots={2**j for j in range(7,17)}
    first=import_module('r009-low-coefficient-review')
    if only is None: first.first()
    m.small=tuple(first.atoms(71))
    invrow=first.row
    square=import_module('r009-low-square-single')
    for case,root in zip(both.s.cases[1:5],(7,7,17,23)):
        l,r,beta,Z=map(Q,case[:4]); head,mid,cap,top=case[4:8]
        if only is not None and l!=only: continue
        if l==52:
            _,ordinary,_=invrow.ordinary(l,r,Z,l)
        else:
            ordinary=both.ordinary(l,r,Z,beta,cap,root)
        ratio,mom=both.s.switching_coefficients(head,mid,cap,top)
        both.s.kernel['log_moments']=lambda p: mom
        both.s.kernel['survival']=m.volume
        gap=m.lower(Q(1,2)+m.scalar(2,cap)[0]-m.scalar(2,cap)[5]-log(Z)-Q('.26157'))
        joint=both.s.kernel['pair_error'](l,r,beta*l,beta*r,Z,gap)
        mass=log(((1-2*beta)*r+Q('.2'))/Z)+both.s.kernel['rho']((1-2*beta)*l+Q('.2'))-gap
        x=(1-2*beta-Z/r)/beta
        collision=m.scalar(cap,top)[5]*(log(1+x)/(1+x/2)/(4*beta)+joint/mass)/m.volume(cap)
        totals=[]
        for L in (l,r):
            raw=first.radial.integral(L,beta,Z,gap)
            spectral,_=both.s.kernel['spectral'](head,beta,Z/r,base=l,threshold=L,exact_volume=m.volume(cap))
            totals.append(ratio*(I(Q(raw.hi))+joint)+collision+spectral)
        fixed=Q(square.price(int(l),Z,beta).hi)
        net=both.s.mixed(l,r,tuple(map(m.lower,ordinary)),totals,fixed)
        print(l,r,'ordinary',*[as_text(v,False,10) for v in ordinary],'switch',*[as_text(v,True,10) for v in totals], 'net',as_text(net,False,10),flush=True)
        assert net.lo>I(Q('.0003')).hi
    if only is not None: return
    ordinary=import_module('r009-low-ordinary-merge')
    ends,_,_=ordinary.verify(rows=ordinary.strong_shapes,cuts=ordinary.strong_gates,refund=True,full=True)
    switched=import_module('r009-low-switch-merge')
    result=switched.verify_full(switched.two_prefix,tuple(m.lower(x) for x in (ends[0],ends[-1])),True)
    assert min(q.lo for q in result)>I(Q('.0003')).hi


if __name__=='__main__':
    if '--audit-row' in sys.argv:
        evaluated=set()
        original=prime
        def prime(x,s):
            evaluated.add(x)
            return original(x,s)
        selected=int(sys.argv[sys.argv.index('--audit-row')+1])
        verify_six(selected)
        print('distinct cutoffs',len(evaluated),sorted(evaluated))
        print('ordered product sums',tuples.cache_info().currsize)
        sys.exit(0)
    print('number of small factors at the three hyperbolas',*[sum(x<=floor_root(cap,j) for x in small) for j in (2,3,4)])
    for x in (83,179,1097,2903,6007,10009,82000,87557):
        print(x,prime(x,0),*[as_text(prime(x,s),False,13) for s in (1,2)])
    if '--verify' in sys.argv: verify_six()
    print('largest outward half-width in the sums used',*[float(largest_half_width[s]) for s in (1,2)])
