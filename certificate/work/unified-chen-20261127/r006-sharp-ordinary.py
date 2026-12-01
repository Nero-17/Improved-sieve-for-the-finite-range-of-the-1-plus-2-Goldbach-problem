"""Explicit ordinary mass using certified lower bounds for the two label parameters."""
from fractions import Fraction as Q
from math import prod
from importlib import import_module
import sys
from functools import cache
from math import isqrt

arguments=sys.argv[1:];sys.argv=[sys.argv[0]]
u=import_module('r005-smooth-directed')
lab=import_module('r006-labelled-grid')
low=import_module('r006-ordinary')
table={120:('.99921440','.74058210'),140:('.99953589','.74082032'),
       150:('.99962124','.74088357'),160:('.99969390','.74093741'),
       170:('.99972265','.74095872'),175:('.99975075','.74097953'),
       180:('.99975151','.74098010'),190:('.99976146','.74098747'),
       200:('.99976939','.74099335')}

def estimate(L,H,theta,mesh=48,parity='parity',minimum=None,a=Q('.0925'),compact=False,actual_base=False,refine=False,pair=False):
    a,theta=Q(a),Q(theta);b=Q('.305');z=a*L;zh=a*H
    k,Y=map(Q,minimum or table[max(x for x in table if x<=L)])
    t=theta/k
    if H>L:assert 1/Q(L)+1/(L-26/t)<Q(1,2)-t
    u.left,u.right,u.mesh=Q(L),Q(H),mesh
    u.smooth=lab.make_grid(k,Y,mesh,parity_base='dual' if parity in ('quota','buchstab') else parity,actual_base=actual_base,refine=refine)
    u.first_prime_cost.cache_clear()
    cost=(lab.make_first_pair(u.smooth,mesh,quota='buchstab' if parity=='buchstab' else parity=='quota')
          if parity in ('dual','quota','buchstab') else u.first_prime_cost)
    gamma=Q(50,193);mass=u.I(0);V=Q(1);harm=Q(0);moment=u.I(0)
    xhi=Q(mesh)*theta*H/(k*z);maxidx=ceilq(xhi)
    head=u.log(105)/2
    @cache
    def harmonic(A,B):
        pi=__import__('r006-base-parity').primepi
        edges=[A+(B-A)*i//16 for i in range(17)]
        return sum((Q(pi(s)-pi(r),r+1) for r,s in zip(edges,edges[1:])),Q(0))
    def pair_price(r,S,delta):
        atoms=sorted({r,*[isqrt(2**i) for i in range(7,32) if r<isqrt(2**i)<63001],63001})
        T=next((n for n in atoms if u.low(u.log(n)+S)>Q('1.7')),63001)
        end=atoms.index(T);atoms=atoms[:end+1]
        reduced=-u.log(T)
        def pos(s):return max(0,(mesh*(t*L+s)/z).lo//u.SCALE)
        union=u.exponential(reduced-S)*cost(r,pos(reduced),z,zh,a,b,theta,k,maxidx)
        for j,(lo,hi) in enumerate(zip(atoms,atoms[1:])):
            dd=prod(Q(p-1,p) for p in u.small if p<=min(19,lo))
            # Test at the penultimate checked prime bounds the entire prefix by H/t.
            h2=harmonic(lo,hi)
            for i,(v,w) in enumerate(zip(atoms[:j+1],atoms[1:j+2])):
                upper_label=(u.log(w)+2*u.exponential(-u.log(w)/2))/(k*(1-u.I(1)/(u.exp(z)-3)))
                bound=u.I(min(u.high(S),u.high(-u.log(lo)),u.high(upper_label-2*u.log(lo))))
                scale=u.exponential(bound-S)*dd/delta
                d=u.log(hi*w)
                ix=pos(bound-d)
                f=cost(lo,ix,z,zh,a,b,theta,k,maxidx)
                union+=scale*harmonic(v,w)*h2*f*(Q(1,2) if i==j else 1)
        return union
    for j,p in enumerate(u.primes,1):
        if compact and p>251:break
        if p>=11:
            c=next(x for x,y in u.groups if x<=p<=y)
            delta=prod(Q(v-1,v) for v in u.small if v<=min(19,c))
            cap=u.I(-3*Y/(k*V)) if p<=251 else -3*u.log(p)
            parts=8 if p<=251 else 1
            M=j-4-2*min(1,harm)
            for i in range(parts):
                div=1-Q(i,parts*(p-1))
                s=cap/div;assert u.low(s)>-26
                ix=(mesh*(t*L+s)/z).lo//u.SCALE
                support=cost(c,ix,z,zh,a,b,theta,k,maxidx)
                if pair and p<=43:
                    alternative=pair_price(p,s,delta)
                    support=u.I(min(u.high(support),u.high(alternative)))
                price=M*(u.I('.6')+gamma*(t*L+s+u.log(p)+head))+gamma*moment+Q('.000001')*(j-4)
                mass+=delta*u.exponential(s)*support*price/parts
            harm+=Q(1,p-1);moment+=Q(p-2,p-1)*u.log(p)
        if 2<p<=251: V*=Q(p-2,p-1)
    common=u.I('.600001')+gamma*(t*L+head)
    if compact=='count':
        primepi=__import__('r006-base-parity').primepi
        delta=prod(Q(p-1,p) for p in u.small if p<=19)
        for A,B in ((251,500),(500,1000),(1000,2000),(2000,4000),(4000,5003)):
            edges=[A+(B-A)*i//8 for i in range(9)]
            for v,w in zip(edges,edges[1:]):
                lo,hi=primepi(v),primepi(w)
                mass_number=Q((hi-lo)*(hi+lo-7),2*(v+1)**3)
                ix=(mesh*(t*L-3*u.log(w))/z).lo//u.SCALE
                factor=cost(A,ix,z,zh,a,b,theta,k,maxidx)
                mass+=delta*mass_number*factor*(common-gamma*u.log(v))
    elif compact:
        factors=[]
        delta=prod(Q(p-1,p) for p in u.small if p<=19)
        for R in (1000,5003):
            ix=(mesh*(t*L-3*u.log(R))/z).lo//u.SCALE
            factors.append(cost(251,ix,z,zh,a,b,theta,k,maxidx))
        small,big=factors
        mass+=delta*common*(small*Q('.000146434')+(big-small)*Q('.0000393'))
    normalized=u.I(15*z)/Y*u.exp((t-Q(1,2))*L)
    tail=(Q('.171025')*Q('.000005165551')+64*u.exp(-t*L/3)+u.exp(-t*L)+u.exp((b-t)*L))
    deleted=u.I(48*z)/Y*((3*L*L+30*L+50)*u.exp((t-1)*L)+Q(L,4)*u.exp((t+b-1)*L))
    result=normalized*(mass+common*tail)+deleted+u.I(40*z*L)/Y*u.exp(Q(-L))
    return u.as_text(result,upper=True,places=9)

def ceilq(x):return -(-x.numerator//x.denominator)

def published(L,H,a=Q('.0925')):
    assert a*H<u.low(8*u.log(10))
    Z=a*L
    err=u.high(2*u.exp(-Z/2)/Z)
    return 1-err-Q('.000221635'),Q('.741')*(1-err)

if __name__=='__main__':
    mode='dual' if '--dual' in arguments else 'parity'
    if '--dual' in arguments:arguments.remove('--dual')
    if '--quota' in arguments:arguments.remove('--quota');mode='quota'
    if '--buchstab' in arguments:arguments.remove('--buchstab');mode='buchstab'
    old='--1962' in arguments
    if old:arguments.remove('--1962')
    compact='--compact' in arguments
    if compact:arguments.remove('--compact')
    if '--shorttail' in arguments:arguments.remove('--shorttail');compact='count'
    actual='--actual' in arguments
    if actual:arguments.remove('--actual')
    if '--extend' in arguments:arguments.remove('--extend');actual='extend'
    if '--cap' in arguments:arguments.remove('--cap');actual='cap'
    refine='--refine' in arguments
    if refine:arguments.remove('--refine')
    pair='--pair' in arguments
    if pair:arguments.remove('--pair')
    lm,hm,mesh=map(int,arguments[:3]);levels=arguments[3:] or ['.481','.483']
    minimum=published(lm,hm) if old else None
    for level in levels:print(lm,hm,mesh,level,estimate(lm,hm,level,mesh,mode,minimum,compact=compact,actual_base=actual,refine=refine,pair=pair),flush=True)
