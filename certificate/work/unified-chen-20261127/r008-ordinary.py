"""Compare shorter ordinary menus on the three broad 90--105 intervals."""
from importlib import import_module
from contextlib import redirect_stdout
from io import StringIO
from functools import cache
from math import exp,log

old=import_module('r007-octave-low-slab')
full=old.items.copy()
reference_gates=old.gates.copy()
windows=[(90,95),(95,100),(100,105)]
switches=[(.19280601,.18674293),(.18291089,.18087686),(.17921708,.17884808)]
squares=[.000433561,.000413562,.000401067]

def gates_for(keep):
    def middle(i,j):
        t,d=reference_gates[i]
        v,w=reference_gates[j-1]
        return (t+v)/2,(d+w)/2
    return [middle(i,j) for i,j in zip(keep,keep[1:])]

def main_row(k,l,m,d,L,other):
    """Normalized principal coefficient with the common Mertens error removed."""
    a=old.a;v=old.raw.volume[k];order=tuple(map(int,str(d)))
    if m:return old.raw.abc(k,l,m,order)[0]*a*L/.741
    e=old.raw.block(k,l,'g')[0]
    B0,B1,B2=[sum((-1)**i*e[i] for i in range(n+1)) for n in order]
    ps=old.raw.primes
    mid=min(l,14)  # p_14=47
    group=old.raw.block(mid,l,'g')[0]
    second=group[1]*group[1]-2*group[2]
    old_harmonic=sum(1/p for p in ps[:mid])+group[1]-second/(1+1/47)
    group=old.raw.block(l,96,'g')[0]
    sigma=group[1]*group[1]-2*group[2]
    delta=sigma/(1+1/ps[l-1])
    mark=lambda x:log(a*x)+.26149721-.5-old_harmonic+delta
    # B1-B2*mu is positive on all three slabs, checked before discounting D(z).
    assert B1-B2*old.coarse_w(l,a*max(L,other))[1]>0
    left=min(L,other)
    curvature=v/.741*a/left*max(0,B1-B2*(1+mark(left)))
    mu=mark(L)
    return v/.741*(a*L)*(B0-B1*mu+B2*(mu*mu-sigma)/2)+curvature*(L-other)**2/8

def short_slab(left,right):
    a,b=old.a,old.b
    rho=[[],[]]
    for terms in old.items:
        for i,(L,other) in enumerate(((left,right),(right,left))):
            r=main_row(*terms,L,other)
            rho[i].append(max(r,rho[i][-1] if rho[i] else 0))
    harmonic=[]
    for L,rows in zip((left,right),rho):
        gates=[a*L]+[max(a*L,min(b*L,t*L+d)) for t,d in old.gates]+[b*L]
        harmonic.append(sum(r*log(v/u)/2 for r,u,v in zip(rows,gates,gates[1:])))
    curvature=0.
    for j,(t,d) in enumerate(old.gates):
        if all(t*L+d>=b*L for L in (left,right)):continue
        if all(t*L+d<=a*L for L in (left,right)):continue
        assert all(t*L+d>=a*L for L in (left,right))
        delta=[row[j+1]-row[j] for row in rho]
        slope=(delta[1]-delta[0])/(right-left)
        deriv1=t/(t*left+d)-1/left
        deriv2=t/(t*right+d)-1/right
        curvature+=max(slope,0)*deriv1
        if all(t*L+d<=b*L for L in (left,right)):
            curvature+=min(0,slope)*deriv2-.5*min(delta)*deriv2*(t/(t*right+d)+1/right)
    curve=max(0,curvature)*(right-left)**2/8
    Y=.741*(1-2*exp(-a*left/2)/(a*left))
    delta=2*exp(-a*left/2)/(a*left)
    main_limit=max(harmonic)+curve
    # D(e^v) is positive up to 1e8. The published finite theta bound gives
    # D >= -0.000011 beyond that point. At y use the original RH endpoint.
    upper_y=.12*(b*left)*exp(-b*left/2)
    largest=max(max(rho[0]),max(rho[1]))
    smallest=min(min(rho[0]),min(rho[1]))
    harmonic_error=(max((exp(delta)-1)*main_limit-delta/2,0)
                    +.5*exp(delta)*(largest*(upper_y+1.52*exp(-a*left)/(a*left))+
                                     .000011*(largest-smallest)))
    root,k,old_loss,_=old.root_bound(left,right,Y)
    # First two terms of the inclusion-exclusion bound for repeated slots
    # among six independent tail draws.
    ps=old.raw.primes
    meanlo=log(a*left)+.26149721-.5-sum(1/p for p in ps[:k])
    meanhi=log(a*right)+.261497213-.5-sum(1/p for p in ps[:k])+2*exp(-a*right/2)/(a*right)
    meanhi+=sum(1/(p*(p-1)) for p in ps[k:] if p<=71)+.002584
    short=old.raw.block(k,96,'g')[0]
    second=short[1]*short[1]-2*short[2]
    # p_96=509, so sum_{p>509} g_p^2 <=(509/508)*1.52/(509 log 509).
    residual=1.52/(508*log(509))
    second_hi=second+residual
    third=sum(1/(p-1)**3 for p in ps[k:14])+(
         second-sum(1/(p-1)**2 for p in ps[k:14]))/47+residual/509
    saved=15*second/meanhi**2-60*third/meanlo**3-45*second_hi**2/meanlo**4
    root+=old_loss*max(0,saved)
    q=[(a,0)]+old.gates+[(b,0)]
    start=next(i for i in range(len(old.items)) if all(row[2] for row in old.items[i:]))
    fees=[old.spectral_row(left,right,Y,i,row,q,None,421+left,421+right) for i,row in enumerate(old.items[:start])]
    fees.append(old.finite_tail(left,right,Y,start));f=[sum(x) for x in zip(*fees)]
    return tuple(root-h-s-curve-f[2]-harmonic_error for h,s in zip(harmonic,f))

@cache
def check(keep, adjustments=(0,0,0,0)):
    old.items=[full[i] for i in keep]
    old.gates=[]
    for (t,d),i,j in zip(gates_for(keep),keep,keep[1:]):
        group=0 if (i+j-1)/2<7 else 1
        shift=adjustments[group]
        speed=adjustments[group+2]
        old.gates.append((t+speed,d+shift-97.5*speed))
    with redirect_stdout(StringIO()):
        ordinary=[short_slab(l,r) for l,r in windows]
    nets=tuple(tuple(o-s-q for o,s in zip(row,upper)) for row,upper,q in zip(ordinary,switches,squares))
    return min(min(row) for row in nets),nets

if __name__=='__main__':
    keep=tuple(range(16))
    print(len(keep),keep,check(keep))
    while len(keep)>6:
        choices=[]
        for j in range(len(keep)):
            v=keep[:j]+keep[j+1:]
            choices.append((check(v)[0],v))
        eye,keep=max(choices)
        print(len(keep),keep,eye,check(keep)[1],flush=True)
