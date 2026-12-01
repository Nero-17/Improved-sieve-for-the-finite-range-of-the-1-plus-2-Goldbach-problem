"""Two physical low-sieve cutoffs; endpoint arithmetic only."""
from fractions import Fraction as Q
from importlib import import_module
from functools import cache
from math import prod
import sys

old=import_module('r008-low')
outer=import_module('r008-low-switch-moments')
inverse=import_module('r008-low-inverse-wheel')
m=outer.m
inverse.activate()
m.knots={2**j for j in range(7,17)}
I,exp,ln,li,show=old.I,old.exp,old.log,old.log_interval,old.as_text
beta=Q('.35')


def ordinary(left,right,Z,anchor,head=7,degree=5,factor=Q(1),speed=Q('.45')):
    cap=max(p for p in old.primes if ln(p).hi<I(Z).lo)
    next_prime=next(p for p in (*old.primes,181) if p>cap)
    assert ln(cap).hi<I(Z).lo and I(Z).hi<ln(next_prime).lo
    upper=[(max(p for p in old.primes if p*p<=h*h*cap), max(p for p in old.primes if p<=b*cap))
           for h,b in old.bands]
    cuts=[8*cap,*[6**j*cap**2 for j in range(4)]]
    x0=[ln(t*factor)+speed*(left-anchor) for t in cuts]
    end=[ln(t*factor)+speed*(right-anchor) for t in cuts]
    assert ln(cap).hi<x0[0].lo and x0[-1].hi<I(beta*left).lo and end[-1].hi<I(beta*right).lo
    root,_,mark=old.coefficients(head,cap,degree)
    vals=[old.coefficients(h,w,2) for h,w in upper]
    V=prod(Q(p-2,p-1) for p in old.primes if p<=cap)
    largest_head=[p for p in old.primes if p<=upper[0][0]]
    assert len(largest_head)+3<=11 and (ln(prod(largest_head))+2*ln(cap)+beta*right).hi<I(51).lo
    assert (6*41*right*(1+right/(2*Z))*exp(-left)/(4*V)).hi<I(Q('1e-12')).lo
    assert (16*(5*left**2+50*left+100)*exp(-left/2)).hi<I(1).lo
    P,A,C=map(list,zip(*vals))
    assert all(P[j]<=P[j+1] and A[j]>=A[j+1] and C[j].lo>=C[j+1].hi for j in range(5))
    h=sum((Q(1,p) for p in old.primes if p<=cap),Q(1,2))-li(ln(cap))-Q('.261497213')
    tail=Q('.002584')-sum(Q(1,p*(p-1)) for p in old.primes if 71<p<=cap)
    ey=2*exp(-beta*left/2)/(beta*left)
    if beta*right>Q('18.42'):
        ey=max(ey,Q('.12')*Q('18.42')*exp(-Q('18.42')/2),key=lambda v:v.hi)
    const=P[0]*(tail-h)+P[-1]*ey
    assert (Q(3,5)*(1+P[-1]*(li(I(beta*right)/ln(cap))+tail-h+ey)/(2*V))).hi<I(2).lo
    for j,t in enumerate(cuts):
        g=P[j+1]-P[j]
        const+=I(Q('1.52')*g)/(t*factor*exp(speed*(left-anchor))*x0[j])
        if end[j].hi>=ln(10**8).lo:const+=g*Q('.000222')
    curvature=I(P[-1]/left**2)
    for j in range(5):
        curvature-=I((P[j+1]-P[j])*speed**2)/(end[j]*end[j])
    curvature-=6*old.slope*(Q(1,2)-beta)**2*A[-1]*exp(-(Q(1,2)-beta)*right)
    # All remaining spectral terms are negative exponentials times positive inverse powers.
    defect=curvature.positive()*(right-left)**2/(16*V)
    out=[]
    for L in (left,right):
        v=[ln(cap),*[ln(t*factor)+speed*(L-anchor) for t in cuts],I(beta*L)]
        costs=[t*factor*exp(speed*(L-anchor)) for t in cuts]+[exp(beta*L)]
        harm=const+sum(w*li(y/x) for w,x,y in zip(P,v,v[1:]))
        spec=I(0)
        for j,t in enumerate(costs):
            aa,cc=(A[j]-A[j+1],C[j]-C[j+1]) if j<5 else (A[j],C[j])
            spec+=t*(Q('1.002')*aa+cc*(I(1)/v[j+1]+I(Q(3,2))/(v[j+1]*v[j+1])))
        out.append((root-harm/2)/V-6*exp(-L/2)*(2+old.slope*(mark+spec/2)/V)-defect)
    return cap,out,curvature


@cache
def switched(left,right,Z,cap,head,top):
    return outer.verify((left,right,beta,Z,head,0,cap,top,0,0,'.00231022'),quiet=True)[0]


def evaluate(left,right,Z,anchor,sh,top,head=7,degree=5,factor=Q(1),speed=Q('.45')):
    left,right,Z,anchor,factor,speed=map(Q,(left,right,Z,anchor,factor,speed))
    cap,o,curvature=ordinary(left,right,Z,anchor,head,degree,factor,speed)
    sw=switched(left,right,Z,cap,sh,top)
    net=outer.mixed(left,right,tuple(m.lower(v) for v in o),sw,Q('.00231022'))
    print('L',left,right,'Z',Z,cap,'anchor',anchor,'root',head,degree,'factor',factor,'speed',speed,
          'switch',sh,top,'ordinary',*[show(v,False,9) for v in o],
          'switch',*[show(v,True,9) for v in sw],'net',show(net,False,9),
          'curvature',show(curvature,True,9),flush=True)
    return net


def first_squares_and_ends():
    left,right,Z=Q('42.83'),Q(52),Q('4.45')
    def volume(cap):
        return prod(Q(p-2,p-1) for p in old.primes if p<=cap)
    assert 12*Z>right and Z<Q('.15')*left and ln(179).hi<I(Q('.158')*left).lo
    assert 1/volume(83)<Q('1.005')*left/7
    assert (60*left*exp(-left)/volume(83)).hi<I(Q('4e-15')).lo
    tail=Q('.002584')-sum(Q(1,p*(p-1)) for p in (73,79,83))
    main=(volume(17)*tail+(volume(7)-volume(17))*Q('1.503')*exp(-Q('.15')*left)/(Q('.15')*left))/(2*volume(83))
    total=main+Q('1.005')*Q('.00038022')+Q('1e-12')
    assert main.hi<I(Q('.001631127103')).lo and total.hi<I(Q('.002013248204')).lo
    return Q('.002013248204')


def compatibility():
    radial=import_module('r009-low-radial-moments')
    square=first_squares_and_ends()
    rows=[(Q('42.83'),Q(52),Q('4.45'),83,13,179,Q(5,8),square,
           (Q('.190159832'),Q('.191429293')),Q('.000479731196')),
          (Q(52),Q(60),Q('5.19'),179,17,1097,Q(1),Q('.00231022'),
           (Q('.178227729'),Q('.183733723')),Q('.000559224686'))]
    for l,r,Z,cap,head,top,factor,charge,paper_ordinary,predicted in rows:
        _,ordinary_end,curvature=ordinary(l,r,Z,l,factor=factor)
        assert curvature.hi<0 and all(m.lower(v)>w for v,w in zip(ordinary_end,paper_ordinary))
        old_end=switched(l,r,Z,cap,head,top)
        sm=m.scalar(2,cap)
        gap=m.lower(Q(1,2)+sm[0]-sm[5]-ln(Z)-Q('.26157'))
        ratio=outer.switching_coefficients(head,0,cap,top)[0]
        new_end=[]
        for L,old_total in zip((l,r),old_end):
            change=radial.integral(L,beta,Z,gap)-radial.B(m.lower(outer.three_prime_integral(L,beta,Z,gap)))
            price=change*radial.B(m.upper(ratio) if change.hi>0 else m.lower(ratio))
            new_end.append(old_total+Q(price.hi))
        improved=outer.mixed(l,r,tuple(m.lower(v) for v in ordinary_end),new_end,charge)
        assert improved.lo>I(predicted).hi
        assert all((v*exp(r/(Z*(cap-1)))).hi<I(Q(1,2)).lo for v in new_end)
        print('one radial mean',l,r,'switch',*[show(v,True,12) for v in new_end],
              'net',show(improved,False,12),'squares and ends',str(charge))
        left_switch,right_switch=(Q(show(v,True,9)) for v in new_end)
        v=(r-l)/8
        assert v<=Q(917,800) and (exp(-Q(917,800))).hi<I(Q('.319')).lo
        assert 1/(1-Q('.319'))-Q(800,917)<Q('.60')
        rough_charge=Q('.00202') if cap==83 else charge
        left_net=paper_ordinary[0]-left_switch-rough_charge-Q('1e-12')
        right_net=paper_ordinary[1]-right_switch-rough_charge-Q('1e-12')
        assert left_net-Q('.00030')>Q('.09')*v*(right_switch-left_switch)
        assert right_net-Q('.00030')>Q('.23')*v*(right_switch-left_switch)
    assert Q('.46')**2 < 4*Q('.60')*Q('.09')


if __name__=='__main__':
    if len(sys.argv)>1:
        evaluate(*sys.argv[1:5],*map(int,sys.argv[5:9]),*map(Q,sys.argv[9:]))
    else:
        evaluate('42.83','52','4.45','42.83',13,179,factor=Q(5,8))
        evaluate('52','60','5.19','52',17,1097)
        compatibility()
