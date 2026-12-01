"""Price the physical adaptive sieve directly with the two prime distribution functions."""
from fractions import Fraction as F
from importlib import import_module
from functools import cache
from itertools import pairwise
from sys import argv
from unittest.mock import patch

t=import_module('r011-telescoped-ordinary')
earlier=import_module('r011-telescoped-low-audit')
cond=import_module('r011-ordinary-upper-cut')
raw,I,S=t.raw,t.I,t.S
lo,hi=raw.lo,raw.hi
ex,ln,log=raw.check.exponential,raw.log_interval,raw.log
amax,amin=raw.check.maxbox,raw.check.minbox
u0=8*log(10)
rho=lambda v:F('.12')*v*ex(-v/2)
a,b,bot=F(3,32),F(65,192),F(31,96)
count_second=F(3,2)
low_switch=(('.1788190660','.1890160144'),('.1659692152','.1806514321'),
            ('.1678877573','.1654730469'),('.1530292892','.1643572246'),
            ('.1670846144','.1818966624'),('.1908535573','.1995144250'),
            ('.1952765943','.2010404236'))


def print_lower(x,n=10):
    scale=10**n
    whole=(F(x)*scale).__floor__()
    return f'{whole//scale}.{whole%scale:0{n}d}'


def marked(L,l,r,beta,cap,w,rows,gates,theta,pi,star,root,endgap,ey):
    M,A,C=zip(*rows)
    v=[z+(L-l)/2 for z in gates]+[I(beta*L)]
    assert all(z.lo>=w.lo for z in v)
    assert all(x.hi<y.lo or x==y for x,y in pairwise(v))
    residual=2*I(star)-A[0]*theta-C[0]*pi
    cost=M[0]*(ln(I(beta*L)/w)+endgap)
    for j in range(len(gates)):
        z=gates[j]
        # Below 10^8, D is positive. Above it integrate 1/(t log t)
        # directly against theta(t)-t between the gate and the end.
        tail_error=amax(ey,I('.0000106'))
        cost+=I(M[j+1]-M[j])/(1-ex(-z))*(ln(I(beta*L)/v[j])+tail_error)
    for j in range(len(v)):
        da=A[j]-(A[j+1] if j<len(A)-1 else 0)
        dc=C[j]-(C[j+1] if j<len(C)-1 else 0)
        assert da>=0 and dc>=0
        amount=S*(da+dc*(I(1)/v[j]+I(count_second)/(v[j]*v[j])))
        if j==len(gates):cost+=raw.check.times_exp(amount,(beta-F(1,2))*L)
        else:cost+=amount*ex(gates[j]-l/2)
    cost+=raw.check.times_exp(S*amax(I(0),residual),-L/2)
    return root-cost/2


def early(j,head,L,full=False):
    l,r,beta,c,w,M,A,C,gates,root,star,theta,V,endgap,*_=earlier.data(j,head)
    rows=list(zip(M,A,C))
    if full:
        _,rows,gates=t.proxy(j)
    ey=2*raw.exp(-beta*l/2)/(beta*l)
    if beta*r>F('18.42'):ey=amax(ey,rho(I('18.42')))
    if j==5:ey=rho(I(beta*l))
    pi=raw.raw(c,0)+1
    ordinary=marked(L,l,r,beta,c,w,rows,gates,theta,pi,star,root,endgap,ey)/V-12*raw.exp(-L/2)
    return lo(ordinary)


@cache
def getcentral(l,r,position=F(5,12),head=None):
    low=raw.exp(a*(l+position*(r-l)))
    T=lo(low).__floor__()
    assert hi(low).__floor__()==T
    if head is None:head=23 if l<98 else 29
    j0=7 if l<98 else 8
    j1=25 if r<=94 else 26 if r<=F('98.5') else 27 if r<=102 else 28
    spec=raw.ordinary.physical_spectrum(raw.m.marked,'1')
    def charge(h,i,z,ds):
        if z<=2971:return raw.ordinary.d.both.abc(h,i,z,ds)
        return raw.ordinary.physical_mean(h,i,z,ds,raw.center.c0.s.large_mass(z)),*spec(h,i,z,ds)
    rows=[]
    for j in range(j1,j0-1,-1):
        if j in (22,24):continue
        h,i,z,k=t.physical(T,j)
        p,A,C=charge(h,i,z,tuple(map(int,str(k))))
        rows.append(tuple(map(raw.ordinary.d.both.rounded,(hi(p),A,C))))
    root,_,star=charge(head,T,T,(5,))
    w=log(T);top=I(b*r-(r-l)/2);gs=[]
    for (p,A,C),(q,D,E) in pairwise(rows):
        assert p<q and A>=D and C>=E
        gs.append(amax(w,amin(top,l/2+log((q-p)/(S*((l+r)*(A-D)/8+C-E))))))
    return T,w,root,star,rows,gs,top


def central(l,r,L,return_spectrum,position=F(5,12),head=None):
    T,w,root,star,rows,gates,top=getcentral(l,r,position,head)
    theta=I(T)-F('1.95')*ex(w/2);pi=I(T)/w*(1+I(1)/w)
    front=I('1.52')/(T*w);ey=rho(I(b*l));V=I('.742')/w
    mass=marked(L,l,r,b,T,w,rows,gates,theta,pi,star,root,front+ey,ey)
    M,A,C=zip(*rows)
    halfmark=M[0]*(amax(I(0),ln(I(a*L)/w))+I(2)/(ex(w/2)*w)+front)
    halfmark+=raw.check.times_exp(S*(A[0]+C[0]*(I(1)/(a*L)+count_second/(a*L)**2)),(a-F(1,2))*L)
    edge=I(bot*r-(r-l)/2)
    j=next(i for i,z in enumerate(gates+[top]) if z.hi>=edge.lo)
    refund=M[j]*(1-bot*log(b/bot)/(b-bot)-rho(I(b*l))-rho(I(bot*l)))
    if return_spectrum:
        width=(b-bot)*l
        refund+=raw.check.times_exp(S*(A[-1]+I(C[-1])/(b*r))*(
            1-(1-raw.exp(-width))/width-F('1.95')*raw.exp(-b*l/2)),(b-F(1,2))*r)
    return lo((mass+(refund-halfmark)/2-(12*raw.exp(-L/2)+F('.000070000001'))*V)*a*L/F('.742'))


def replay():
    for mode in (('sparse','hull') if '--hull' in argv else ('sparse',)):
        nets=[]
        for j in range(6):
            l,r=map(F,raw.switch.rows[j][:2])
            cases=[(l,r,(7,7,7,17,23,13)[j],j)] if j!=5 else [(l,F(85),13,5),(F(85),r,23,6)]
            for A,B,h,k in cases:
                o1,o2=[early(j,h,L,mode=='hull') for L in (A,B)]
                o1,o2=map(F,(print_lower(o1),print_lower(o2)))
                nn=t.floor_net(k,A,B,o1,o2)
                nets.append(nn)
                print('low',mode,A,B,*[print_lower(x) for x in (o1,o2)],format(nn,'.12f'),flush=True)
        print('min low',mode,min(nets))
    for keep in ((False,True) if '--refund' in argv else (False,)):
        gaps=[]
        for l,r in pairwise(map(F,('90','94','98.5','102','105','108'))):
            o=[F(print_lower(central(l,r,L,keep))) for L in (l,r)]
            fees=[F(cond.switched(L,90 if l<105 else 105).hi) for L in (l,r)]
            gaps+=list(x-y for x,y in zip(o,fees))
            print('middle',keep,l,r,*[float(v) for v in o+list(x-y for x,y in zip(o,fees))],flush=True)
        print('min middle',keep,float(min(gaps)))

if __name__=='__main__':
    with t.source(),patch.object(t,'fees',low_switch),patch.object(raw.center.c0.s,'rank_bounds',lambda z:raw.center.review.alternative_rank(z,'dusart','prefix')):
        if '--merged' not in argv:replay()
        else:
            for ll,rr in (('90','98.5'),('94','102'),('98.5','105'),('102','108')):
                l,r=map(F,(ll,rr))
                knots=sorted({l,r} | ({F(105)} if l<105<r else set()))
                for dedicated in (False,True):
                    vals=[central(l,r,L,dedicated) for L in knots]
                    prices=[max(F(cond.switched(L,s).hi) for s in ([90] if L<105 or L==105 and r<=105 else [105] if L>105 else [90,105])) for L in knots]
                    print('merge',l,r,dedicated,*[float(x-y) for x,y in zip(vals,prices)],flush=True)
