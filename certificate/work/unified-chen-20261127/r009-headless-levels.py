from importlib import import_module
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction as Q
from contextlib import redirect_stdout
from pathlib import Path
from io import StringIO
from unittest.mock import patch
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
m=import_module('r009-ordinary-integrated')
g=import_module('r009-ordinary-head-cubic-check').g
B=m.B; pt=m.point
spec=spec_from_file_location('sift',HERE/'r009-ordinary-tail-review/check.py')
replay=module_from_spec(spec);spec.loader.exec_module(replay)
# The original upper-bound helper keeps only an upper endpoint. Retain both endpoints here.
def directed_minimum(x,y):
    return B(min(x.lo,y.lo),min(x.hi,y.hi))
replay.odd.minimum=directed_minimum
K=B('3.562144835','3.562144837')
a=Q(3,32);d=Q(21,80);c=Q(31,96);b=Q(65,192)

def as_ball(z):return B(pt(z.lo).lo,pt(z.hi).hi)

def G0(theta):
    s=theta/a; W=(s-4)/(s-2); P=(s-1)/(s-3)
    count=30; mul=[]
    for j in range(count):
        mul.append(sum((P**i*sum((Q(1,3**n) for n in range(j-i+1)),Q(0))
                        for i in range(j+1)),Q(0)))
    kernel=[((3*P-5)*h+(P+1)*(mul[j-1] if j else 0))/3 for j,h in enumerate(mul)]
    integral=Q(0)
    for n in range(2,20):
        cn=Q(2,n)*sum((Q(1,k) for k in range(1,n,2)),Q(0))
        integral+=sum((h*cn*W**(n+j+1)/(n+j+1) for j,h in enumerate(kernel)),Q(0))
    val=K/pt(s)*(pt(s-1).log()-pt(d*(theta-a)/(a*(theta-d))).log()/2-pt(integral)/2)
    x0=theta-3*a
    F=1+as_ball(g(s-1,0))
    f=1-as_ball(g(s,1))
    M0=pt(a)*(K/3-F)
    M1=pt(a)*(pt(x0)*K/3-pt(a)*F-pt(a)*(pt(s)*f-K*B(3).log()))
    J=lambda x:pt(x/(theta-x)).log()/pt(theta*theta)+1/pt(theta*(theta-x))
    late=K*pt(a*a)*(J(d)-J(x0))
    slope_hi=((F-f)/pt(s)+(((pt(a+x0)*M0-M1)/pt(a*x0))+late)/2)/pt(a)
    slope_lo=((F-f)/pt(s)+(M0*M0/M1+late)/2)/pt(a)
    return val,(B(slope_lo.lo),B(slope_hi.hi))

def coeff(t,l):
    return B('.600001')+B(50)/193*(t*l+B(105).log()/2)-B(200)/193

def as_decimal(x):
    from decimal import Decimal
    return str(Decimal(x.numerator)/Decimal(x.denominator))

def switches(L):
    L=B(L);x=L-105
    principal=B('.167336480')*(B('.276471425')*L-B('1.37506364'))/(B(19)*L/80-B('1.46376105'))+B('1e-58')
    low=B('.000388983')*(-B('.1144331446')*x).exp()
    share=B('.848726926')
    high=B('.003857738')*(-B('.0116630161')*x).exp()*((share+(1-share)*(-B('.0777388346')*x).exp()).log()/2).exp()
    return principal+low+high

def tangent_maximum(slopes,H,floor,left,right):
    results=[]
    for M,lo,hi in ((slopes[0],left,Q(0)),(slopes[1],Q(0),right)):
        y=(M/(H*floor)).log()/H
        y=B(min(max(y.lo,pt(lo).lo),pt(hi).lo),
            min(max(y.hi,pt(lo).hi),pt(hi).hi))
        results.append(M*y-floor*(H*y).exp())
    return B(max(x.hi for x in results))

def discount(l,r,theta,sw):
    high=l==155
    k=Q('.9987') if high else replay.odd.ordinary.publication.published(l,l,a)[0]
    val,M=G0(Q(theta))
    _,_,S,_,_=replay.small_groups(l,l,theta,high)
    _,cost,_,_,_=replay.small_groups(l,l,'.500',high)
    H=pt(Q(l)/k)
    floor=S*(cost[1]+cost[2])*coeff(pt(Q('.470')/k),l)/coeff(pt(Q(theta)/k),l)
    peak=val-B('.20708')-B(sw)+tangent_maximum(M,H,floor,Q('.470')-Q(theta),Q('.500')-Q(theta))
    results=[G0(Q('.470'))[0]-B('.20708')-B(sw)]
    levels=list(map(Q,['.470','.475','.480','.485','.490','.495','.500']))
    for left,right in zip(levels,levels[1:]):
        ctr=(left+right)/2
        _,cost,_,_,_=replay.small_groups(l,l,as_decimal(right),high)
        Y=B('.7397') if high else pt(replay.odd.ordinary.publication.published(l,l,a)[1])
        scale=15*pt(a*l)/Y*coeff(pt(left/k),l)*(pt((ctr/k-Q('.5'))*l)).exp()
        floor=scale*(sum(cost,B(0))+replay.tail(l,l,as_decimal(right)))
        candidates=[]
        for anchor in (left,ctr,right):
            v0,slopes=G0(anchor)
            c0=floor*(H*pt(anchor-ctr)).exp()
            candidates.append(v0+tangent_maximum(slopes,H,c0,left-anchor,right-anchor))
        results.append(B(min(z.hi for z in candidates))-B('.20708')-B(sw))
    envelope=max(t.hi for t in results)
    with redirect_stdout(StringIO()):
        base=m.common_base(l,Q(theta))
        fee=B('.00895023891') if high else m.band.estimate(l,r,theta)[1]
    print(l,'fixed',float((base-fee-B(sw)).lo),'two-component maximum',float(peak.hi),
          'full maximum',float(envelope))
    return envelope

def reprice_225():
    original=replay.odd.upper_exp_harmonic
    def harmonic(w,z,j,error):
        floor=B('.000445')
        return original(w,z,j,B(max(error.lo,floor.lo),max(error.hi,floor.hi)))
    with patch.object(replay.odd,'upper_exp_harmonic',harmonic):
        _,parts,scale,_,secondary=replay.small_groups(225,225,'.477',True)
    tail=replay.tail(225,225,'.477')
    fee=scale*(sum(parts,B(0))+tail)+secondary+B('1e-13')+B('1e-18')
    net=B('.20206552063')-fee-switches(225)
    S=(pt(a*225)).log()+B('.261498')+B('.000222')-max(i[2].hi for i in replay.odd.masses())
    at=B('1.39329')
    odd=replay.odd
    assert S.lo>at.hi and ((odd.sinh(at)-at)/(odd.cosh(at)-1-at*at/2)).hi<3
    cut=pt(a)*B('.0013').exp()/B(251).log()
    assert (2/(225*cut-1)).hi<1 and (225*(B('.5')-B('.477')/B('.9987'))).lo>B('5.035').hi
    print('225 support, millionths:',*[float((x*10**6).hi) for x in parts+[tail]])
    print('225 fee and net:',float(fee.hi),float(net.lo))
    assert fee.hi<B('.005284573').lo and net.lo>B('.00005050').hi

if __name__=='__main__':
    ceilings=[]
    for entry in ((108,120,'.475','.201012194'),(120,140,'.477','.199965569'),
                  (140,155,'.477','.198909919'),(155,155,'.477','.198340186')):
        ceilings.append(discount(*entry))
    for got,target in zip(ceilings,('-.00886445','-.00624686','-.00418131','-.00421349')):
        assert got<B(target).lo
    effective=Q('.4898')
    # Use a downward constant in the square charge for the ceiling on the certified score.
    bill=(m.sq.charge(d,c,effective,effective)+m.sq.charge(c,b,effective,effective,True))*B('1.78107')/B('1.78108')
    combined=B(ceilings[0])+B('.20708')-bill
    print('108, including full high square up to .4898:',float(combined.hi))
    assert combined.hi<B('-.00233181').lo
    for L in (245,246,247,250):
        rho=B(L)/155
        E=B('.010728')*rho*rho*rho*(-B('3.46875')*(rho-1)).exp()+B('1.541e-8')
        net=B('.20206552063')-E-switches(L)
        print(L,'ordinary spectrum',float(E.hi),'switched',float(switches(L).hi),'headless net',float(net.lo))
        if L>=246:assert net.lo>0
        if L>=247:assert net.lo>B('.00004377').hi
    reprice_225()
