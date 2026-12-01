"""A fixed upper cutoff and a universal comparison through a conductor refreeze."""
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from sys import argv
from unittest.mock import patch

family=import_module('r011-central-shared-family')
core=import_module('r011-telescoped-ordinary')
radial=import_module('r011-principal-radial-audit')
raw=core.raw
B,box=family.B,family.box
a,b,u=F(3,32),F(65,192),F(31,96)
sigma=F(50,193)


def switched(L,freeze=None):
    # The two-exponential conductor majorants paired with the current W4 bound.
    s=(105 if L>=105 else 90) if freeze is None else freeze
    low,high,dec= ('.002669583','.006861921','.020') if s==90 else ('.000381133','.004003763','.0114')
    if s==90 and L>105: raise ValueError('shortened rate only certified through 105')
    t=radial.B(L-s)
    return (radial.principal(L)+radial.B(low)*(-radial.B('.105')*t).exp()
            +radial.B(high)*(-radial.B(dec)*t).exp())


@cache
def data(l,r,head):
    v=raw.exp(a*r)
    T=int(raw.lo(v).__ceil__())
    assert T==int(raw.hi(v).__ceil__()) and T<=25000
    root,RC,stack,starts,i,j=family.prepare(l,r,T,head,False)
    coeff=stack[i:j+1];mass=box(coeff[0][0])
    if any(coeff[-1][k]!=min(row[k] for row in coeff) for k in (1,2)):return None
    factors,logcap=family.review.support(family.shapes(T),T,l,r,head)
    v0=B(T).log();delta=2/((v0/2).exp()*v0);tail=B('1.52')/(T*v0)
    assert B(2+108*(16+156+25001)/4).hi<(B(45).exp()/16).lo
    vl=B('.74100596')*(-delta).exp()/v0
    assert (6*25001*108*(1+B(108)/B(4600).log())*(-B(90)).exp()/(4*vl)).hi<B('1e-12').lo
    assert factors<=16 and logcap<128
    vol=B('.742')/v0;th=B(T)-B('1.95')*(v0/2).exp()
    rho=lambda t:B('.12')*t*(-t/2).exp()
    with patch.object(family.common,'hull',family.single.fast_hull):
        basic,parts=family.common.ordinary(l,r,b,T,coeff,box(root),RC,vol,th,tail+rho(box(b*l)))
    v=box(u*r-(r-l)/2)
    assert v.lo>v0.hi
    M=box(min([coeff[-1][0],*(coeff[idx][0] for _,upper,idx in parts if upper.hi>=v.lo)]))
    refund=M*(1-box(u)*(box(b)/box(u)).log()/box(b-u))-mass*(rho(box(b*l))+rho(box(u*l)))
    M_end,A_end,C_end=map(box,coeff[-1]);width=box((b-u)*l)
    refund+=6*box(sigma)*(box((b-F(1,2))*r)).exp()*(A_end+C_end/box(b*r))*(1-(1-(-width).exp())/width)
    assert (B(3)/5*(1+M_end*((box(b*r)/v0).log()+tail+rho(box(b*l)))/(2*vl))).hi<B(2).lo
    square=(B(9)/64*tail+12*box(-F('.3')*l).exp()+B('.22')*box(-F('.2')*l).exp()
            +3*box(l)/(4*(box(u*l).exp()-1)))/vl+B('1e-8')
    assert square.hi<B('.00007').lo
    answer=[]
    for L,initial in zip((l,r),basic):
        L=box(L);az=box(a)*L
        assert az.hi<=v0.lo
        answer.append(F(((initial*vol+refund/2-B('.000070000001')*vol)*az/B('.742')).lo))
    return T,answer,len(parts)


def run(l,r):
    l,r=F(l),F(r)
    for head in (17,19,23,29,31):
        result=data(l,r,head)
        if result is None:continue
        T,ordinary,parts=result
        # The right-hand bound at a common physical point uses the same
        # freeze as this interval, unless a separate check is made at 105.
        net=[float(o-F(switched(t,90 if r<=105 else 105 if l>=105 else None).hi)) for t,o in zip((l,r),ordinary)]
        print('range',float(l),float(r),T,head,parts,'ordinary',*[float(f) for f in ordinary],'net',*net,flush=True)


@cache
def left_cap(L):
    x=raw.exp(a*L)
    assert raw.lo(x).__floor__()==raw.hi(x).__floor__()
    return raw.lo(x).__floor__()


def separate(L,C,head,details=False):
    # Price the physical root to floor(N^a) and the upper weights only to C.
    # This first endpoint test retains the existing finite coefficient prices.
    T=left_cap(L)
    assert C<=T
    actual,star,_=family.getdata(T,head,False)
    _,_,menu,starts,ii,jj=family.prepare(L,L,C,head,False)
    prices=menu[ii:jj+1]
    if any(prices[-1][k]!=min(row[k] for row in prices) for k in (1,2)):return None
    v0=B(T).log();az=box(a*L);tail=B('1.52')/(T*v0);V=B('.742')/v0
    theta=B(T)-B('1.95')*(v0/2).exp()
    rho=lambda z:B('.12')*z*(-z/2).exp()
    with patch.object(family.common,'hull',family.single.fast_hull):
        es,cells=family.common.ordinary(L,L,b,T,prices,box(actual),star,V,theta,tail+rho(box(b*L)))
    start=box(u*L)
    last_m,last_a,last_c=map(box,prices[-1])
    ramp=box(min([prices[-1][0],*(prices[i][0] for _,q,i in cells if q.hi>=start.lo)]))
    refund=ramp*(1-box(u)*(box(b)/box(u)).log()/box(b-u))-box(prices[0][0])*(rho(box(b*L))+rho(start))
    width=box((b-u)*L)
    refund+=6*box(sigma)*box((b-F(1,2))*L).exp()*(last_a+last_c/box(b*L))*(1-(1-(-width).exp())/width)
    # T and N^a have the same prime divisors below them.
    answer=es[0]+refund/(2*V)-B('.000070000001')
    if details:
        # Signed root loss uses 1 as the true survival ratio. Ratio diagnostics
        # below use the conservative volume upper bound of the physical formula.
        print('root/head',T,head,'principal',float((box(actual)/V).lo),'spectral',
              float((6*box(sigma)*box(star)*(-box(L)/2).exp()/V).hi),flush=True)
    return F(answer.lo)


if __name__=='__main__':
    with core.source(),patch.object(family.c0.s,'rank_bounds',lambda t:family.review.alternative_rank(t,'dusart','prefix')):
        if '--separate' in argv:
            for text in argv[2:]:
                start,L=map(F,text.split(','))
                for head in ((17,23,29) if L<100 else (23,29,31)):
                    v=separate(L,left_cap(start),head,details=True)
                    if v is not None:
                        print('separate',float(start),float(L),head,'ordinary',float(v),'net',float(v-F(switched(L).hi)),flush=True)
        else:
            for row in zip(argv[1::2],argv[2::2]):run(*row)
