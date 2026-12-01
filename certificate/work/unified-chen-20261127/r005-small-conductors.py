"""Scalar bounds for fixed small prefix conductors at L=200,201,250,275."""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from math import prod
import sys
here=Path(__file__).parent
sys.path.insert(0,str(here.parent/'our-proof-chen-source'/'certificate'))
from bounds import I,SCALE,Interval,log,exp,exp_times,as_text
def up(v):return Q(I(v).hi,SCALE)
def root(v):
    w=I(v);return Interval(isqrt(w.lo*SCALE),isqrt(w.hi*SCALE)+1)
def rho(t):return Q('.12')*t*exp(-t/2)
def window(A,B,eta):
    u=A-eta
    H=log(B/A)+eta/(2*u)+eta/(2*B)
    C=2/A;D=2/(eta*u)+2*(B+eta)/(eta*B**2)+2/A**2
    d=min(max(up(I(C*C)/H+H*al**2),D+C*C*al**2/D)/(2*al)
          for al in [Q(k,4) for k in range(5,11)])
    c=Q('.2')*d+H*exp(-u/2)/(1-exp(-2*u))
    c+=(log((B+eta)/u)+rho(u/2)+rho((B+eta)/2))/2+Q('.22')
    return up(c),d
def fejer_window(A,B,eta,m):
    u=A-eta
    H=up(log(B/A)+eta/(2*u)+eta/(2*B))
    C=2/A;D=2/(eta*u)+2*(B+eta)/(eta*B**2)+2/A**2
    V=Q(-((-D)//C));v0=Q('1.25');s=Q('.55');pi=Q('3.1415')
    def sinc(x):
        z=t=Q(1)
        for j in range(1,10):
            t*=-x*x/((2*j)*(2*j+1));z+=t
        assert 0<z<1 and 0<x<2
        return z
    assert C/H<s<2*pi/m
    A0=max(H/sinc(m*C/(2*H))**2,C/(s*sinc(m*s/2)**2))
    d0=max(2*C/pi,C*(v0/s+s/v0)/2)
    dc=up(C/pi*log(V/v0))
    central=(Q(7,3)-log(Q('6.28')))/m+2*Q('1.23')/m*(4*(exp(m/2)-1)/m-1)
    more=Q('.2')+log((V+Q('1.5'))/4)
    d=A0/m+d0+C+dc
    c=A0*central+Q('.2')*d0+(C+dc)*more+H*exp(-u/2)/(1-exp(-2*u))
    c+=(log((B+eta)/u)+rho(u/2)+rho((B+eta)/2))/2+Q('.22')
    return up(c),d
def weighted(L,x,eta,lo=None,band=False):
    if lo is None:lo=L
    a,b=Q('.0925'),Q('.305')
    J=(1-a)/2; U=(1-b)/2
    intervals=[(a,b),(b,J),(J,1-a-b),(b,U),(U,1-2*b)]
    cols=[fejer_window(al*lo,be*lo,eta,Q(7 if j<3 else 6))
          if band else window(al*lo,be*lo,eta) for j,(al,be) in enumerate(intervals)]
    ell=x*L+up(log(105*5000))
    mom=[Q('.255'),Q('.511'),Q('1.15'),Q('5.54')]
    value=Q(0)
    for w,idx in [(Q(1,4),(0,1,1)),(Q(1,2),(0,1,2)),(Q(1,6),(3,3,3)),(Q(1,2),(3,3,4))]:
        v=[1]
        for j in idx:
            c,d=cols[j]
            v=[t*(c+d*ell)+s*d for t,s in zip(v+[0],[0]+v)]
        value+=w*sum(p*q for p,q in zip(mom,v))
    return value

def blocks():
    small=[11,13,17,19,23,29,31,37,41,43]
    s=sum((I(1)+I(p-2)/root(p))/(p-1) for p in small)
    a=Q('1.256')*root(5000)/log(5000)-I(14)/root(43)
    b=I('1.256')/log(5000)-Q(14,43)
    for l,r in [(43,100),(100,200),(200,500),(500,1000),(1000,2000),(2000,5000)]:
        a+=Q('1.256')*(root(r)-root(l))/log(l)
        b+=Q('1.256')*log(Q(r,l))/log(l)
    s+=a+Q(44,43)*b
    assert up(s)<Q('24.493')
    return up(2+s+s*s/2)

blk=blocks()
print('blocks including two anchors',float(blk))
def fee(lo,hi,x,eta,density=Q('.13')):
    # use the wheel-210 estimate for the one unabsorbed terminal group.
    norm=6*Q('.0925')/Q('.7397')*Q('2.5')*Q('.065')*(blk*density+1)
    v=weighted(hi,x,eta,lo)
    return exp_times(norm*hi**3*v,-(Q('.5')-x)*lo)
for lo,hi in [(200,201),(250,250),(275,275),(300,300)]:
    for x in map(Q,('.30','.32','.33','.34','.35','.36','.37','.38')):
        print(lo,hi,str(x),*[as_text(fee(Q(lo),Q(hi),x,eta),True,8)
                              for eta in map(Q,('.025','.05','.10'))])

def effective_blocks():
    ps=[n for n in range(2,252) if all(n%j for j in range(2,isqrt(n)+1))]
    def weight(p):
        dense=Q('.531')*prod(Q(n-1,n) for n in ps if n<=min(43,p))+Q('.00001')
        return dense*min(Q('.065'),up(I('.159')/log(p)))
    mass=s=I(0)
    for p in ps:
        if p<11:continue
        a=(I(1)+I(p-2)/root(p))/(p-1)
        mass+=a*(1+s)*weight(p)
        s+=a
    for u,v in [(251,500),(500,1000),(1000,2000),(2000,5000)]:
        q=Q('1.256')*root(v)/log(v)-root(u)/log(u)+Q('1.256')*(root(v)-root(u))/log(u)
        q+=Q(252,251)*(I('1.256')/log(v)-I(1)/log(u)+Q('1.256')*log(Q(v,u))/log(u))
        mass+=(q*(1+s)+q*q/2)*weight(u)
        s+=q
    return up(mass+Q('.065')*(Q('.13')+Q('.001')))

eff=effective_blocks()
assert eff<Q('.766')
print('weighted smooth and inducing factor',float(eff))
for L in map(Q,[200,210,215,220,225,230,235,240,250]):
    alpha=Q('.3475')
    norm=6*Q('.0925')/Q('.7397')*Q('2.5')*Q('.72')*eff
    print('refined',L,*[as_text(exp_times(norm*L**3*weighted(L,alpha,eta,band=True),
                                -(Q('.5')-alpha)*L),True,9)
                         for eta in map(Q,('.0025','.00625','.0125','.025','.05'))])
