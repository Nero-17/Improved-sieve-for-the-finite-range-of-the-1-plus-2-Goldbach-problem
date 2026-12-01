"""Directed low-range switching using prime moments and one small head."""
import ast
from fractions import Fraction as Q
from importlib import import_module
from itertools import pairwise
from pathlib import Path

m=import_module('r008-low-prime-moments')
outer=import_module('r006-outer-polynomial')
from bounds import I,as_text,exp,log,log_interval

here=Path(__file__).resolve().parent
source=ast.parse((here/'r004-small-wheel.py').read_text(encoding='utf-8'))
source.body=[f for f in source.body if isinstance(f,ast.FunctionDef) and f.name in ('rho','pair_error','spectral')]
kernel={'Q':Q,'I':I,'pairwise':pairwise,'root':m.root,'as_text':as_text,'exp':exp,'log':log,'upper':m.upper}
exec(compile(source,'R004 spectral and long-pair kernels','exec'),kernel)

cases=[
 ('44.5',52,'.35','4.45',11,0,83,293,'.194499785884','.188804640017','.00231022'),
 (52,60,'.35','5.19',17,0,179,1097,'.178370466517','.183871675095','.00231022'),
 (60,68,'.3525','5.89',29,0,359,2903,'.171969557276','.173166917075','.00079319'),
 (68,73,'.3525','6.5',37,0,661,6007,'.168911517711','.171762232836','.00061460'),
 (73,80,'.3475','6.85',13,113,941,10009,'.179670883352','.181493903214','.00055605'),
 (80,85,Q(65,192),8,13,151,2971,35000,'.195889673939','.202700771899','.000456093'),
 (85,90,Q(65,192),8,17,251,2971,70000,'.201555310973','.202954430234','.000455929')]

def three_prime_integral(L,beta,Z,gap,degree=9):
    Y,T=beta*L,(1-2*beta)*L
    assert degree%2==1 and (T-Z)/Y*(degree+1)/degree<1 and T<32
    plus=outer.poly_moments(L,Y,degree);minus=outer.poly_moments(L,Y,degree-1)
    deriv=outer.poly_moments(L,Y,degree,True)
    value=outer.integrate(plus,T,Z,T,0)-gap*outer.point(minus if gap>=0 else plus,T-Z)
    R=min(Q(18),T)
    value+=2*outer.integrate(deriv,T,Z,R,Q(1,2))
    if R<T:value+=Q('.12')*R*exp(-R/2)*outer.point(plus,T-R)
    return 3*value/(2*beta)

def switching_coefficients(head,middle,cap,top):
    mu,hi,s2,_,_,_=m.scalar(middle or head,top)
    if middle:
        e=m.signed(head,middle,4)
        bs=[sum(((-1)**i*e[i] for i in range(d+1)),I(0)) for d in range(5)]
        assert m.upper(e[1])+hi<2 and m.lower(bs[3]-hi*bs[2])>0 and m.lower(bs[2])>0
        g=bs[4]-mu*bs[3]+(mu*mu-s2)*bs[2]/2
    else:
        assert hi<1
        g=I(1-mu+(mu*mu-s2)/2)
    ratio=g*m.volume(head)/m.volume(cap)
    spec=[]
    for weighted in (False,True):
        w=m.marked(middle or head,top,2,weighted)
        if middle:
            u=m.marked(head,middle,4,weighted)
            total=m.zero
            for j in range(3):
                for i in range(5-j):total=m.add(total,m.times(u[i],w[j]))
        else:total=m.add(m.add(w[0],w[1]),w[2])
        v=m.times(m.head(head,weighted),total)
        spec.append((v[0]-1,v[1],v[2]))
    return ratio,spec

def mixed(lo,hi,ordinary,converted,square):
    ca,cb=map(m.upper,converted)
    a,b=ordinary;v=(hi-lo)/8
    t=1-exp(-v)
    best=I(min(a-ca,b-cb))
    if b>a and cb>ca:
        ratio=I(v*(cb-ca))/((b-a)*t)
        if m.lower(ratio)>1 and m.upper(ratio)<m.lower(exp(v)):
            inner=a-ca-I(cb-ca)/t+(b-a)/v*(1+log_interval(ratio))
            if inner.lo<best.lo:best=inner
        else:assert m.upper(ratio)<=1 or m.lower(ratio)>=m.upper(exp(v))
    return best-square-Q('1e-12')

def verify(case,quiet=False):
    l,r,beta,Z=map(Q,case[:4])
    head,middle,cap,top=case[4:8]
    oa,ob,square=map(Q,case[8:])
    assert 3*beta>1 and l/8>=2+Q(7,2)*(1-2*beta)/beta
    assert 1-2*beta-Z/r<=beta and beta*(beta-Q(1,8))*l>2*beta-Q(1,8)
    sm=m.scalar(2,cap)
    gap=m.lower(Q(1,2)+sm[0]-sm[5]-log(Z)-Q('.26157'))
    V=m.volume(cap)
    ratio,mom=switching_coefficients(head,middle,cap,top)
    kernel['log_moments']=lambda _:mom
    kernel['survival']=m.volume
    joint=kernel['pair_error'](l,r,beta*l,beta*r,Z,gap)
    qmass=log(((1-2*beta)*r+Q('.2'))/Z)+kernel['rho']((1-2*beta)*l+Q('.2'))-gap
    x=(1-2*beta-Z/r)/beta
    correction=m.scalar(cap,top)[5]*(log(1+x)/(1+x/2)/(4*beta)+joint/qmass)/V
    totals=[]
    for L in (l,r):
        main=(three_prime_integral(L,beta,Z,gap)+joint)*ratio
        assert m.upper(main*exp(r/(Z*(cap-1))))<Q(1,2)
        fee,_=kernel['spectral'](head,beta,Z/r,base=l,threshold=L,exact_volume=V)
        totals.append(main+correction+fee)
    net=mixed(l,r,(oa,ob),totals,square)
    if not quiet:
        print(l,r,'switch',*(as_text(x,True,11) for x in totals),
              'net',as_text(net,False,11),flush=True)
    return totals,net

if __name__=='__main__':
    for case in cases:verify(case)
