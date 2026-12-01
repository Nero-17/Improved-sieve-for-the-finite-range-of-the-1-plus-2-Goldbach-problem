"""Test the common 430/632 family on central intervals with one smooth Abel bound."""
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from unittest.mock import patch
import math,sys

bridge=import_module("r011-central-one-abel")
single=import_module("r011-low-single-family")
common,pool,c0,review,m=bridge.common,bridge.pool,bridge.c0,bridge.review,bridge.m
B,box=common.B,common.box
a,b,u=bridge.a,bridge.b,bridge.u

@cache
def research_shapes(T,jmax=24,deep=False,extra=()):
    allowed=tuple(sorted({T,*common.direct.local.paper.small,*pool.windows.prefixes,*(a for a in extra if a<=T)}))
    heads=common.direct.local.paper.small
    out=[]
    for j in range(jmax+1):
        t=8*F(3,2)**j
        top=single.near(min(T,t),allowed)
        inner=min(top,single.radical(t,allowed,5 if j<=9 else 0))
        head=min(inner,single.radical(inner,heads,F(1,2) if j<=9 else 0,2 if j<=9 else F(19,20)))
        code=430 if j<=9 else 652 if deep and (inner**2<=3*T or (deep==2 and top<T)) else 632
        row=(head,inner,top,code)
        if row not in out:out.append(row)
    return tuple(out)

shapes=single.shared_shapes

@cache
def getdata(T,head,fiber):
    spec=pool.physical_spectrum(m.marked,"1")
    def price(h,i,t,J):
        if t<=2971:return c0.both.abc(h,i,t,J)
        return pool.physical_mean(h,i,t,J,c0.s.large_mass(t)),*spec(h,i,t,J)
    root,_,rootC=price(head,T,T,(5,))
    if fiber:rootC*=1-F(".06249")/(c0.sigma*m.upper(common.direct.grid.b_log_head(head)+5*c0.log(T)))
    raw=[]
    for h,i,t,J in shapes(T):
        p,A,C=price(h,i,t,tuple(map(int,str(J))))
        p,A,C=[c0.both.rounded(v) for v in (m.upper(p),A,C)]
        if fiber:p,A,C=p,F(".2547")*A/c0.sigma,max(F(0),(F(".2547")*C-F(".2933")*A)/c0.sigma)
        raw.append((p,A,C))
    return m.lower(root),rootC,raw

def prepare(l,r,T,head,fiber):
    root,RC,raw=getdata(T,head,fiber)
    stack,starts=single.envelope(raw,F(l),F(r))
    Z=6*common.sigma*T*(-box(l)/2).exp()
    Y=6*common.sigma*((b-B(".5"))*box(r)).exp()
    assert all(not (F(Z.lo)<=v<=F(Z.hi) or F(Y.lo)<=v<=F(Y.hi)) for v in starts)
    i=max(0,sum(v<=F(Z.lo) for v in starts)-1)
    j=sum(v<F(Y.lo) for v in starts)-1
    return root,RC,stack,starts,i,j

def row(l0,r0,T,head,fiber,bl=0,br=0,extra_peak=False,details=False):
    l0,r0=F(l0),F(r0);l,r=box(l0),box(r0)
    root,RC,stack,starts,i,j=prepare(l0,r0,T,head,fiber)
    coeff=tuple(stack[max(0,i+bl):min(j+br+1,len(stack))])
    if coeff[-1][1]!=min(v[1] for v in coeff) or coeff[-1][2]!=min(v[2] for v in coeff):return None
    v0=B(T).log();delta=2/((v0/2).exp()*v0);tail=B("1.52")/(T*v0)
    rho=lambda x:B(".12")*x*(-x/2).exp()
    vol=B(".742")/v0
    theta=B(T)-B("1.95")*(v0/2).exp()
    M0,A0,C0=map(box,coeff[0])
    with patch.object(common,"hull",single.fast_hull):
        bas,parts=common.ordinary(l0,r0,F(65,192),T,coeff,box(root),RC,vol,theta,tail+rho(b*l))
    start=u*r-(r-l)/2
    if start.lo<v0.hi:return None
    ramp_price=box(min([coeff[-1][0],*(coeff[idx][0] for p,q,idx in parts if q.hi>=start.lo)]))
    refund=ramp_price*(1-u*(b/u).log()/(b-u))-M0*(rho(b*l)+rho(u*l))
    lastM,lastA,lastC=map(box,coeff[-1])
    width=(b-u)*l
    refund+=6*common.sigma*((b-B(".5"))*r).exp()*(lastA+lastC/(b*r))*(1-(1-(-width).exp())/width)
    vl=B(".74100596")*(-delta).exp()/v0
    assert (B(3)/5*(1+(lastM*((b*r/v0).log()+tail+rho(b*l))
                 +M0*(common.maximum(B(0),(a*r/v0).log())+delta+tail))/(2*vl))).hi<B(2).lo
    sq=(B(9)/64*tail+12*(B("-.3")*l).exp()+B(".22")*(B("-.2")*l).exp()+3*l/(4*((u*l).exp()-1)))/vl+B("1e-8")
    assert sq.hi<B(".00007").lo
    assert (B(".5")*vl*a*l/B(".742")).lo>B(".47").hi
    factors,lc=review.support(shapes(T),T,l0,r0,head)
    assert factors<=16 and lc<100
    assert 2+F(108,4)*(16+F(108)/m.lower(c0.log(2))+21183)<m.lower(c0.exp(45))/16
    assert (6*21183*108*(1+B(108)/B(5166).log())*(B(-90)).exp()/(4*vl)).hi<B("1e-12").lo
    out=[]
    for base,L in zip(bas,[l,r]):
        extra=M0*(common.maximum(B(0),(a*L/v0).log())+delta+tail)
        if extra_peak:
            peak=2*a*((1/(2*a)-1)*(1-2*a).log()).exp()
            extra+=6*common.sigma*(-v0/(2*a)).exp()*(A0+C0/v0)*(T*peak+B("1.95")*(v0/2).exp())
        else:
            extra+=6*common.sigma*((a-B(".5"))*L).exp()*(A0+C0*(1/(a*L)+B("1.5")/(a*a*L*L)))
        converted=(base*vol-extra/2+refund/2-B(".000070000001")*vol)*a*L/B(".742")
        out.append(converted.lo)
    def sw(L):
        if l0<105:return F(".2089453831")+(F(".2039548907")-F(".2089453831"))*(L-90)/15
        return F(".2014851661")+(F(".2010825331")-F(".2014851661"))*(L-105)/3
    net=min(F(v)-sw(x) for v,x in zip(out,(l0,r0)))
    if details:return net,out,len(parts),factors,lc
    return float(net),*[float(v) for v in out],len(parts),bl,br
def run(l,r,shift,fiber,head=None):
    l,r=F(l),F(r)
    T=m.lower(c0.exp(F(3,32)*(l+shift))).__floor__()
    hd=head or (23 if l==90 else 29)
    results=[]
    for left in (-2,-1,0,1):
        for right in (-1,0,1):
            v=row(l,r,T,hd,fiber,left,right)
            if v:results.append(v)
    print(l,r,T,hd,fiber, max(results) if results else None,flush=True)
    return results
if __name__=="__main__":
    args=sys.argv[1:]
    with pool.pricing(kind="compact",marks="tanall"),patch.object(
          c0.s,"rank_bounds",lambda x:review.alternative_rank(x,"dusart","prefix")):
        if args==["--five"]:
            ends=tuple(map(F,("90","94","98.5","102","105","108")))
            for l,r in zip(ends,ends[1:]):
                T=m.lower(c0.exp(F(3,32)*(l+F(5,12)*(r-l)))).__floor__()
                head=23 if l<98 else 29
                net,ordinary,count,factors,logcap=row(l,r,T,head,False,details=True)
                assert net>F(".00035276")
                print(l,r,T,head,*[str(x)[:19] for x in ordinary],
                      "net",str(float(net))[:17],"lines",count,flush=True)
        elif args:
            run(F(args[0]),F(args[1]),F(args[2]),('--fiber' in args))
        else:
            for l in range(90,108,3):
                T=m.lower(c0.exp(F(3,32)*(l+F(6,5)))).__floor__()
                head=23 if l==90 else 29
                net,ordinary,count,factors,logcap=row(l,l+3,T,head,False,details=True)
                assert net>F(".00047676")
                print(l,T,head,*[str(x)[:17] for x in ordinary],
                      "net",str(float(net))[:16],"lines",count,flush=True)
