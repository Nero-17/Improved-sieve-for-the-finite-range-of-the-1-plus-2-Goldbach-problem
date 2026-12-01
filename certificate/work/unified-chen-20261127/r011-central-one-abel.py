"""The same decreasing-kernel estimate with the central slope and the extra half mark."""
from importlib import import_module
from fractions import Fraction as F
from unittest.mock import patch

common=import_module("r011-low-one-abel")
pool=import_module("r011-low-common-product")
B,box,maximum=common.B,common.box,common.maximum
g,review,m=pool.windows,pool.review,pool.m
c0=review.central
a,b,u=map(box,[F(3,32),F(65,192),F(31,96)])
def row(l0):
    l0,r0=F(l0),F(l0+3)
    l,r=box(l0),box(r0)
    T=m.lower(c0.exp(F(3,32)*(l0+F(6,5)))).__floor__()
    head=23 if l0==90 else 29
    v0=B(T).log()
    delta=2/((v0/2).exp()*v0)
    tail=B("1.52")/(T*v0)
    rho=lambda x:B(".12")*x*(-x/2).exp()
    vol=B(".742")/v0
    vl=B(".74100596")*(-delta).exp()/v0
    spec=pool.physical_spectrum(m.marked,"1")
    def price(h,i,t,orders):
        if t<=2971:return c0.both.abc(h,i,t,orders)
        # Bounds on the tail first moment are exactly those in the manuscript.
        moment=c0.s.large_mass(t)
        return pool.physical_mean(h,i,t,orders,moment),*spec(h,i,t,orders)
    root,_,RC=price(head,T,T,(5,))
    prices=[]
    shapes=g.numeric(g.three_rules(),T)
    for h,i,t,digs in shapes:
        p,A,C=price(h,i,t,tuple(map(int,str(digs))))
        prices.append(tuple(c0.both.rounded(v) for v in (m.upper(p),A,C)))
    # All these supports obey the old secondary allowance; a looser cap suffices.
    factors,logcap=review.support(shapes,T,l0,r0,head)
    assert factors<=16 and logcap<128
    assert 2+F(108,4)*(16+F(108)/m.lower(c0.log(2))+21084)<m.lower(c0.exp(45))/16
    coeff=sorted(prices)[:-1]
    M0,A0,C0=map(box,coeff[0])
    # Büthe's theorem 2 (1.6), applicable from 1423.
    theta=B(T)-B("1.95")*(v0/2).exp()
    bas,parts=common.ordinary(l0,r0,F(65,192),T,coeff,box(m.lower(root)),RC,
                               vol,theta,tail+rho(b*l))
    # All v in the ramp are at least its left edge at the right L endpoint.
    start=u*r-(r-l)/2
    ramp_prices=[coeff[idx][0] for p,q,idx in parts if q.hi>=start.lo]
    ramp_price=box(min([coeff[-1][0],*ramp_prices]))
    assert start.lo>=v0.hi
    refund=ramp_price*(1-u*(b/u).log()/(b-u))-M0*(rho(b*l)+rho(u*l))
    pole=B(3)/5*(1+(box(coeff[-1][0])*((b*r/v0).log()+tail+rho(b*l))
            +M0*(maximum(B(0),(a*r/v0).log())+delta+tail))/(2*vl))
    assert pole.hi<B(2).lo
    sq=(B(9)/64*tail+12*(B("-.3")*l).exp()+B(".22")*(B("-.2")*l).exp()
        +3*l/(4*((u*l).exp()-1)))/vl+B("1e-8")
    assert sq.hi<B(".000070").lo
    out=[]
    for base,L in zip(bas,[l,r]):
        first=M0*(maximum(B(0),(a*L/v0).log())+delta+tail)
        first+=6*common.sigma*((a-B(".5"))*L).exp()*(A0+C0*(1/(a*L)+B("1.5")/(a*a*L*L)))
        v=(base*vol-first/2+refund/2-B(".000070000001")*vol)*a*L/B(".742")
        out.append(v)
    if l0<105:
        sw=lambda X:B(".2089453831")+(B(".2039548907")-B(".2089453831"))*(X-90)/15
    else:
        sw=lambda X:B(".2014851661")+(B(".2010825331")-B(".2014851661"))*(X-105)/3
    gaps=[v-sw(L) for v,L in zip(out,(l,r))]
    print(l0,int(T),len(parts),*[str(v.lo)[:19] for v in out],
          "net",str(min(v.lo for v in gaps))[:19],flush=True)
    assert min(v.lo for v in gaps)>B(".00012").hi

if __name__=="__main__":
    with pool.pricing(kind="compact",marks="tanall"),patch.object(
            c0.s,"rank_bounds",lambda x:review.alternative_rank(x,"dusart","prefix")):
        for L in range(90,108,3):row(L)
