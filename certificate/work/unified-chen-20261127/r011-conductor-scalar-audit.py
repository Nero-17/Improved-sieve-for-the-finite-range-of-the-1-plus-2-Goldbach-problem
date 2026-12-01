"""Current W4 switched prices from the 362 normalization, with scalar decay."""
from contextlib import ExitStack
from decimal import Decimal,ROUND_CEILING,ROUND_FLOOR
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import isqrt
from unittest.mock import patch

import sys
arith=import_module("r005-center-ramp-check")
B=arith.Bound
def rq(x):
    v=Q(x)
    return B(v.numerator)/v.denominator
def root(x):
    return (B(x).log()/2).exp()
def square(x):
    return x*x
def rho(x):
    return B(".12")*x*(-x/2).exp()
def ceil10(x):
    return x.hi.quantize(Decimal("1e-10"),rounding=ROUND_CEILING)
def floor10(x):
    return x.lo.quantize(Decimal("1e-10"),rounding=ROUND_FLOOR)

a,c,b,w,eta=map(rq,(Q(3,32),Q(31,96),Q(65,192),Q(19,80),Q(1,80)))
tau=1/(99*B(101).log())
z=(1-a)/4
frequency_caps={90:("118.360898",".6921829"),105:("144.774343",".7812245")}
spectral_caps={90:(".002669583",".006861921"),105:(".000381133",".004003763")}


def locals_(L):
    Rlog=w*L-4
    U=a*L
    epsilon=arith.larger(2*(-U/2).exp()/U,B(".000222"))
    E=(1/(a*(U.exp()-2))).exp()/square(1-1/((U-eta).exp()-2))
    return Rlog,epsilon,E


def principal(L):
    rr,eps,E=locals_(L)
    return B("1.78108")*a*E*(B(".27629")*L-B("1.345"))/((1-eps)*(rr+B("2.535")))+B("1e-58")


def base_hat(lo,A,hi,slack,rise,fall,s):
    H=((hi+slack)/A).log()+rise/(2*lo)+fall/(2*hi)
    C=2/A
    D=2/(rise*lo)+2/(fall*hi)+2/(A*A)
    assert (H*D-C*C).lo>0
    residual=H*(-lo/2).exp()/(1-(-2*lo).exp())
    residual+=(((hi+slack+fall)/lo).log()+rho(lo/2)+rho(hi/2))/2
    residual+=(2*s+B(105).log())*(-lo/2).exp()/lo
    residual+=(B(1) if lo.lo>=B("13.9").hi else rq(Q(7,6)))*(-lo/6).exp()
    return H,C,D,residual


def hats(s,lowell,highell):
    y=(1-a-c)*s
    dx=(b-c)*s
    u=(1-a)*s/2
    point=[]
    for start,flat,slack,rise,fall,v,g in (
            (c*s,b*s,eta,dx,dx,".7","7.322"),(u,u,eta,B(".2"),dx,"1","1.326")):
        H,C,D,extra=base_hat(start,flat,y,slack,rise,fall,s)
        v=B(v)
        q=arith.larger(H*(v*v+square(C/H)),D*(1+square(v*C/D)))/(2*v)
        point.append((extra+B(g)*q,q))
    short_floor=a*s-eta
    upper=(1-2*c)*s
    H,C,D,extra=base_hat(short_floor,a*s,upper,0,eta,B(1),s)
    harm=(upper/short_floor).log()+rho(short_floor)+rho(upper)
    beta=arith.smaller(B(1),4*(1+B("1.5")/short_floor)/((1-2/short_floor)*upper*harm))
    longharm=((u+eta/2+B(".2"))/(c*s)).log()+3*rho(c*s)+rho(u+eta/2+B(".2"))-2*(b-c)/(3*b)
    J=C*(2+(H*D/(C*C)).log())/B("3.14159")
    Q0=extra+J*(lowell+B(".2")+(4+D/C).log())+C/B("3.14159")
    t=B(9)/(2*s)
    h,q=point[0]
    point_long=h+q*(lowell+B("4.72").log())
    assert (point_long/q-2/t).lo>0
    cheap=B(".25457")/4*square(point_long)*(Q0/(1-t)+t*J/square(1-t))
    expensive=B(".25457")/4*root(harm*longharm)*sum(
        (h+q*(highell+B("9.44").log()) for h,q in point),B(0))
    return cheap,expensive,beta


def euler():
    primes=[p for p in range(11,101) if all(p%d for d in range(2,isqrt(p)+1))]
    for endpoint,k,expected in [(31,B(".01"),"1.252"),(101,tau,"1.655")]:
        value=B(1)
        for p in primes:
            if p<endpoint:
                value*=arith.larger(B(1),rq(Q(p-1,p-2))*(-k*B(p).log()).exp())
        assert value.hi<B(expected).lo
        print("Euler",endpoint,value.hi)
    assert (100*rq(Q(30,29)).log()).hi<B(31).log().lo


def frozen(s):
    Rlog,eps,E=locals_(s)
    R=Rlog.exp()
    F=B(".8")*(z*s).exp()
    H=rq(Q(8,35))*(Rlog+B("2.547"))+rq(Q(106,35))/R
    fmin=F/root(105*R)
    span=3*Rlog/2+B(105).log()/2-F.log()
    ell=F.log()+(B(105).log()+Rlog)/2
    ell1=B(105).log()+2*Rlog
    T3,T1,beta=hats(s,ell,ell1)
    assert T3.hi<B(frequency_caps[s][0]).lo and T1.hi<B(frequency_caps[s][1]).lo
    normalization=362*a*s*s*(-rq(Q(s,2))).exp()*E/((1-eps)*square(Rlog+B("2.535")))
    A=B(".242")*B("1.032")*(rq(Q(1,198))).exp()+1420*(rq(Q(1,18))).exp()*H*H/R
    fixed=B(".242")*A+rq(Q(9,5))*1420*rq(Q(1,9)).exp()*H*H/R
    length=rq(Q(9,5))*rq(Q(17,225))*rq(Q(1,6)).exp()*H*H*H
    length*=beta*((1-2*c)*s).exp()/(2*R*R)*(B(".242")*span+1420*H/fmin)
    low=normalization*B(".229")*B(".158")*B("1.655")*(tau*s).exp()*F*root(R)*H
    high=normalization*R*R*(tau*s).exp()*root(2*B("1.252")*(Rlog/100).exp()*A*(fixed+length/2))
    full=spectral_caps[s]
    assert (low*T3).hi<B(full[0]).lo and (high*T1).hi<B(full[1]).lo
    assert (low*B(frequency_caps[s][0])).hi<B(full[0]).lo
    assert (high*B(frequency_caps[s][1])).hi<B(full[1]).lo
    print("frequency",s,T3.hi,T1.hi,"low, high",(low*T3).hi,(high*T1).hi,
          "using just the two printed frequency caps",(low*B(frequency_caps[s][0])).hi,
          (high*B(frequency_caps[s][1])).hi)
    hr=w/(Rlog+B("2.547"))
    lowrate=rq(Q(1,2))-z-w/2-tau-hr-3*(z+w/2)/ell
    highrate=rq(Q(1,2))-2*w-tau-w/200-2*w/ell1
    lrate=2*w-(1-2*c)-3*hr-(3*w/2-z)/span
    assert (2*hr).hi<w.lo and hr.hi<(z-w/2).lo
    assert lowrate.lo>B(".105").hi
    assert highrate.lo>B(".0095" if s==90 else ".0114").hi
    if s==90:
        assert (length/2-fixed).lo>0 and lrate.lo>B(".06").hi
        assert ((1+B("-.9").exp())/2).hi<B("-.315").exp().lo
    else:
        assert lrate.lo>0
    print("length, B",s,(length/2).lo,fixed.hi,"length fraction",(length/(2*fixed)).lo,
          "d_low,d_high,d_len",lowrate.lo,highrate.lo,lrate.lo)


ordinary_rows=(
    ("90","94",".2086628772",".2069859834"),
    ("94","98.5",".2074099067",".2050792540"),
    ("98.5","102",".2046240457",".2038352690"),
    ("102","105",".2039409954",".2030485567"),
    ("105","108",".2025682978",".2012547184"),
    ("108","120",".20123515",".20055646"),("120","140",".20073201",".20035413"),
    ("140","155",".20215111",".20225226"),("155","4600",".19971352",".19971352"))


def switched(L,s):
    L=B(min(155,L))
    lo,hi=map(B,spectral_caps[s])
    return principal(L)+lo*(B("-.105")*(L-s)).exp()+hi*(B("-.020" if s==90 else "-.0114")*(L-s)).exp()


def ordinary10():
    """Reassemble the ten no-spectral-refund endpoints on true fixed-shape intervals."""
    lowaudit=import_module("r011-telescoped-low-audit")
    raw=lowaudit.raw
    I,log,ln,ex=raw.I,raw.log,raw.log_interval,raw.check.exponential
    S=Q(300,193)
    a0,b0,u0=Q(3,32),Q(65,192),Q(31,96)
    rho0=lambda v:Q(".12")*v*raw.exp(-v/2)
    def opt(q,cap):
        allowed=sorted({p for p in (*raw.small,*raw.table,5500,cap) if p<=cap})
        tiny=[p for p in raw.small if p<=cap]
        x=8*Q(3,2)**q
        last=min(allowed,key=lambda n:(abs(n-min(x,cap)),n))
        def nearest_radical(t,offset,mult,points):
            for x1,x2 in pairwise(points):
                mid=Q(x1+x2,2)-offset
                if mid>=0 and t*mult*mult<=mid*mid:
                    return x1
            return points[-1]
        inside=min(last,nearest_radical(x,5 if q<10 else 0,1,allowed))
        hd=min(inside,nearest_radical(inside,Q(1,2) if q<10 else 0,2 if q<10 else Q(19,20),tiny))
        return hd,inside,last,(4,3,0) if q<10 else (6,3,2)
    with ExitStack() as stack:
        poisoned={k:(n,mass,None) for k,(n,mass) in raw.table.items() if k>179}
        stack.enter_context(patch.object(raw.loc.paper,"paper_moments",poisoned))
        stack.enter_context(patch.object(raw.loc.paper,"paper_prefix",raw.raw))
        stack.enter_context(patch.object(raw.loc,"moments",raw.moments))
        stack.enter_context(raw.ordinary.pricing(kind="compact",marks="tanall"))
        stack.enter_context(patch.object(raw.center.c0.s,"rank_bounds",
            lambda v:raw.center.review.alternative_rank(v,"dusart","prefix")))
        spectrum=raw.ordinary.physical_spectrum(raw.m.marked,"1")
        def price(h,ii,tt,ds):
            if tt<=2971:
                return raw.ordinary.d.both.abc(h,ii,tt,ds)
            mean=raw.ordinary.physical_mean(h,ii,tt,ds,raw.center.c0.s.large_mass(tt))
            return mean,*spectrum(h,ii,tt,ds)
        for index,(left,right,ol,orr) in enumerate(ordinary_rows[:5]):
            l,r=Q(left),Q(right)
            x=raw.exp(a0*(l+Q(5,12)*(r-l)))
            c0=raw.lo(x).__floor__()
            assert c0==raw.hi(x).__floor__()
            w0=log(c0)
            upper=I(b0*r-(r-l)/2)
            jlast=(25,26,27,28,28)[index]
            jfirst=(7,7,8,8,8)[index]
            rows=[]
            for j in range(jlast,jfirst-1,-1):
                if j in (22,24):
                    continue
                mp,ap,cp=price(*opt(j,c0))
                rows.append(tuple(raw.ordinary.d.both.rounded(v) for v in (raw.hi(mp),ap,cp)))
            gates=[]
            for (mp,ap,cp),(mq,aq,cq) in pairwise(rows):
                assert mp<mq and ap>=aq and cp>=cq
                guide=l/2+log((mq-mp)/(S*((l+r)*(ap-aq)/8+cp-cq)))
                gates.append(raw.check.maxbox(w0,raw.check.minbox(upper,guide)))
            assert all(v.hi<=z0.lo or v==z0 for v,z0 in pairwise([w0,*gates,upper]))
            capgap=I("1.52")/(c0*w0)
            kappa=2*I(1)/(ex(w0/2)*w0)
            scale=I(".742")/w0
            theta=I(c0)-Q("1.95")*ex(w0/2)
            gammaG=lambda s:I(1)/(s-Q(8,5))
            root,_,star=price(23 if l<98 else 29,c0,c0,(5,))
            M0,A0,C0=rows[0]
            edge=I(u0*r-(r-l)/2)
            assert edge.lo>w0.hi
            coefs=[mp for (mp,_,_),g in zip(rows,[*gates,upper]) if g.hi>=edge.lo]
            assert all(g.hi<edge.lo or g.lo>=edge.hi for g in gates)
            refund=min(coefs)*(1-u0*log(b0/u0)/(b0-u0))-M0*(rho0(b0*l)+rho0(u0*l))
            boundary=2*star-A0*theta-C0*(theta/w0+c0*(gammaG(w0)-I(1)/w0))
            for L,check in ((l,ol),(r,orr)):
                vs=[w0]+[g+(L-l)/2 for g in gates]+[I(b0*L)]
                xs=[I(c0)]+[ex(v) for v in vs[1:]]
                cost=M0*(ln(I(b0*L)/w0)+capgap+rho0(b0*l))
                layers=I(0)
                for j,((s1,s2),(x1,x2)) in enumerate(zip(pairwise(vs),pairwise(xs))):
                    mp,ap,cp=rows[j]
                    if j:
                        layers+=I(mp-rows[j-1][0])/(1-ex(-gates[j-1]))
                    if s1==s2:
                        continue
                    assert s1.hi<s2.lo
                    cost+=layers*ln(s2/s1)
                    spectral_piece=ap*(x2-x1)+cp*(x2*gammaG(s2)-x1*gammaG(s1))
                    cost+=raw.check.times_exp(S*spectral_piece,-L/2)
                lower_endpoint=(c0-theta)*(A0+I(C0)/w0)+2*star
                cost+=raw.check.times_exp(S*(lower_endpoint+raw.check.maxbox(I(0),-boundary)),-L/2)
                extra=M0*(raw.check.maxbox(I(0),ln(I(a0*L)/w0))+kappa+capgap)
                extra+=raw.check.times_exp(S*(I(A0)+C0*(I(1)/(a0*L)+Q(3,2)/((a0*L)**2))),
                                          (a0-Q(1,2))*L)
                amount=(root-cost/2+(refund-extra)/2-(12*raw.exp(-L/2)+I(".000070000001"))*scale)
                rnd=floor10(raw.switch.rational(raw.lo(amount*a0*L/Q(".742"))))
                assert rnd==Decimal(check),(l,L,rnd,check)
                print("ordinary, principal refund only",l,L,c0,rnd)


def nets():
    byrow=[]
    for left,right,ol,orr in ordinary_rows:
        s=90 if Q(left)<105 else 105
        costs=[switched(Decimal(x),s) for x in (left,right)]
        upper=list(map(ceil10,costs))
        printed=min(Decimal(x)-s for x,s in zip((ol,orr),upper))
        exact=min((B(x)-v).lo for x,v in zip((ol,orr),costs))
        print("ends",left,right,upper,"gaps printed",printed,"direct",exact)
        byrow.append(printed)
    assert min(byrow[:5])==Decimal(".0000326149")
    assert min(byrow[5:])==Decimal(".0000130465")


if __name__=="__main__":
    euler()
    for s in 90,105:
        frozen(s)
    nets()
    ordinary10()
