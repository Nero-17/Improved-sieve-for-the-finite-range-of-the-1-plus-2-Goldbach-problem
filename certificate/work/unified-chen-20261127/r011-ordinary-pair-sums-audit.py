"""Ordinary physical-gate prices reconstructed from differences of endpoint functions."""
from contextlib import ExitStack
from decimal import Decimal, ROUND_FLOOR
from fractions import Fraction as Q
from importlib import import_module
from itertools import pairwise
from unittest.mock import patch

low = import_module("r011-telescoped-low-audit")
radial = import_module("r011-low-radial-tangent-audit")
raw = low.raw
B, from_fraction = raw.B, raw.switch.rational
central = import_module("r011-ordinary-pair-sums")

def interval(x):
    if isinstance(x, B):
        return x
    if hasattr(x, "hi") and hasattr(x, "lo"):
        return B(from_fraction(raw.lo(x)).lo,from_fraction(raw.hi(x)).hi)
    return from_fraction(x)

def pos(x):
    return B(max(0,x.lo),max(0,x.hi))

def rho(x):
    return B(".12")*x*(-x/2).exp()

def floor10(x):
    return x.lo.quantize(Decimal("1e-10"),rounding=ROUND_FLOOR)


def direct(point,left,right,beta,cap,prices,theta,count,star,root,gap,yerror):
    length,l,r,b = map(interval,(point,left,right,beta))
    w, sigma = B(cap).log(),B(300)/193
    masses,absolute,log_cond = (list(map(interval,x)) for x in zip(*prices))
    cuts = []
    last = (b*r-(r-l)/2).exp()
    for i in range(len(prices)-1):
        x=(masses[i+1]-masses[i])*(l/2).exp()
        x/=sigma*((r+l)*(absolute[i]-absolute[i+1])/8+log_cond[i]-log_cond[i+1])
        cuts.append(raw.switch.arithmetic.larger(B(cap),raw.switch.arithmetic.smaller(x,last)))
    assert all(a.lo<=b0.hi for a,b0 in pairwise(cuts))
    upper=(b*length).exp()
    ends=[c*((length-l)/2).exp() for c in cuts]+[upper]
    assert max(x.hi for x in ends) < B(10**19).lo
    times=[x.log() for x in ends]
    # These differences telescope. No estimate is asserted for an individual
    # difference of two approximating prime-counting functions.
    reciprocal=[(b*length/w).log()+gap]
    error=raw.switch.arithmetic.larger(yerror,B(".0000106"))
    for cut,time in zip(cuts,times):
        reciprocal.append(((b*length/time).log()+error)/(1-1/cut))
    reciprocal.append(B(0))
    total=sum((p*(a-b0) for p,(a,b0) in zip(masses,pairwise(reciprocal))),B(0))
    theta_prefix=[theta,*ends]
    pi_prefix=[count,*[x/t*(1+B("1.5")/t) for x,t in zip(ends,times)]]
    spectral=2*star+sum((a*(right-left) for a,(left,right)
                         in zip(absolute,pairwise(theta_prefix))),B(0))
    spectral+=sum((c*(right-left) for c,(left,right)
                  in zip(log_cond,pairwise(pi_prefix))),B(0))
    balance=2*star-absolute[0]*theta-log_cond[0]*count
    total+=sigma*(-length/2).exp()*(spectral+pos(-balance))
    return root-total/2,cuts,balance


def stages():
    bs=(Q(3,32),Q(65,192),Q(31,96))
    a,b,u=map(interval,bs)
    low_rows = [(i,*map(Q,raw.switch.rows[i][:2]),head) for i,head in enumerate((7,7,7,17,23))]
    low_rows.extend(((5,Q(80),Q(85),13),(5,Q(85),Q(90),23)))
    for index,(i,l,r,head) in enumerate(low_rows):
        l0,r0,beta,cap,w,M,A,C,_,root,star,theta,volume,gap,*_=low.data(i,head)
        bl=interval(beta*l0)
        error=2*(-bl/2).exp()/bl
        if beta*r0>Q("18.42"):
            error=raw.switch.arithmetic.larger(error,rho(B("18.42")))
        if i==5:
            error=rho(bl)
        prices=list(zip(M,A,C))
        lower=[]
        for L in (l,r):
            result,_,balance=direct(L,l0,r0,beta,cap,prices,interval(theta),interval(raw.raw(cap,0))+1,
                                    interval(star),interval(root),interval(gap),error)
            lower.append(floor10(result/interval(volume)-12*(-interval(L)/2).exp()))
        sl,sr=map(Decimal,radial.published_upper[index])
        sq=raw.switch.rows[i][7]
        if lower[1]<lower[0] and sr<sl:
            net=min(lower)-max(sl,sr)-Decimal(sq)-Decimal("1e-12")
        else:
            net,_=low.net(l,r,*lower,(sl,sr),sq)
        print("low",l,r,*lower,"net",net,"root balance",balance.lo)
        assert net > Decimal((".00060181",".00175895",".00117910",".00127788",
                              ".00039832",".00148467",".00055969")[index])
    centers=[(".2080281326",".2061333805"),(".2061333805",".2045334850"),
             (".2045334850",".2035606785"),(".2035606785",".2028642636"),
             (".2016130997",".2012221035")]
    for index,(l,r) in enumerate(pairwise(map(Q,(90,94,"98.5",102,105,108)))):
        cap,w0,root,star,prices,_,_=central.getcentral(l,r)
        w,root,star=map(interval,(w0,root,star))
        head=23 if l<98 else 29
        theta=B(cap)-B("1.95")*(w/2).exp()
        count=B(cap)/w*(1+1/w)
        caperror=B("1.52")/(cap*w)
        yerror=rho(b*interval(l))
        o,q=prices[0][0],prices[0][1:]
        V=B(".742")/w
        lower=[]
        for L in (l,r):
            result,cuts,balance=direct(L,l,r,bs[1],cap,prices,theta,count,star,root,
                                       caperror+yerror,yerror)
            length=interval(L)
            boundary=interval(u*interval(r)-(interval(r)-interval(l))/2)
            remain=[j for j,x in enumerate(cuts) if x.log().hi>=boundary.lo]+[len(prices)-1]
            assert all(x.log().hi < boundary.lo or x.log().lo > boundary.hi for x in cuts)
            floor=interval(min(prices[j][0] for j in remain))
            assert boundary.lo>w.hi
            H=floor*(1-u*(b/u).log()/(b-u)-rho(u*interval(l))-rho(b*interval(l)))
            extra=interval(o)*(pos((a*length/w).log())+2/((w/2).exp()*w)+caperror)
            extra+=B(300)/193*((a-B(".5"))*length).exp()*(
                interval(q[0])+interval(q[1])/(a*length)*(1+B("1.5")/(a*length)))
            val=(result+(H-extra)/2-(12*(-length/2).exp()+B(".000070000001"))*V)
            lower.append(floor10(val*a*length/B(".742")))
        net=min(O-Decimal(S) for O,S in zip(lower,centers[index]))
        print("central",l,r,head,cap,*lower,"ramp mass",floor.lo,"net",net)
        # Physical ordinary values strictly exceed their floors and switched
        # prices are strictly below their printed ceilings.
        assert net>=Decimal((".00074532",".00062562",".00018147",".00025700",".00010010")[index])


if __name__=="__main__":
    with ExitStack() as st:
        st.enter_context(patch.object(raw.loc.paper,"paper_prefix",raw.raw))
        st.enter_context(patch.object(raw.loc,"moments",raw.moments))
        st.enter_context(raw.ordinary.pricing(kind="compact",marks="tanall"))
        st.enter_context(patch.object(raw.center.c0.s,"rank_bounds",
                         lambda x:raw.center.review.alternative_rank(x,"dusart","prefix")))
        stages()
