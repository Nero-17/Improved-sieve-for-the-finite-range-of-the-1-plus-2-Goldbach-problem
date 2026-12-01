"""A common geometric ordinary-sieve menu, with the single Abel estimate."""
from fractions import Fraction as F
from importlib import import_module
from unittest.mock import patch
from functools import cache
import sys

fiber=import_module("r010-low-character-fiber")
one=import_module("r011-low-one-abel")
product=import_module("r011-low-common-product")
d,m=fiber.d,fiber.m
B,box=one.B,one.box

switched_principal=(
    (".140131446517",".185503766736",".001946982627"),
    (".145677607526",".178341530934",".001300841356"),
    (".133778981870",".159696136506",".000750722006"),
    (".154272820707",".170475455235",".000362061959"),
    (".158333668444",".178353877876",".000311218974"),
    (".174741290941",".202897640715",".000117135203"))
switched_spectrum=(
    (".036298959",".000996483"),(".019825742",".000659321"),
    (".030260789",".000784275"),(".000766663",".000087598"),
    (".015672416",".000570760"),(".021531888021",".000193929"))


def near(x,candidates):
    return min(candidates,key=lambda n:(abs(x-n),n))


def radical(x,candidates,offset=0,scale=1):
    for lo,hi in zip(candidates,candidates[1:]):
        t=F(lo+hi,2)-offset
        if t>=0 and t*t>=scale*scale*x:
            return lo
    return candidates[-1]


def shared_shapes(cap,last_index=28):
    allowed=tuple(sorted({p for p in (*d.local.paper.small,*fiber.common.prefixes,5500,cap) if p<=cap}))
    heads=tuple(p for p in d.local.paper.small if p<=cap)
    ans=[]
    for j in range(last_index+1):
        t=8*F(3,2)**j
        T=near(min(cap,t),allowed)
        if j<=9:
            I=min(T,radical(t,allowed,5))
            H=min(I,radical(I,heads,F(1,2),2))
            degree=430
        else:
            I=min(T,radical(t,allowed))
            H=min(I,radical(I,heads,0,F(19,20)))
            degree=632
        value=H,I,T,degree
        if value not in ans:ans.append(value)
    return tuple(ans)


def menu(cap,ratio=F(3,2),start=8,indicator=3,scale3=F(1),shift=5,jmax=None,orders=None):
    primes=tuple(p for p in d.local.paper.small if p<=cap)
    allowed=tuple(sorted(set(primes+tuple(p for p in fiber.common.prefixes if p<=cap))))
    head=tuple(p for p in primes if p<=29)
    ans=[]
    t=F(start); j=0
    while (j<=jmax if jmax is not None else t<=max(1600000,F(cap*cap,3))):
        T=cap if t>=cap else near(t,allowed)
        for k in ((1,2,3) if orders is None else orders(j,t,cap)):
            I=T if k==1 else min(T,radical(t,allowed,shift if k==2 else 0))
            for hscale in ((1,2) if k==1 else (2,) if k==2 else (scale3,)):
                H=min(I,radical(I,head, F(1,2) if k==2 else 0,hscale))
                digits=2 if k==1 else 430 if k==2 else 652 if T<cap or I*I<=indicator*cap else 632
                row=(H,I,T,digits)
                if row not in ans:ans.append(row)
        t*=ratio; j+=1
    return tuple(ans)


def envelope(prices,l,r):
    def slope(u):
        return (l+r)*u[1]/8+u[2]
    stack=[];start=[]
    for row in sorted(set(prices),key=lambda row:(row[0],slope(row))):
        ss=slope(row)
        while stack:
            p=stack[-1]
            if slope(p)<=ss:break
            z=(row[0]-p[0])/(slope(p)-ss)
            if z>start[-1]:break
            stack.pop();start.pop()
        if not stack:
            stack.append(row);start.append(F(0))
        elif slope(stack[-1])>ss:
            stack.append(row);start.append(z)
    return stack,start


def localmenu(shapes,l,r,b,c,extra=0,qslope=F(".2547"),offset=F(".2933")):
    raw={}
    for row in shapes:
        p,a,g=fiber.prices(row)
        price=(p,qslope*a/fiber.sigma,max(F(0),(qslope*g-offset*a)/fiber.sigma))
        raw[price]=row
    full,x=envelope(raw,l,r)
    leftbox=6*fiber.sigma*c*d.exp(-l/2)
    rightbox=6*fiber.sigma*d.exp((b-F(1,2))*r)
    left,right=m.lower(leftbox),m.upper(rightbox)
    assert all(not (left<=v<=m.upper(leftbox) or m.lower(rightbox)<=v<=right) for v in x)
    i=max(0,sum(v<=left for v in x)-1-extra)
    j=sum(v<right for v in x)
    chosen=full[i:j]
    vals=tuple((p,max(x[1] for x in chosen[k:]),max(x[2] for x in chosen[k:]))
               for k,(p,a,g) in enumerate(chosen))
    return vals,tuple(raw[p] for p in chosen)


def fast_hull(prices,l,r,v0,v1):
    stack,starts=envelope(prices,l,r)
    offset=box(l)/2-(6*one.sigma).log()
    ans=[]
    for j,(x,row) in enumerate(zip(starts,stack)):
        u=one.maximum(v0,box(x).log()+offset) if x else v0
        v=one.minimum(v1,box(starts[j+1]).log()+offset) if j+1<len(stack) else v1
        if v.hi<=u.lo:continue
        assert u.hi<v.lo
        ans.append((u,v,prices.index(row)))
    return ans


def row(ix,shapes,extra=0,head=None,qslope=F(".2547"),offset=F(".2933")):
    l,r,z,b,c,h=fiber.parameters(ix)
    if head is not None:h=head
    for H,I,T,degree in shapes:
        for j,k in enumerate(map(int,str(degree))):
            if j>m.rank(T)-m.rank(I):break
            k=min(k,m.rank(I)-m.rank(H))
            assert 1+m.rank(H)+k+j<=16 and m.upper(d.grid.b_log_head(H)+k*d.log(I)+j*d.log(T)+b*r)<128
    coeff,selected=localmenu(shapes,l,r,b,c,extra,qslope,offset)
    root,_,Cstar=d.both.abc(h,c,c,(5,))
    ustar=m.upper(d.grid.b_log_head(h)+5*d.log(c))
    Cstar*=1-F(".06249")/(fiber.sigma*ustar)
    vol=box(m.upper(d.local.paper.volume(c)))
    data=m.scalar(2,c)
    D=box(m.lower(F(1,2)+data[0]-data[5]-d.log_interval(d.log(c))-F(".261497213")))
    S=box(F(".002584")-m.scalar(71,c)[4]);bl,br=box(b*l),box(b*r)
    ey=2*(-bl/2).exp()/bl
    if b*r>F("18.42"):ey=one.maximum(ey,B(".12")*B("18.42")*B("-9.21").exp())
    if ix==5:ey=B(".12")*bl*(-bl/2).exp()
    theta=2*box(d.local.capped_refund(h,c,F(1),F(0)))+B(2).log()
    v0=B(c).log()
    pole=B(3)/5*(1+box(coeff[-1][0])*((br/v0).log()+S-D+ey)/(2*box(m.lower(d.local.paper.volume(c)))))
    assert pole.hi<B(2).lo
    with patch.object(one,"hull",fast_hull):
        vals,pcs=one.ordinary(l,r,b,c,coeff,box(m.lower(root)),Cstar,vol,theta,S-D+ey)
    vals=[F(v.lo) for v in vals]
    lp,rp,collision=map(F,switched_principal[ix])
    la,ra=map(F,switched_spectrum[ix]);sq=F(d.grid.charges[ix][2]);sa=lp+la+collision;sb=rp+ra+collision
    if ix==5:
        assert vals[1]>=vals[0] or sb>=sa
        net=min(vals[0]-sa,vals[1]-sb)-sq-F("1e-12")
    else:
        net=m.lower(d.local.paper.z.outer.mixed(l,r,vals,[d.I(sa),d.I(sb)],sq))
    return net,vals,selected,len(pcs)


if __name__=="__main__":
    v,u=F(16,5),F(5,4)
    chord=(d.I(F(".019805390")-F(".000193929"))*(1-d.I(v)/(d.exp(v)-1))
           -d.I(F(".202897640715")-F(".174741290941"))*(1-d.I(u)/(d.exp(u)-1)))
    assert m.lower(chord)>F(".002921073151")
    with product.pricing(kind="compact",marks="tanall"):
        for i,data in enumerate(d.grid.parameters):
            cap=data[4]
            candidates=shared_shapes(cap)
            ans=row(i,candidates,extra=1)
            for last in (24,26,27):
                assert ans == row(i,shared_shapes(cap,last),extra=1)
            assert ans[0]>F(".00025")
            print(i,len(candidates),len(ans[2]),ans[3],*(fiber.display(v) for v in (*ans[1],ans[0])),flush=True)
