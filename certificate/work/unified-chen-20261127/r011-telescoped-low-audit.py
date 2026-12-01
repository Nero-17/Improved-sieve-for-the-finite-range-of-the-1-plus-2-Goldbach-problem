"""Independent segment integration at the moving gates for the seven low nets."""
from contextlib import ExitStack
from decimal import Decimal,ROUND_FLOOR
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import prod
from unittest.mock import patch

raw=import_module("r011-one-raw-moment-audit")
I,B=raw.I,raw.B
log,ln,ex=raw.log,raw.log_interval,raw.check.exponential
hi,lo=raw.hi,raw.lo
sigma6=Q(300,193)
menus=((10,8,6,4,3,2,1),(14,10,8,6,4,2),(14,10,9,7,5,3,2),
       (17,11,9,7,5,3),(21,18,16,14,12,11,10,9,8,7,6,5,4),
       (23,20,17,14,12,11,10,9,8,7,6))
switch=import_module("r011-shared-mellin-low-audit")


def shape(j,cap):
    allowed=sorted(set(raw.small)|set(raw.table)|{cap})
    allowed=[p for p in allowed if p<=cap]
    short=[p for p in raw.small if p<=cap]
    def nearest_sqrt(square,offset,scale,points):
        for a,b in pairwise(points):
            bisector=Q(a+b,2)-offset
            if bisector>=0 and scale*scale*square<=bisector*bisector:
                return a
        return points[-1]
    x=8*Q(3,2)**j
    outer=min(allowed,key=lambda p:(abs(p-min(cap,x)),p))
    inner=min(outer,nearest_sqrt(x,5 if j<10 else 0,1,allowed))
    head=min(inner,nearest_sqrt(inner,Q(1,2) if j<10 else 0,
                                2 if j<10 else Q(19,20),short))
    return head,inner,outer,(4,3,0) if j<10 else (6,3,2)


@cache
def data(i,head):
    l,r,z,b=map(Q,raw.switch.rows[i][:4])
    cap=raw.switch.rows[i][4]
    tab=raw.ordinary.d.both
    coeff=[]
    peak=raw.ordinary.d.grid.b_log_head(head)+5*log(cap)
    number=raw.m.rank(head)+5
    for j in menus[i]:
        h,x,y,ds=shape(j,cap)
        p,a,c=tab.abc(h,x,y,ds)
        coeff.append(tuple(map(tab.rounded,(hi(p),a,c))))
        for outer,inner in enumerate(ds):
            if outer>raw.m.rank(y)-raw.m.rank(x):
                continue
            degree=min(inner,raw.m.rank(x)-raw.m.rank(h))
            number=max(number,raw.m.rank(h)+1+degree+outer)
            peak=raw.check.maxbox(peak,raw.ordinary.d.grid.b_log_head(h)
                                  +degree*log(x)+outer*log(y)+b*r)
    M,A,C=zip(*coeff)
    w=log(cap)
    top=I(b*r-(r-l)/2)
    gates=[]
    for i0,i1 in pairwise(range(len(M))):
        assert M[i0]<M[i1] and A[i0]>=A[i1] and C[i0]>=C[i1]
        slope=(l+r)*(A[i0]-A[i1])/8+C[i0]-C[i1]
        assert slope>0
        start=log((M[i1]-M[i0])/(sigma6*slope))+l/2
        gates.append(raw.check.minbox(top,raw.check.maxbox(w,start)))
    assert all(a.hi<=n.lo or a==n for a,n in pairwise([w,*gates,top]))
    assert all(v.hi<I(l/2).lo for v in gates)
    assert lo(w)>Q(64,15) and Q(1,2)>b and (Q(1,2)-b)*l>1
    p,_,cstar=tab.abc(head,cap,cap,(5,))
    mass=raw.m.scalar(2,cap)
    enderr=2*raw.exp(-b*l/2)/(b*l)
    rho=lambda v:Q(".12")*v*raw.exp(-v/2)
    if b*r>Q("18.42"):
        enderr=raw.check.maxbox(enderr,rho(Q("18.42")))
    if i==5:
        enderr=rho(b*l)
    correction=Q(".002584")-raw.m.scalar(71,cap)[4]
    harmonic=Q(1,2)+mass[0]-mass[5]-ln(w)-Q(".261497213")
    endpoint=correction-lo(harmonic)+enderr
    theta=log(prod(p for p in raw.small if p<=cap))
    tail=[179,661,cap] if cap==2971 else [179,cap] if cap>179 else []
    for a,b0 in pairwise(tail):
        n=raw.table[b0][0]-raw.table[a][0]
        s=hi(raw.raw(b0,1)-raw.raw(a,1))
        theta+=n*log(Q(n)/s)
    theta=log(2)+min(lo(theta),2*cstar)
    vol=raw.loc.paper.volume(cap)
    pole=Q(3,5)*(1+M[-1]*(ln(I(b*r)/w)+endpoint)/(2*vol))
    assert hi(pole)<2 and number<=13 and hi(peak)<79
    return l,r,b,cap,w,M,A,C,gates,p,cstar,theta,vol,endpoint,number,hi(peak)


def endpoint_bound(row,head,L):
    l,r,b,c,w,M,A,C,u,p,cstar,theta,V,endpoint,number,peak=data(row,head)
    shift=(L-l)/2
    G=lambda s:I(1)/(s-Q(8,5))
    points=[w]+[x+shift for x in u]+[I(b*L)]
    nodes=[I(c)]+[ex(x) for x in points[1:]]
    value=M[0]*(ln(I(b*L)/w)+endpoint)
    principal_ratio=I(0)
    for j,((a,z),(x,y)) in enumerate(zip(pairwise(points),pairwise(nodes))):
        if j:
            principal_ratio+=I(M[j]-M[j-1])/(1-ex(-u[j-1]))
        # The positive principal layers are integrated interval by interval.
        if a==z:
            continue
        assert a.hi<z.lo
        value+=principal_ratio*ln(z/a)
        # Difference of the primitive, with the actual physical weight on this interval.
        charge=A[j]*(y-x)+C[j]*(y*G(z)-x*G(a))
        value+=raw.check.times_exp(sigma6*charge,-L/2)
    charge=(c-theta)*(A[0]+I(C[0])/w)+2*cstar
    value+=raw.check.times_exp(sigma6*charge,-L/2)
    # Reproduce the paper's harmless omission of a possible negative boundary remainder.
    boundary=2*cstar-A[0]*theta-C[0]*(theta/w+c*(G(w)-I(1)/w))
    value+=raw.check.times_exp(sigma6*raw.check.maxbox(I(0),-boundary),-L/2)
    lower=(p-value/2)/V-12*raw.exp(-L/2)
    assert lo(lower)>0
    return lo(lower)


def down10(v):
    return raw.switch.rational(v).lo.quantize(Decimal("1e-10"),rounding=ROUND_FLOOR)


def net(l,r,left,right,cost,square):
    a,c=map(B,(left,right))
    b,d=map(B,cost)
    h=raw.switch.rational((r-l)/8)
    end=min((a-b).lo,(c-d).lo)
    if c.hi<a.lo:
        assert d.lo>b.hi
        return (c-d-B(square)-B("1e-12")).lo,"right"
    assert c.lo>a.hi
    if d.lo>b.hi:
        ratio=h*(d-b)/((c-a)*(1-(-h).exp()))
        if ratio.lo>1 and ratio.hi<h.exp().lo:
            t=ratio.log()/h
            sep=a+(c-a)*t-b-(d-b)*(1-(-h*t).exp())/(1-(-h).exp())
            end=min(sep.lo,end)
            where="interior"
        else:
            assert ratio.hi<1 or ratio.lo>h.exp().hi
            where="endpoint"
    else:
        assert d.hi<b.lo
        where="left"
    return (B(end)-B(square)-B("1e-12")).lo,where


if __name__=="__main__":
    poisoned={k:(n,a,None) for k,(n,a) in raw.table.items() if k>179}
    with ExitStack() as st:
        st.enter_context(patch.object(raw.loc.paper,"paper_moments",poisoned))
        st.enter_context(patch.object(raw.loc.paper,"paper_prefix",raw.raw))
        st.enter_context(patch.object(raw.loc,"moments",raw.moments))
        st.enter_context(raw.ordinary.pricing(kind="compact",marks="tanall"))
        for j,(i,h) in enumerate(((0,7),(1,7),(2,7),(3,17),(4,23),(5,13),(5,23))):
            l,r=map(Q,raw.switch.rows[i][:2])
            if j==5:r=Q(85)
            if j==6:l=Q(85)
            vals=[down10(endpoint_bound(i,h,t)) for t in (l,r)]
            lower,location=net(l,r,*vals,switch.published_cost[j],raw.switch.rows[i][7])
            *_,nf,size=data(i,h)
            print(l,r,*(str(p) for p in vals),lower,location,nf,float(size),flush=True)
            assert lower>Decimal(".00043351")
