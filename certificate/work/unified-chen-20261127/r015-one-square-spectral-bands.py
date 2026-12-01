"""A continuous Rosser spectral estimate by the first possible parameter for each prefix."""
from bisect import bisect_right
from functools import cache
from fractions import Fraction as F
from importlib import import_module
from math import comb

endpoint=import_module('r015-one-square-rosser'); sq=endpoint.sq
B,Q,ln,ar=endpoint.B,endpoint.Q,endpoint.ln,endpoint.ar
ceil,floor=endpoint.ceil,endpoint.floor
K=512; norm=10**9; logscale=10**7
def loglo(x):return floor(x.lo*K)
def ceil_mass(x):return ceil(x.hi*norm)
def hoch(x):return ceil(x.hi*logscale)


def price(l,h,parts=4):
    lo,hi=Q(l),Q(h); a,d=sq.a,sq.d
    z,_p,_,_,vhi=sq.data(h)
    zlo,_,_,_,vlo=sq.data(l)
    ps=[p for p in _p if 11<=p<=z]
    v=B(5)/16; Y=a*lo*vlo
    for p in ps:
        v*=B(p-2)/(p-1)
        if p>zlo:Y=ar.smaller(Y,v*ln(p))
    J,mark={},{};v=B(5)/16
    for p in ps:
        J[p]=B(Y.lo)/v
        mark[p]=(1-1/B(p-1))*ln(p)
        v*=B(p-2)/(p-1)
    ratio=max((ln(p)/J[p]).hi for p in ps if p>=13)
    assert (ln(105)+Q('.475')*lo*B(max(1,ratio))).hi < (Q('.6')*lo).lo
    nu=floor(lo.lo*K); mu=ceil(hi.hi*K)
    theta=Q('.475')
    alpha=B(50)/193
    # Each term is decreasing on [55,90]. Bound it by its own left endpoint.
    second=(3*lo*lo+30*lo+50)*(-lo/2).exp()+lo*((sq.b-B(1)/2)*lo).exp()/4
    fixed=alpha*ln(105)/2-B(1)/16+second
    nminus=((-hi/2+a*hi+lo/2).exp()/(a*hi)).lo
    tminus=((-(hi-lo)/2).exp()*sum((ln(p) for p in _p if p<=zlo),B(0))).lo
    cut=(11,13,17,23,31,43,59,79,107,149,199,269,359,487,653,877,1181,1597,2153,2909,3917,5297)
    def P(u):return (1+B('1.2762')/u)/u

    @cache
    def weights(marked, cost, start):
        # cost is rounded down to 1/64 and start to 1/32 in the original L.
        cost=cost*8; start=start*16
        if marked:
            start=max(nu,start,(160*cost)//61) # .475-a=61/160
        else:start=max(nu,start,(40*cost)//19)
        if start>mu:return 0,0
        L=Q(F(start,K));A=Q(F(cost,K))
        if not marked:return ceil_mass((-(L-lo)/2).exp()),0
        v0=d*L;v1=theta*L-A
        if v1.lo<=0:raise ValueError((l,h,cost,start))
        # For v=beta L-offset, e^{-(L-l)/2}e^v and that times P(v) both
        # decrease. Compute the positive part after subtracting the lower endpoint.
        e0=(v0-(L-lo)/2).exp();e1=(v1-(L-lo)/2).exp()
        count=ar.larger(B(0),ar.smaller(e0*P(v0),e1*P(v1))-B(nminus))
        logs=ar.larger(B(0),ar.smaller(d*hi*count,B('1.002')*ar.smaller(e0,e1)-B(tminus)))
        return ceil_mass(count),ceil(logs.hi*norm*logscale)

    def optional(ps):
        g=sum((1/B(p-1) for p in ps),B(0))
        m=B(1+len(ps))-2*ar.smaller(B(1),g)
        return m,sum((mark[p] for p in ps),B(0))

    def price_q(cost,start):return weights(True,cost//8,start//16)
    def price_u(cost,start):return weights(False,cost//8,start//16)[0]
    m,at=optional(ps)
    mass=m*(fixed+B('.6'))+alpha*at
    n,logq=price_q(0,nu)
    mass+=(B(n)*(fixed+B('.6')/(zlo-1))+alpha*B(logq)/logscale)/(2*norm)
    jmins={p:loglo(J[p]) for p in ps}
    starts={p:loglo(ln(p)/a) for p in ps}
    cap=ceil((theta*hi).hi*K); lower=loglo(a*lo)
    nhist=0
    for r in ps:
        mr,rest=optional([p for p in ps if p<r]);prev=alpha*mr
        const=mr*(fixed+alpha*mark[r]+B('.6')/(r-1))+alpha*rest
        bounds=[r]+[p for p in cut if r<p<z]+[z]
        boxes=[]
        for lb,ub in zip(bounds,bounds[1:]):
            block=[p for p in ps if lb<p<=ub]
            if block:boxes.append((len(block),jmins[block[0]],hoch(sum((mark[p] for p in block),B(0))/len(block)),starts[block[0]]))
        boxes.reverse()
        terminal=[loglo(3*J[r]/(1-B(j)/(parts*(r-1)))) for j in range(parts)]
        units=cnd=0
        def visit(begin,num,s,un,up,w,logw,start):
            nonlocal units,cnd,nhist
            if s+terminal[0]>cap:return
            nhist+=1
            if num%2:
                n=2*w*sum(price_u(max(un,s+k),start) for k in terminal)
                units+=n;cnd+=n*logw
            else:
                for k in terminal:
                    n,y=price_q(max(up,s+k),start)
                    units+=w*n;cnd+=w*(n*logw+y)
            for j in range(begin,len(boxes)):
                size,one,mean,first=boxes[j]
                for take in range(1,min(size,(cap-s-terminal[0])//one)+1):
                    step=num+take
                    even=take-step%2;odd=take-(1-step%2)
                    un1=max(un,s+(even+2)*one) if even else un
                    up1=max(up,s+(odd+2)*one) if odd else up
                    if un1>cap and up1>cap-lower:break
                    visit(j+1,step,s+take*one,un1,up1,w*comb(size,take),logw+take*mean,max(start,first))
        visit(0,0,0,0,0,1,0,starts[r])
        mass+=(const*units+prev*B(cnd)/logscale)/(2*parts*norm)
    return 15*(-lo/2).exp()*mass/vhi,nhist


if __name__=='__main__':
    import sys
    args=sys.argv[1:]
    pairs=zip(args[::2],args[1::2]) if args else ((55,65),(65,75),(75,85),(85,90))
    for l,h in pairs:
        result,n=price(F(l),F(h))
        print(l,h,result.hi,'prefix classes',n,flush=True)
