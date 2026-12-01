"""Outward comparison for one decreasing marked-prime kernel on the six low rows."""
from fractions import Fraction as F
from importlib import import_module
from bisect import bisect_right
import sys

family=import_module("r010-unified-window")
direct=family.core
m=direct.m
arith=import_module("r005-center-ramp-check")
B,minimum,maximum=arith.Bound,arith.smaller,arith.larger
def box(q):
    if isinstance(q,B):return q
    q=F(q)
    return B(q.numerator)/q.denominator
sigma=B(50)/193
printed=[(".191468695",".191831724"),(".179519664",".183769638"),
         (".172866701",".172993934"),(".167571228",".171453097"),
         (".181654756",".179921257"),(".196637110",".203402236")]

def price_shapes(i,c):
    shapes=family.lower.shapes(c) if i<5 else family.numeric(family.three_rules(),c)
    coeff=[]
    for H,I,T,digits in shapes:
        p,a,g=direct.both.abc(H,I,T,tuple(map(int,str(digits))))
        coeff.append((tuple(direct.both.rounded(v) for v in (m.upper(p),a,g)),(H,I,T,digits)))
    coeff=sorted(coeff)
    # The top degree-632 weight in the first family is unused on the last row.
    if i==5:coeff=coeff[1:]
    params=direct.grid.parameters[i]
    r,beta=F(params[1]),F(params[3])
    nmax=0;logmax=0
    for _,(H,I,T,digits) in coeff:
        for j,deg in enumerate(map(int,str(digits))):
            if j>m.rank(T)-m.rank(I):continue
            n=min(deg,m.rank(I)-m.rank(H))
            nmax=max(nmax,1+m.rank(H)+n+j)
            logmax=max(logmax,m.upper(direct.grid.b_log_head(H)+n*direct.log(I)+j*direct.log(T)+beta*r))
    assert nmax<=(11 if i<2 else 13) and logmax<(51 if i<2 else 85)
    coeff=[p for p,_ in coeff]
    assert coeff[-1][1]==min(s[1] for s in coeff) and coeff[-1][2]==min(s[2] for s in coeff)
    return coeff

def hull(prices,l,r,v0,v1):
    slopes=[(l+r)*p[1]/8+p[2] for p in prices]
    crossings={F(0)}
    for i in range(len(slopes)):
        for j in range(i):
            if slopes[i]==slopes[j]:continue
            z=(prices[j][0]-prices[i][0])/(slopes[i]-slopes[j])
            if z>0:crossings.add(z)
    cuts=sorted(crossings)
    pieces=[]
    shift=box(l)/2-(6*sigma).log()
    for i,lo in enumerate(cuts):
        hi=cuts[i+1] if i+1<len(cuts) else None
        sample=(lo+hi)/2 if hi else lo+1
        pick=min(range(len(slopes)),key=lambda k:prices[k][0]+slopes[k]*sample)
        u=maximum(v0,box(lo).log()+shift) if lo else v0
        v=minimum(v1,box(hi).log()+shift) if hi else v1
        if v.hi<=u.lo:continue
        assert u.hi<v.lo
        if pieces and pieces[-1][2]==pick:pieces[-1]=(pieces[-1][0],v,pick)
        else:pieces.append((u,v,pick))
    return pieces

def row(i):
    params=direct.grid.parameters[i]
    l0,r0,z,beta=map(F,params[:4]);c,head=params[4:]
    l,r,b=box(l0),box(r0),box(beta)
    v0,v1=B(c).log(),b*r-(r-l)/2
    coeff=price_shapes(i,c)
    Mm,Am,Cm=map(box,coeff[-1])
    root,_,Cstar=direct.both.abc(head,c,c,(5,))
    root,vol=box(m.lower(root)),box(m.upper(direct.local.paper.volume(c)))
    data=m.scalar(2,c)
    D=box(m.lower(F(1,2)+data[0]-data[5]-direct.log_interval(direct.log(c))-F(".261497213")))
    S=box(F(".002584")-m.scalar(71,c)[4])
    ey=2*(-b*l/2).exp()/(b*l)
    if beta*r0>F("18.42"):ey=maximum(ey,B(".12")*B("18.42")*B("-9.21").exp())
    if i==5:ey=B(".12")*b*l*(-b*l/2).exp()
    volume_lower=box(m.lower(direct.local.paper.volume(c)))
    pole=B(3)/5*(1+Mm*((b*r/v0).log()+S-D+ey)/(2*volume_lower))
    assert pole.hi<B("1.416").lo
    # This existing capped lower bound for the odd theta-sum is sufficient.
    theta=2*box(direct.local.capped_refund(head,c,F(1),F(0)))+B(2).log()
    result,pieces=ordinary(l0,r0,beta,c,coeff,root,Cstar,vol,theta,S-D+ey)
    for x,v in zip(result,printed[i]):assert x.lo>B(v).hi
    print(l0,r0,len(pieces),*[str(v.lo)[:19] for v in result],flush=True)

def ordinary(l0,r0,beta,c,coeff,root,Cstar,vol,theta,endgap):
    l,r,b=box(l0),box(r0),box(beta)
    v0,v1=B(c).log(),b*r-(r-l)/2
    pieces=hull(coeff,l0,r0,v0,v1)
    M0,A0,C0=map(box,coeff[0])
    Mm,Am,Cm=map(box,coeff[-1])
    assert coeff[-1][1]==min(a for _,a,_ in coeff) and coeff[-1][2]==min(k for _,_,k in coeff)
    G=lambda s:1/s+v0/(v0-2)/(s*s)
    remainder=maximum(B(0),2*box(Cstar)-A0*theta-C0*(theta/v0+B(c)/(v0*(v0-2))))
    def endpoint(L):
        delta=(L-l)/2
        H=6*sigma*(-L/2).exp();J=6*sigma*(-l/2).exp()
        core=B(0)
        for u,w,index in pieces:
            Mi,ai,ci=map(box,coeff[index])
            X,Y=u.exp(),w.exp()
            mass=Y-X
            core+=(Mi-M0)/(1-1/X)*((w+delta)/(u+delta)).log()
            core+=J*((ai-Am)*mass+(ci-Cm)*(mass/(u+delta)-
                       ((w-u-1)*Y+X)/((u+delta)*(w+delta))))
        cost=(M0*((b*L/v0).log()+endgap)+core
              +J*c*(A0-Am+(C0-Cm)*G(v0+delta))
              +H*(b*L).exp()*(Am+Cm*G(b*L))
              +(Mm-M0)/(1-(-v1).exp())*(b*L/(v1+delta)).log()
              +H*remainder)
        return (root-cost/2)/vol-12*(-L/2).exp()
    return [endpoint(L) for L in (l,r)],pieces

if __name__=="__main__":
    pricing=(family.hermite.prices((11,37,179)) if "--hermite" in sys.argv
             else import_module("r011-low-common-product").pricing(kind="compact",marks="tanall"))
    with pricing:
        for i in range(6):row(i)
