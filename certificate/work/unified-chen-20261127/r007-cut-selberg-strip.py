"""Integer-lattice upper bound for the physical middle switched-square branch."""
from decimal import Decimal, ROUND_CEILING, getcontext
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import isqrt, prod

source=import_module('r007-cut-support')
getcontext().prec=120
S=10**24
def down(x):
    x=Q(x); return S*x.numerator//x.denominator
def up(x): return -down(-Q(x))
def mul(x,y): return -(-x*y//S)
def div(x,y): return -(-x*S//y)
def floor_div(x,y): return x*S//y
def root(x): return isqrt(x*S)+1
def decq(x):return Decimal(x.numerator)/x.denominator
def exp_up(x):
    # 120-digit decimal truncated rational input, then correctly-rounded
    # exp plus an absolute allowance before conversion to the 24-place grid.
    x=Q(x); v=(decq(x)+Decimal('1e-110')).exp().next_plus()
    return int((v*S).to_integral_value(rounding=ROUND_CEILING))
def exp_lo(x):
    return max(0, (S*S)//exp_up(-Q(x)))
@cache
def ln_ratio(h,l):
    z=(Decimal(h)/l).next_plus().ln().next_plus()
    return int((z*S).to_integral_value(rounding=ROUND_CEILING))


ps=[p for p in range(11,1601) if all(p%i for i in range(2,isqrt(p)+1))]
def factors(p):return Q(p-1,p-2)
@cache
def correction(k,L,degree):
    cap=exp_up(L)//S
    z=1;m=0
    while z*ps[m]<=cap:z*=ps[m];m+=1
    worst=up(prod(factors(p) for p in ps[:m])) if k==0 else S
    if k==0:return worst
    def net(p):
        x=Q(p-1,p);v=factors(p)*x
        if degree==2:return up(v)
        if degree==4:return up(v*x)
        return mul(up(v),root(up(x)))
    base=up(prod(Q(max(S,net(p)),S) for p in ps[:k]))
    worst=max(worst,base)
    # Last selected prime up to 499; the tail uses only minimum integers.
    for i,p in enumerate(ps):
        if i<k-1 or p>499:continue
        used=prod(ps[:k-1])*p
        g=base if degree==2 else up(prod(Q(net(s),S) for s in ps[i+1-k:i+1]))
        for s in ps[i+1:]:
            if used*s>cap:break
            used*=s;g=mul(g,up(factors(s)))
        worst=max(worst,g)
    return max(worst,mul(base,exp_up(Q(m-k,497))))


@cache
def arith(n):
    if n==1:return Q(1),Q(1)
    if any(n%p==0 for p in (2,3,5,7)):return Q(0),Q(0)
    val,jval=Q(1),Q(1);m=n
    for p in range(11,isqrt(n)+1,2):
        if m%p==0:
            m//=p
            if m%p==0:return Q(0),Q(0)
            val/=p-2;jval*=Q((p-1)*(p-3),(p-2)**2)
    if m>1:val/=m-2;jval*=Q((m-1)*(m-3),(m-2)**2)
    return val,jval


def supports(top,scale):
    # The squared boundary indices are compared as exact integers.
    bounds=[Q(1)]
    while bounds[-1]<=top:bounds.append(scale*bounds[-1])
    import bisect
    sq=[t*t for t in bounds]
    masses=[0]*(len(bounds)-1)
    for r in range(1,top+1):
        if r**3>top**2:break
        h,_=arith(r)
        if not h:continue
        for j in range(1,isqrt(top**2//r**3)+1):
            _,c=arith(j)
            if not c:continue
            group=bisect.bisect_right(sq,r**3*j*j)-1
            masses[group]+=mul(up(h*c/(r*r*j*j)),root(up(r)))
    return [(l,(Q(1) if i==0 else h),w) for i,(l,h,w) in enumerate(zip(bounds,bounds[1:],masses)) if w]


def strip(left,right,scale=Q(3,2),vstep=Q(3,2),xparts=8,steps=(2,4,8),
          rad=Q('.215'),intercept=Q(0),mid=Q('.28')):
    a,b,eta=Q(3,32),Q(65,192),Q('.0125')
    rad,intercept,mid=map(Q,(rad,intercept,mid))
    ell=lambda t:rad*t+intercept
    R=exp_lo(ell(left));Rhi=exp_up(ell(right))
    low=mul(down(Q('.72')),exp_lo(min(mid*t-3*ell(t)/2 for t in (left,right))))-1
    high=mul(up(Q('.72')),exp_up(max((1-b)*t/2-3*ell(t)/2 for t in (left,right))))
    top=div(root(up(105)),low)//S+1
    groups=supports(top,scale)
    lower=(1+a-eta/left)/2;end=1-b+eta/left
    x=[lower+(end-lower)*i/xparts for i in range(xparts+1)]
    ys=[Q(1)]
    while ys[-1]**2*105>Q(low,S)**4/105:ys.append(ys[-1]/vstep)
    ys=sorted([Q(0)]+ys)
    coeff=[up(source.frozen_geometry(Q(left),Q(right),a,b,{1-v:Q(int(i==p)) for i,v in enumerate(x[:-1])})) for p in range(xparts)]
    def pow_upper(s,j):return exp_up(max(s*t-j*ell(t) for t in (left,right)))
    X=[(pow_upper(h,2),pow_upper(1-l,2),pow_upper(h,3),pow_upper(1-l,3)) for l,h in zip(x,x[1:])]
    assert ell(right)<=Q('.215')*120
    eN=max(up(Q('1.00061')),exp_up(1/(a*(Q(exp_lo(a*left),S)-2))))
    wheels={}
    for k in (0,5,8,10,12,14):
        err=up(Q(100*2**k,1)/prod(Q(p-1,p) for p in ps[:k]))
        wheels[k]=(err,*(mul(eN,correction(k,right,i)) for i in (2,3,4)))
    Ds=(1,3,5,7,15,21,35,105); answers={d:0 for d in Ds}
    density=up(Q('.237')); gamma=up(Q('1.59'))
    for t0,t1,weight in groups:
        k=max([k for k,z in wheels.items() if div(mul(z[0],up(t1)),R)<=down(Q('0.0001'))] or [0])
        err,c1,c2,c3=wheels[k]; err=div(mul(err,up(t1)),R)
        tlo,thi=down(t0),up(t1);thi2=mul(thi,thi)
        for d in Ds:
            prev=[0]*xparts;area=[0]*xparts;slope=[0]*xparts
            for yl,yh in zip(ys,ys[1:]):
                ym=max(down(yl),floor_div(S,Rhi)); D=d*ym
                f=floor_div(low*tlo//S,root(up(d*yh)))
                if f>=S:continue
                u=min(S,div(mul(high,thi),isqrt(D*S)))
                if u<=f:continue
                W=mul(density,up(yh-yl))
                modes=[]
                for step in (None,)+steps:
                    rows=[];h=u
                    for _ in range(30):
                        if h<=f:break
                        l=f if step is None else max(f,h//step)
                        intervals=(mul(density,h-l)+err,
                                   div(mul(density,ln_ratio(h,l))+div(err,l),2*D),
                                   mul(gamma,2*h-l),div(gamma,max(1,2*D*l//S)))
                        rows.append(intervals);h=l
                    assert h==f
                    modes.append(rows)
                for i,(nA,nB,sA,sB) in enumerate(X):
                    nA,nB=mul(nA,thi),mul(nB,thi)
                    sA,sB=mul(sA,thi2),mul(sB,thi2)
                    best=None
                    for rows in modes:
                        total=0
                        for na,nb,sa,sb in rows:
                            A,B=na+mul(nb,nA),na+mul(nb,nB)
                            C,E=sa+mul(sb,sA),sa+mul(sb,sB)
                            total+=min(mul(c1,root(mul(C,E))),mul(c2,root(mul(A,E))),
                                       mul(c2,root(mul(C,B))),mul(c3,root(mul(A,B))))
                        best=total if best is None else min(best,total)
                    area[i]+=mul(W,best);slope[i]+=max(0,best-prev[i]);prev[i]=best
            val=sum(mul(z,A+mul(err,B)) for z,A,B in zip(coeff,area,slope))
            answers[d]+=mul(weight,val)
    price=max(sum(mul(up(w),answers[d]) for d,w in source.cube.head_mix(mask)) for mask in range(8))
    g=down(Q('.23614')*(ell(left)+Q('2.4543')))-div(up(Q('5.128')),R)
    volume=min(Q('.73990'),Q('.741')*(1-2*Q(exp_up(-a*left/2),S)/(a*left)))
    norm=div(mul(up(6*a*left**2/volume*(1+Q(1,left))*Q('2.5')),exp_up(2*ell(left)-Q(left,2))),g*g//S)
    return Q(mul(norm,price),S),len(groups),len(ys)-1


if __name__=='__main__':
    for l,r in [(105,112),(112,120)]:
        x,n,m=strip(l,r)
        print(l,r,'<=',-(-x*10**9//1)/10**9,'outer groups',n,'relative ranges',m,flush=True)
