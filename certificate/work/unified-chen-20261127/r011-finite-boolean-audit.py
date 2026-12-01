"""Conductorwise cancellation and 7+5 endpoint replay from eight first-mass prefixes."""
from decimal import Decimal, ROUND_FLOOR
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import comb

audit=import_module("r011-ordinary-pair-sums-audit")
raw,low,B,I=audit.raw,audit.low,audit.B,audit.interval
table=raw.table
primes=raw.small
source=audit.central.t
assert len(primes)==40 and len(table)==9


def ipower(x,n):
    z=B(1)
    for i in range(n):
        z*=x
    return z


@cache
def high_mass(x):
    v=B(x).log()
    d=v.log()+B(".261497210")-I(raw.raw(2971,1))-B(".5")
    return B(d.lo,(d+B(".000000003")+2/((v/2).exp()*v)+B("1.52")/(2971*B(2971).log())).hi)


@cache
def atoms(x,y):
    # Mass above x of 1/(p-1), using Cauchy and the secant for raw 1/p^2.
    s=sum((I(Q(1,p-1)) for p in primes if x<p<=y),B(0))
    if y>179:
        cuts=sorted({max(179,x),min(y,2971),*[c for c in table if max(179,x)<c<min(y,2971)]})
        for i,j in pairwise(cuts):
            n=table[j][0]-table[i][0]
            mass=I(raw.raw(j,1)-raw.raw(i,1))
            a,bb=1/B(j),1/B(i+1)
            quad=B((mass*mass/n).lo,((a+bb)*mass-n*a*bb).hi)
            s+=mass+B((1+1/B(j-1)).lo,(1+1/B(i)).hi)*quad
    if y>2971:
        s+=high_mass(y)
    return s


def dual(a,b):
    return a[0]*b[0],a[1]*b[0]+a[0]*b[1]


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


@cache
def block(x,y,d,degree):
    k=B(d)
    vals=[(B(1),B(0))]+[(B(0),B(0)) for _ in range(degree)]
    for p in primes:
        if x < p <= y:
            g=I(Q(1,p-1))
            atom=1-k*g,(1-g)*B(p).log()
            assert atom[0].lo>=0 and atom[1].lo>0
            for j in range(degree,0,-1):
                vals[j]=add(vals[j],dual(vals[j-1],atom))
    start=max(x,179)
    if start>=y:
        return vals
    if y<=2971:
        n=table[y][0]-table[start][0]
        W=B(0)
        for a,b in pairwise(sorted({start,y,*[v for v in table if start<v<y]})):
            count=table[b][0]-table[a][0]
            W+=count*B(b).log()+(a+1)*(B(count)/b-I(raw.raw(b,1)-raw.raw(a,1)))
    else:
        v=B(y).log()
        n=int((y*(1+B("1.2762")/v)/v).hi)-41-table[start][0]
        if start>=1423:
            theta=start-B("1.95")*(B(start).log()/2).exp()
        else:
            theta=sum((B(p).log() for p in (2,*primes) if p<=start),B(0))
            nrest=table[start][0]
            if nrest:
                theta+=nrest*(nrest/B(I(raw.raw(start,1)-raw.raw(179,1)).hi)).log()
        W=y-theta
    assert n>=0 and W.lo>0
    if n==0:
        return vals
    mean=1-k*B(atoms(start,y).lo)/n
    assert mean.lo>0
    tail=[(B(1),B(0))]
    for j in range(1,degree+1):
        if j>n:
            tail.append((B(0),B(0)))
        else:
            v=comb(n,j)*ipower(mean,j-1)
            tail.append((v*mean,v*j/n*W))
    result=[]
    for j in range(degree+1):
        value=(B(0),B(0))
        for i in range(j+1):
            value=add(value,dual(vals[j-i],tail[i]))
        result.append(value)
    return result


stats={}


@cache
def physical(h,i,z,ds):
    bound=atoms(h,z)
    assert bound.hi<2
    k=B(2) if bound.hi<=1 else 2/B(bound.hi)
    # k=1+eta is used with a minus sign in each positive atom.
    left=block(h,i,k.lo,max(ds))
    right=block(i,z,k.lo,len(ds)-1)
    physical_value=(B(0),B(0))
    for j,d in enumerate(ds):
        for t in range(d+1):
            physical_value=add(physical_value,dual(left[t],right[j]))
    head=[p for p in primes if p<=h]
    headprod=B(1)
    for p in head:
        headprod*=2*I(Q(p-2,p-1))
    headlog=sum((B(p).log() for p in head),B(0))/2
    v,mark=dual(physical_value,(headprod,headprod*headlog))
    # M is the previously checked signed principal price.
    if z<=2971:
        M=raw.ordinary.d.both.abc(h,i,z,ds)[0]
    else:
        M=raw.ordinary.physical_mean(h,i,z,ds,raw.center.c0.s.large_mass(z))
    stats[h,i,z,ds]=bound.hi
    return M,v,mark


def rounded(x):
    v=x.hi if isinstance(x,B) else I(x).hi
    return Q(1+(Q(v)*10**6+Q(1,3)).__floor__(),10**6)


def coefficients(cap,ids,head):
    rows=[]
    for j in ids:
        h,i,t,digits=source.physical(cap,j)
        M,A,C=physical(h,i,t,tuple(map(int,str(digits))))
        rows.append(tuple(map(rounded,(M,A,C))))
    assert all(m1<m2 and a1>=a2 and c1>=c2 for (m1,a1,c1),(m2,a2,c2) in pairwise(rows))
    mr,_,cstar=physical(head,cap,cap,(5,))
    return rows,I(mr),cstar


def averaged_log(t,u,b):
    bottom=raw.switch.arithmetic.smaller(b,raw.switch.arithmetic.larger(u,t))
    return audit.pos((u/t).log())+(b*(b/bottom).log()-b+bottom)/(b-u)


def central_average(point,left,right,cap,rows,root,star):
    a,u,b=map(I,(Q(3,32),Q(31,96),Q(65,192)))
    l,r,L=map(I,(left,right,point))
    w=B(cap).log()
    assert w.hi<(u*l).lo
    th=cap-B("1.95")*(w/2).exp()
    count=B(cap)/w*(1+1/w)
    S= B(300)/193; H=S*(-L/2).exp()
    caperror=B("1.52")/(cap*w)
    ey=audit.rho(u*l)
    m,A,C=(list(map(I,x)) for x in zip(*rows))
    top=(b*r-(r-l)/2).exp()
    fixed=[]
    for j in range(len(rows)-1):
        guide=(m[j+1]-m[j])*(l/2).exp()/(S*((l+r)*(A[j]-A[j+1])/8+C[j]-C[j+1]))
        fixed.append(raw.switch.arithmetic.larger(B(cap),raw.switch.arithmetic.smaller(guide,top)))
    points=[x*((L-l)/2).exp() for x in fixed]+[(b*L).exp()]
    logs=[x.log() for x in points]
    principal=m[0]*(averaged_log(w/L,u,b)+caperror+ey)
    err=raw.switch.arithmetic.larger(ey,B(".0000106"))
    for j,x in enumerate(fixed):
        principal+=(m[j+1]-m[j])/(1-1/x)*(averaged_log(logs[j]/L,u,b)+err)
    # All positive spectral prefixes retain their full price.
    ths=[th,*points]
    pis=[count,*[x/t*(1+B("1.5")/t) for x,t in zip(points,logs)]]
    spec=2*star
    for j,((x,y),(a1,b1)) in enumerate(zip(pairwise(ths),pairwise(pis))):
        spec+=A[j]*(y-x)+C[j]*(b1-a1)
    spec+=audit.pos(A[0]*th+C[0]*count-2*star)
    extra=m[0]*(audit.pos((a*L/w).log())+2/((w/2).exp()*w)+caperror)
    extra+=S*((a-B(".5"))*L).exp()*(A[0]+C[0]*(1+B("1.5")/(a*L))/(a*L))
    value=root-(principal+H*spec+extra)/2
    value-=(12*(-L/2).exp()+B(".000070000001"))*B(".742")/w
    return audit.floor10(value*a*L/B(".742"))


def replay():
    for index,(i,ll,rr,head) in enumerate([(i,*map(Q,z[:2]),h) for i,(z,h)
            in enumerate(zip(raw.switch.rows[:5],(7,7,7,17,23)))]+[(5,Q(80),Q(85),13),(5,Q(85),Q(90),23)]):
        l,r,b,cap,w,_,_,_,_,_,_,theta,V,gap,*_=low.data(i,head)
        rows,root,star=coefficients(cap,low.menus[i],head)
        bl=I(b*l)
        ey=2*(-bl/2).exp()/bl
        if b*r>Q("18.42"):
            ey=B(max(ey.hi,audit.rho(B("18.42")).hi))
        if i==5:
            ey=audit.rho(bl)
        endpoints=[]
        for L in (ll,rr):
            val,_,_=audit.direct(L,l,r,b,cap,rows,I(theta),I(raw.raw(cap,0))+1,star,root,I(gap),ey)
            endpoints.append(audit.floor10(val/I(V)-12*(-I(L)/2).exp()))
        sl,sr=map(Decimal,audit.radial.published_upper[index])
        sq=raw.switch.rows[i][7]
        if endpoints[1]<endpoints[0] and sr<sl:
            net=min(endpoints)-max(sl,sr)-Decimal(sq)-Decimal("1e-12")
        else:
            net,_=low.net(ll,rr,*endpoints,(sl,sr),sq)
        print("low",ll,rr,*endpoints,net,flush=True)
        assert net>=Decimal((".00060181",".00175895",".00113134",".00108415",
                             ".00020049",".00114526",".00026569")[index])
    centers=[(".2080281326",".2061333805"),(".2061333805",".2045334850"),
             (".2045334850",".2035606785"),(".2035606785",".2028642636"),
             (".2016130997",".2012221035")]
    a,b,u=map(I,(Q(3,32),Q(65,192),Q(31,96)))
    for index,(l,r) in enumerate(pairwise(map(Q,(90,94,"98.5",102,105,108)))):
        cap=(5397,8008,11743,15989,21182)[index]
        ids=[j for j in range((25,26,27,28,28)[index],(7,7,8,8,8)[index]-1,-1) if j not in (22,24)]
        rows,root,star=coefficients(cap,ids,23 if l<98 else 29)
        prices=[central_average(L,l,r,cap,rows,root,star) for L in (l,r)]
        net=min(p-Decimal(s) for p,s in zip(prices,centers[index]))
        print("central",l,r,*prices,net,flush=True)
        assert net>=Decimal((".00167012",".00094920",".00137362",".00109623",".00031949")[index])
    print("max lambda for upper, root",
        max(z for (*_,ds),z in stats.items() if len(ds)>1),
        max(z for (*_,ds),z in stats.items() if len(ds)==1))


if __name__=="__main__":
    with source.source():
        replay()
