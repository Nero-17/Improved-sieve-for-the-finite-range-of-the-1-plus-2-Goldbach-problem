"""Only physical cutoffs, an exact small ordinary head and one averaged switched tail."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import gcd,isqrt,prod

first=import_module('r009-low-coefficient-review')
seven=import_module('r009-low-seven-sums')
old,m,outer,low=first.old,first.m,first.outer,first.row
both=low.inverse.both
sq=import_module('r009-low-square-single')
from bounds import I,Interval,log,log_interval,exp,as_text,SCALE


def local_odds(cap):
    assert cap<=2971
    divisors=tuple(p for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53) if p*p<=cap)
    return tuple(p for p in range(3,cap+1,2) if p in divisors or all(p%d for d in divisors))


def jet_power(z,k):
    y=m.unit
    for _ in range(k): y=m.times(y,z)
    return y


def ordinary(l,r,Z,beta,cap):
    ps=local_odds(cap)
    old.primes=ps+(next(n for n in range(cap+1,cap+100) if all(n%p for p in (2,*ps) if p*p<=n)),)
    assert cap < m.lower(exp(Z)) < old.primes[-1]
    old.coefficients.cache_clear()
    if l==52:
        ends=low.ordinary(l,r,Z,l)[1]
        h=max(p for p in ps if p*p<=4*cap)
        _,A,C=old.coefficients(h,cap,2)
        _,_,rootmark=old.coefficients(7,cap,5)
        below=(A*sum((log(p) for p in ps),I(0))+C*len(ps))/2
        assert below.hi<rootmark.lo
        vol=prod(Q(p-2,p-1) for p in ps)
        return [v+6*old.slope*exp(-L/2)*below/vol for v,L in zip(ends,(l,r))]
    def entries(start,end): return ps[bisect_right(ps,start):bisect_right(ps,end)]
    @cache
    def scalar(start,end):
        gs=[Q(1,p-1) for p in entries(start,end)]
        u,v,w=sum(gs),sum(g*g for g in gs),sum(g*g/(1+g) for g in gs)
        return u,u,v,v,w,w
    @cache
    def signed(start,end,degree):
        v=[I(1)]+[I(0)]*degree
        for p in entries(start,end):
            for j in range(degree,0,-1): v[j]+=v[j-1]/(p-1)
        return v
    @cache
    def marked(start,end,degree,weighted,ordinary):
        assert not weighted and ordinary in (1,2)
        v=[m.unit]+[m.zero]*degree
        for p in entries(start,end):
            g=Q(1,p-1);z=(I(1-ordinary*g),(1-g)*log(p),I(0))
            for j in range(degree,0,-1): v[j]=m.add(v[j],m.times(v[j-1],z))
        return v
    m.small=ps
    m.rank=lambda x:min(len(ps),bisect_right(ps,x))
    m.prime_at=lambda i:ps[i-1]
    m.scalar,m.signed,m.marked=scalar,signed,marked
    m.volume=m.volume_upper=lambda x:prod(Q(p-2,p-1) for p in entries(2,x))
    both.abc.cache_clear()
    if l==80:
        M=import_module('r009-low-ordinary-merge')
        return M.verify(rows=M.strong_shapes,cuts=M.strong_gates,refund=True,full=True)[0]
    return both.ordinary(l,r,Z,beta,cap,{60:7,68:17,73:23}[l])


@cache
def moment(x,s):
    # The seven-sum publication is used here solely to cross-check our simpler local formula.
    if s>0: return seven.prime(x,s)
    assert s in (0,-1) and x<11**4
    def A(q):
        if s==0: return sum(mu*(q//d) for d,mu in seven.divisors if d<=q)-1
        return sum(mu*d*(q//d)*(q//d+1)//2 for d,mu in seven.divisors if d<=q)-1
    def above(q): return [k for k in range(11,q+1) if gcd(k,210)==1]
    value=A(x)-sum(d**(-s)*(A(x//d)-A(d-1)) for d in above(isqrt(x)))
    for q in above(seven.floor_root(x,3)):
        for p in above(x//(q*q)):
            if p>q: value+=(q*p)**(-s)*(A(x//(q*p))-A(q-1))
    return value


def analytic_moments(left,right,brief=False):
    P=Q(1,2)+sum((Q(1,p) for p in local_odds(left)),Q(0))
    D=I(P)-log_interval(log(left))-Interval(I(Q('.26149721')).lo,I(Q('.261497213')).hi)
    X,Y=log(left),log(right); w=log(Q(right,left)); q=Q(left,right)
    upper=I(2)/(m.root(right)*Y); lower=I(0)
    one=log_interval(Y/X)-D+Interval(lower.lo,upper.hi)
    if brief:
        integral_upper=I(1-q)/(left*X)
        error=I(4)/(3*left*m.root(left)*X)
        integral_lower=I(1-q)/(left*Y)
        return one,Interval((integral_lower-D/left).lo,(integral_upper+upper/right-D/left+error).hi)
    m0=1-q; m1=1-(w+1)*q
    ilo=I(m0)/(X+m1/m0)/left
    ihi=(I(m0)/X+m1*(I(1)/Y-I(1)/X)/w)/left
    error=I(4)/(3*left*m.root(left)*X)*(1-q*m.root(q))
    two=Interval((ilo+lower/right-D/left).lo,(ihi+upper/right-D/left+error).hi)
    return one,two


def estimates(left,right,analytic=False):
    n=moment(right,0)-sum(p>7 for p in local_odds(left)) if left<=2971 else moment(right,0)-moment(left,0)
    if analytic:
        one,two=analytic_moments(left,right,analytic=='brief')
    else:
        one=moment(right,1)-moment(left,1)
        two=moment(right,2)-moment(left,2)
    if analytic not in ('count','brief'):
        avlog=log(Q(moment(right,-1)-moment(left,-1),n))
    gl=(one+two*(1+Q(1,right-1))).lower(); gu=(one+two*(1+Q(1,left))).upper()
    sqlo=(two*(1+Q(1,right-1))**2).lower()
    if analytic=='brief': gl=(one+two).lower(); sqlo=two.lower()
    spectra=[]
    l=log(left)
    for weighted in (False,True):
        if weighted:
            y=one.upper()/n; v=-log_interval(y)
            factor=m.root(Q((right-2)*(2*right-3),(right-1)**2))*n*m.root(y)
            upper=(factor,factor*v,factor*v*v)
            d=Q((left-2)*(2*left-3),(left-1)**2)*one.lower()
        else:
            if analytic in ('count','brief'):
                theta=I((1 if analytic=='brief' else Q('1.002'))*right)-sum((log(p) for p in (2,*local_odds(left))),I(0))
                lgsq=(l+log(right))*theta-n*l*log(right)
                upper=(n-gl,theta-gl*l,lgsq-gl*l*l)
            else:
                upper=(n-gl,n*avlog-gl*l,n*avlog*avlog-gl*l*l)
            d=n*(1-Q(1,left))**2
        diag=d,2*l*d,4*l*l*d
        pair=tuple((x-y)/2 for x,y in zip(m.times(upper,upper),diag))
        spectra.append((upper,pair))
    return n,gl,gu,sqlo,one,two,spectra


def mixed_switch(l,r,Z,beta,cap,head,large,analytic=False,middle=0):
    small=local_odds(cap)
    data=[p for p in small if p>(middle or head)]
    u=sum((Q(1,p-1) for p in data),Q(0));w=sum((Q(1,(p-1)**2) for p in data),Q(0))
    V=prod(Q(p-2,p-1) for p in small)
    vh=prod(Q(p-2,p-1) for p in small if p<=head)
    gap=m.lower(Q(1,2)+sum((Q(1,p) for p in small),Q(0))-log(Z)-Q('.26157'))
    blocks=[estimates(x,y,analytic) for x,y in zip([cap,*large],large)]
    g=u+sum((z[1] for z in blocks),I(0));gu=u+sum((z[2] for z in blocks),I(0))
    square=w+sum((z[3] for z in blocks),I(0))
    if middle:
        e=[I(1)]+[I(0)]*4
        for p in small:
            if head<p<=middle:
                for j in range(4,0,-1): e[j]+=e[j-1]/(p-1)
        signed=[sum(((-1)**i*e[i] for i in range(k+1)),I(0)) for k in range(5)]
        assert (e[1]+gu).hi<I(2).lo and (signed[3]-gu*signed[2]).lo>0 and signed[2].lo>0
        ratio=vh*(signed[4]-g*signed[3]+(g*g-square)*signed[2]/2)/V
    else:
        assert gu.hi<I(1).lo
        ratio=vh*(1-g+(g*g-square)/2)/V
    mom=[]
    for k in (0,1):
        h=m.unit
        for p in small:
            if p<=head: h=m.times(h,m.add(m.unit,m.small_jet(p,k,True)))
        marks=[m.small_jet(p,k) for p in data]
        one=m.zero;two=m.zero
        for v in marks:
            two=m.add(two,m.times(one,v)); one=m.add(one,v)
        for block in blocks:
            z,v=block[-1][k]
            two=m.add(two,m.add(m.times(one,z),v)); one=m.add(one,z)
        if middle:
            inner=[m.unit]+[m.zero]*4
            for p in small:
                if head<p<=middle:
                    for j in range(4,0,-1):
                        inner[j]=m.add(inner[j],m.times(inner[j-1],m.small_jet(p,k)))
            total=m.zero
            for j,outer_jet in enumerate((m.unit,one,two)):
                for inner_jet in inner[:5-j]: total=m.add(total,m.times(inner_jet,outer_jet))
            total=m.times(h,total)
        else:
            total=m.times(h,m.add(m.unit,m.add(one,two)))
        mom.append((total[0]-1,total[1],total[2]))
    outer.kernel['log_moments']=lambda p:mom
    outer.kernel['survival']=lambda p:vh
    joint=outer.kernel['pair_error'](l,r,beta*l,beta*r,Z,gap)
    mass=log(((1-2*beta)*r+Q('.2'))/Z)+outer.kernel['rho']((1-2*beta)*l+Q('.2'))-gap
    x=(1-2*beta-Z/r)/beta
    upper=sum((z[5]*(1+Q(1,left)) for left,z in zip([cap,*large],blocks)),I(0))
    coll=upper*(log(1+x)/(1+x/2)/(4*beta)+joint/mass)/V
    out=[]
    for L in (l,r):
        raw=first.radial.integral(L,beta,Z,gap)
        fee=outer.kernel['spectral'](head,beta,Z/r,base=l,threshold=L,exact_volume=V)[0]
        out.append(ratio*(I(Q(raw.hi))+joint)+coll+fee)
    return out


def run():
    for l,r,Z,beta,c,h,large,mid in ((52,60,'5.19','.35',179,17,(1097,),0),(60,68,'5.89','.3525',359,29,(2903,),0),
        (68,73,'6.5','.3525',661,37,(6007,),0),(73,80,'6.85','.3475',941,13,(10009,),113)):
        l,r,Z,beta=map(Q,(l,r,Z,beta))
        o=ordinary(l,r,Z,beta,c)
        for arrays,analytic in ((large,'count'),(large,'brief')):
            z=mixed_switch(l,r,Z,beta,c,h,arrays,analytic,mid)
            fixed=Q(sq.price(int(l),Z,beta).hi)
            net=outer.mixed(l,r,tuple(map(m.lower,o)),z,fixed)
            print(l,r,arrays,'analytic',analytic,'ordinary',*[as_text(v,False,10) for v in o], 'switch',*[as_text(v,True,10) for v in z],'net',as_text(net,False,10),flush=True)
            assert net.lo>I(Q('.0000437')).hi


if __name__=='__main__': run()
