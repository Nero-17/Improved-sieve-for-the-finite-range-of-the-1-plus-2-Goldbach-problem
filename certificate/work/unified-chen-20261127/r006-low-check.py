"""Finite upper wheel and continuous endpoint comparison in the low range."""
import ast
from functools import cache
from math import isqrt, prod
from pathlib import Path
from fractions import Fraction as Q
from itertools import pairwise
from itertools import combinations

here=Path(__file__).parent
def library(name):
    file=here/name
    tree=ast.parse(file.read_text(encoding="utf8"))
    tree.body=[n for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef,ast.Assign,ast.Expr)) and (not isinstance(n,ast.Expr) or isinstance(n.value,ast.Constant) or getattr(getattr(n.value,'func',None),'attr','')=='insert') and (not isinstance(n,ast.Assign) or not any(getattr(t,'id',None) in ['v','switch_exp','switch','g_at_one','left_tail','pp','u'] for t in n.targets))]
    gl={'__file__':str(file)};exec(compile(tree,str(file),'exec'),gl)
    return gl
old=library('r004-small-wheel.py')
ordlib=library('r004-ordinary-check.py')
I=old['I'];root=old['root'];log=old['log'];exp=old['exp'];as_text=old['as_text'];scale=old['SCALE']
primes=[i for i in range(3,16002,2) if all(i%j for j in range(3,isqrt(i)+1,2))]
ordlib['primes']=[2]+primes
def V(ps):return prod(Q(p-2,p-1) for p in ps)
def square(lo,hi,Z,cap):
    assert Z<=lo/10 and 12*Z>hi and exp(Z).lo>I(114).hi
    vz=V([p for p in primes if p<=cap]);v7=V([3,5,7]);v17=V([p for p in primes if p<=17])
    u=Q('.15')*lo;assert exp(u).lo>I(600).hi
    easy=I(Q('1.52'))/(exp(Z)*Z)
    short=I(Q('.002584')-sum(Q(1,p*(p-1)) for p in primes if 71<p<=cap))
    return v17/(2*vz)*I(Q(min(easy.hi,short.hi),scale))+(v7-v17)/(2*vz)*I(Q('1.503'))/(exp(u)*u)+Q('.000380221')
def multiply(a,b):return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+2*a[1]*b[1]+a[2]*b[0]]
def short_prime_sum(x,j):
    assert 7<=x<11**4 and j in (0,1)
    wheel=[2,3,5,7]
    total=sum(p**j for p in wheel)-1
    for k in range(5):
        for s in combinations(wheel,k):
            d=prod(s);v=x//d
            total+=(-1)**k*(v if j==0 else d*v*(v+1)//2)
    for p in primes:
        if p*p>x:break
        if p<=7:continue
        total-=p**j*sum(q**j for q in primes if p<=q<=x//p)
        if p**3<=x:
            for q in primes:
                if p*q*q>x:break
                if q>=p:
                    total-=(p*q)**j*sum(r**j for r in primes if q<=r<=x//(p*q))
    return total
def tail_boxes(exact,w):
    assert exact>=127
    knots=[exact]+[a for a in (251,365,527,761,1097,1559,2221,3163,4517,6421,9151) if exact<a<w]+[w]
    boxes=[]
    for a,b in pairwise(knots):
        n=short_prime_sum(b,0)-short_prime_sum(a,0);s=short_prime_sum(b,1)-short_prime_sum(a,1)
        if n:
            mean=Q(s,n)
            boxes.append((a,b,n,mean,n*(b-mean)/(b-a),n*(mean-a)/(b-a)))
    return boxes
def moment(head,cap,exact=None):
    H=[p for p in primes if p<=head];T=[p for p in primes if head<p<=cap]
    if exact is None or exact>=cap:
        exact=cap
        assert sum(Q(1,p-1) for p in T)<1
    T=[p for p in T if p<=exact]
    result=[]
    for sigma in (0,1):
        def v(p):return root(I(Q(2*p-3,p*(p-2)))) if sigma else I(1)
        a=[I(1),I(0),I(0)];d=[[I(j==0),I(0),I(0)] for j in range(3)]
        for p in H:
            x=v(p);l=log(p);a=multiply(a,[1+x,x*l,x*l*l])
        for p in T:
            x=v(p)*Q(p-2,p-1);l=log(p);component=[x,x*l,x*l*l]
            for j in (2,1):
                d[j]=[s+t for s,t in zip(d[j],multiply(d[j-1],component))]
        if exact<cap:
            s=[I(0),I(0),I(0)]
            for lo_p,hi_p,n,mean,left,right in tail_boxes(exact,cap):
                for j in range(3):
                    def power(x):return prod([log(x)]*j,start=I(1))
                    if sigma:
                        s[j]+=root(I(2))*(left*power(lo_p)/root(I(lo_p))+right*power(hi_p)/root(I(hi_p)))
                    else:s[j]+=n*power(mean)
            old_d1=d[1]
            d[1]=[x+y for x,y in zip(d[1],s)]
            d[2]=[x+y+z/2 for x,y,z in zip(d[2],multiply(old_d1,s),multiply(s,s))]
        a=multiply(a,list(map(sum,zip(*d))));a[0]-=1
        result.append(a)
    return result
def pair_factor(head,cap):
    H=[p for p in primes if p<=head];T=[p for p in primes if head<p<=cap]
    gs=[Q(1,p-1) for p in T]
    B=1-sum(gs)+sum(gs[i]*t for i in range(len(gs)) for t in gs[i+1:])
    return B/V(T)
def outer(L,beta,Z,gap,step=Q(1,4),parts=None):
    Y=beta*L;end=L-2*Y
    def bracket(u):
        d=end-u
        if not d:return I(0)
        f={2:1,3:-1-1/L,4:1/(2*L),5:1/(6*L),6:1/(12*L),7:1/(4*L)}
        m0=m1=m2=I(0)
        for k,c in f.items():
            z=exp(-k*d);kd=k*d
            m0+=c*(1-z)/k;m1+=c*(1-(1+kd)*z)/k**2
            m2+=c*(2-(2+2*kd+kd*kd)*z)/k**3
        x=(d-m1/m0)/Y
        val=m0*ordlib['log_interval'](1+x)/(1+x/2)
        return old['Interval']((val-(m2-m1*m1/m0)/Y**2).lo,val.hi)*Q(3,2)/beta
    grid=[Z+(end-Z)*j/parts for j in range(parts+1)] if parts else [Z]+[j*step for j in range(int(Z/step)+1,int(end/step)+1) if j*step<end]+[end]
    val=I(0);g=[bracket(u) for u in grid]
    val-=gap*(g[0].lower() if gap>=0 else g[0].upper())
    for (l,r),(a,b) in zip(pairwise(grid),pairwise(g)):
        slope=(b.upper()-a.upper())/(r-l)
        val+=(a.upper()-l*slope)*log(r/l)+slope*(r-l)
        val+=L/(4*Y**3)*((r*r-l*l)/2-l*r*log(r/l))
        disc=old['rho'](l).hi
        if I(r).hi<=log(10**8).lo:disc=min(disc,(2*exp(-l/2)/l).hi)
        val+=Q(disc,scale)*(a.upper()-b.lower())
    return val
def wheel(lo,hi,beta,Z,head,cap,sift=None,exponential=False,parts=None,exact=None):
    sift=cap if sift is None else sift
    assert 16000>=sift>=cap>=head
    ps=[p for p in primes if p<=cap];volume=V(ps)
    assert log(cap).hi<I(Z).lo and I(Z).hi<log(next(p for p in primes if p>cap)).lo
    discrepancy=Q((Q(1,2)+sum(Q(1,p) for p in ps)-log(Z)-Q('.26157')).lo,scale)
    qmass=log((1-2*beta)*hi/Z)+old['rho']((1-2*beta)*lo)-discrepancy
    h=(1-2*beta)/beta
    curvature=qmass/(4*beta)*((2*h*h+2*h)/lo**2+Q(25,6)/lo**3)
    allowance=curvature*(hi-lo)**2/8
    if exponential:
        lam=Q(1,8)
        assert (lam*lo>=2+Q(7,2)*h and h<=1 and 1-2*beta-Z/hi<=beta)
        assert beta>lam and beta*(beta-lam)*lo>2*beta-lam
        allowance=Q(0)
    joint=old['pair_error'](lo,hi,beta*lo,beta*hi,Z,discrepancy)
    mid=globals().get('switch_middle')
    if mid:
        import runpy
        ratio,moments=runpy.run_path(str(here/'r006-low-switched-two.py'))['data'](globals(),head,mid,cap,sift)
    elif exact is not None and exact<sift:
        assert cap<=exact
        gs=[Q(1,p-1) for p in primes if head<p<=exact]
        low=sup=sum(gs);squares=sum(g*g for g in gs)
        for a,b,n,mean,left,right in tail_boxes(exact,sift):
            low+=n/(mean-1);squares+=n/(mean-1)**2
            sup+=left/(a-1)+right/(b-1)
        assert low>0 and sup<1
        ratio=(1-low+low*low/2-squares/2)/V([p for p in primes if head<p<=cap])
    else:
        ratio=pair_factor(head,sift)*V([p for p in primes if cap<p<=sift])
    old['log_moments']=moments if mid else lambda _:moment(head,sift,exact)
    old['survival']=lambda _:V([p for p in primes if p<=head])
    upper_excess=sum(Q(1,p*(p-1)) for p in primes if cap<p<=min(sift,exact or sift))
    if exact is not None and exact<sift:
        for a,b,n,mean,left,right in tail_boxes(exact,sift):
            upper_excess+=left/(a*(a-1))+right/(b*(b-1))
    x=(1-2*beta-Z/hi)/beta
    qmass=log((hi-2*beta*hi+Q('.2'))/Z)+old['rho'](lo-2*beta*lo+Q('.2'))-discrepancy
    correction=upper_excess*(log(1+x)/(1+x/2)/(4*beta)+joint/qmass)/volume
    arr=[]
    for L in (lo,hi):
        if globals().get('use_cubic',False):
            import runpy
            cub=runpy.run_path(str(here/'r006-outer-cubic.py'))
            cub['outer'].exp_log_integral=cub['exp_integral']
            sharp=cub['bound'](L,beta,Z,cap)
            if isinstance(sharp,tuple):sharp=sharp[0]
        elif parts==-1:
            root_bounds={('44.5','4.45'):'.1536447204',('52','4.45'):'.1942355259',('52','5.19'):'.1598491128',('60','5.19'):'.1972601833'}
            sharp=I(Q(next(v for (l,z),v in root_bounds.items() if Q(l)==L and Q(z)==Z)))
        elif parts==-2:
            import runpy
            sharp=runpy.run_path(str(here/'r006-outer-polynomial.py'))['outer'](L,beta,Z,cap,9)
        else:sharp=outer(L,beta,Z,discrepancy,parts=parts)
        mass=sharp+joint+allowance
        sp,_=old['spectral'](head,beta,Z/hi,base=lo,threshold=L,exact_volume=volume)
        if sift>cap:
            assert (mass*ratio*exp(hi/(Z*(cap-1)))).hi<I(Q(1,2)).lo
        arr.append((mass*ratio+correction,sp))
    return arr
def ordinary(lo,hi,beta,cap,factor):
    cuts=[int(factor*t) for t in ordlib['refined_cuts']]
    rules=[(h,cap if t==71 else t,j) for h,t,j in ordlib['ordinary_35_refined']]
    data=ordlib['formula'](beta,cap,cap,rules,cuts,cap)
    assert I(cuts[-1]).hi<exp(beta*lo).lo
    allowance=max(Q(0),Q((I(data[1])/lo**2-Q(3,2)*data[2]*exp(-hi/2)).hi,scale))*(hi-lo)**2/8
    return [ordlib['evaluate'](beta,data,l)-allowance for l in (lo,hi)]
def ordinary_moving(lo,hi,beta,cap,factor,speed=Q(1,2),custom=None,coeff=None,refine=False):
    cuts=[int(factor*t) for t in ordlib['refined_cuts']]
    rules=[(h,cap if t==71 else t,j) for h,t,j in ordlib['ordinary_35_refined']]
    roothead,rootdegree=17,3
    if custom:
        cuts,rules,(roothead,rootdegree)=custom
    while cuts and log(cuts[-1]).lo >= I(beta*lo).hi and (log(cuts[-1])+speed*(hi-lo)).lo>=I(beta*hi).hi:
        cuts.pop()
        rules.pop()
    root_princ,_,root_log=ordlib['sieve_data'](roothead,cap,rootdegree)
    m,A,C=zip(*((coeff(opt) if coeff else ordlib['sieve_data'](*opt)) for opt in rules))
    if globals().get('monotone_majorant'):
        from itertools import accumulate
        m=list(accumulate(m,max));A=list(reversed(list(accumulate(reversed(A),max))))
        C=[I(Q(n,scale)) for n in reversed(list(accumulate((v.hi for v in reversed(C)),max)))]
    V0=V([p for p in primes if p<=cap])
    assert list(m)==sorted(m) and all(C[i].lo>=C[i+1].hi and A[i]>=A[i+1] for i in range(len(cuts)))
    D0=Q(1,2)+sum(Q(1,p) for p in primes if p<=cap)-ordlib['log_interval'](log(cap))-Q('.261497213')
    S0=Q('.002584')-sum(Q(1,p*(p-1)) for p in primes if 71<p<=cap)
    err=m[0]*(S0-D0)
    for j,t in enumerate(cuts):
        tail_bound=I(Q('1.52'))/(t*log(t)) if t>=114 else I(S0)
        err+=(m[j+1]-m[j])*tail_bound
    tail_err=max(Q((2*exp(-beta*lo/2)/(beta*lo)).hi,scale),Q('.12')*Q('18.42')*Q(exp(-Q('18.42')/2).hi,scale) if (beta*hi>Q('18.42')) else Q(0))
    err+=m[-1]*tail_err
    # D at internal thresholds is positive through 1e8 and >=-rho above it.
    err+=sum((m[j+1]-m[j]) for j,t in enumerate(cuts) if (log(t)+speed*(hi-lo)).hi>=log(10**8).lo)*Q('.000222')
    drift=m[-1]/(2*V0*lo**2)
    if refine:
        for j,t in enumerate(cuts):
            top=Q((log(t)+speed*(hi-lo)).hi,scale)
            drift-=(m[j+1]-m[j])/(2*V0)*min(1/hi**2,speed**2/top**2)
        k=6*exp(-hi/2)*Q(50,193)/(2*V0)
        def term(u,t,aa,cc):
            return t*(Q('1.002')*aa+cc*(I(1)/u+I(Q(3,2))/(u*u)))
        v=I(beta*hi)
        cur=k*(Q(1,2)-beta)**2*term(v,exp(beta*hi),A[-1],C[-1])
        for j,t in enumerate(cuts):
            v=log(t)+speed*(hi-lo)
            cur+=k*(Q(1,2)-speed)**2*term(v,I(t)*exp(speed*(hi-lo)),A[j]-A[j+1],C[j]-C[j+1])
        drift=max(0,drift-Q(cur.lo,scale))
    bend=drift*(hi-lo)**2/8
    ans=[]
    for L in (lo,hi):
        logs=[log(cap)]+[log(t)+speed*(L-lo) for t in cuts]+[I(beta*L)]
        clipped=[u if u.hi<=logs[-1].lo else logs[-1] if u.lo>=logs[-1].hi else I(beta*L) for u in logs]
        h=err+sum(m[j]*ordlib['log_interval'](clipped[j+1]/clipped[j]) for j in range(len(m)))
        def theta_upper(t):
            return t*Q('1.002')
        def counts(t,u):
            return t*(1+I(Q(3,2))/u)/u
        y=exp(beta*L)
        chr=A[-1]*theta_upper(y)+C[-1]*counts(y,beta*L)
        for j,t in enumerate(cuts):
            v=I(t)*exp(speed*(L-lo)); u=logs[j+1]
            chr+=(A[j]-A[j+1])*theta_upper(v)+(C[j]-C[j+1])*counts(v,u)
        # Drop the two endpoint savings to preserve concavity of the error.
        zerr=2+Q(50,193)*(root_log+chr/2)/V0
        ans.append((root_princ-h/2)/V0-6*zerr*exp(-L/2)-bend)
    return ans

if __name__=='__main__':
    import sys
    lo,hi,beta,Z=map(Q,sys.argv[1:5]);head,cap=map(int,sys.argv[5:7])
    ans=wheel(lo,hi,beta,Z,head,cap)
    print([(as_text(x,True,9),as_text(y,True,9),as_text(x+y,True,9)) for x,y in ans],flush=True)
    for f in map(Q,sys.argv[7:]):
        for ff in ((ordinary_moving,) if hi*beta>Q('18.42') else (ordinary,ordinary_moving)):
            oo=ff(lo,hi,beta,cap,abs(f))
            print(ff.__name__,f,[(as_text(o,False,9),as_text(o-x-y-Q('.00231022'),False,9)) for o,(x,y) in zip(oo,ans)])
