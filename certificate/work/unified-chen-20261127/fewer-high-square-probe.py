"""Exact Selberg support and local directed Rosser prices at 72 and 90."""
from bisect import bisect_left
from decimal import Decimal
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import ceil, isqrt

rank=import_module('r011-ordinary-two-cells-independent')
prefix=import_module('r011-ordinary-layer-prefix-review')
G=import_module('r011-ordinary-three-groups')
B,I=rank.B,rank.enclose
gamma2=B('3.562144835','3.562144837')
P=prefix.P
def hi(x):return B(x.hi)
def lo(x):return B(x.lo)
def mx(x,y):return B(max(x.lo,y.lo),max(x.hi,y.hi))
def mn(x,y):return B(min(x.lo,y.lo),min(x.hi,y.hi))
def rho(x):return B('.12')*x*(-x/2).exp()


@cache
def primes(n):
    p=bytearray(b'\1')*(n+1)
    p[0:2]=b'\0\0'
    for k in range(2,isqrt(n)+1):
        if p[k]:p[k*k::k]=bytes(1+(n-k*k)//k)
    return [k for k in range(2,n+1) if p[k]]


@cache
def labels(L,a):
    z=I(a*L).exp()
    assert int(z.lo)==int(z.hi)
    volume=B(1); max_Vlog=I(Q(7397,9987)); whole=B(0)
    for p in primes(int(z.lo)):
        whole+=1/B(p)
        if p==2:continue
        if p>=13:max_Vlog=mx(max_Vlog,volume*B(p).log())
        volume*=1-1/B(p-1)
    Y=I(a*L)*volume
    return Y,lo(mn(B(1),Y/max_Vlog)),whole


def divisors(n,z):
    active=[1]*(n+1)
    for p in primes(n):
        if p<7 or p>z:
            for k in range(p,n+1,p):active[k]=0
        else:
            for k in range(p*p,n+1,p*p):active[k]=0
            for k in range(p,n+1,p):active[k]*=p-2
    return [(m,active[m]) for m in range(1,n+1) if active[m]]


@cache
def square(L,a,d,b):
    """All continuous real prime exponents from d to b at the given L."""
    Y,k,harmonic=labels(L,a)
    volume=Y/I(a*L)
    radius=I(Q(73,50))/(I(L).log()/2).exp()
    low=radius*I((Q(1,4)-b/2)*L).exp()
    high=radius*I((Q(1,4)-d/2)*L).exp()
    assert int(low.lo)==int(low.hi) and int(high.lo)==int(high.hi)
    terms=divisors(int(high.lo),int(I(a*L).exp().lo))
    cuts=[(low,0)]+[(B(m),m) for m,u in terms if low.hi<m<high.lo]+[(high,0)]
    # On each open interval, Z=S-n/R and t=n/R-U/R^2.
    count,total=0,0
    h=B(0)
    for m,u in terms:
        if m>int(low.lo):break
        count+=1; total+=u; h+=1/B(u)
    table=dict(terms)
    physical_level=B(1); maximum=B(0); min_t=B(1)
    c=gamma2*Y/I(Q(3,8))
    for (start,entered),(end,following) in zip(cuts,cuts[1:]):
        if entered:
            count+=1; total+=table[entered]; h+=1/B(table[entered])
        for R in (start,end):
            t=(count-total/R)/R
            maximum=mx(maximum,t);min_t=mn(min_t,t)
            x=I(Q(1,2))-2*(R/radius).log()/L
            physical_level=mn(physical_level,x+c*(h-count/R)/L)
        vertex=I(Q(2*total,count))
        if start.lo<=vertex.hi and vertex.lo<=end.hi:
            maximum=mx(maximum,I(Q(count*count,4*total)))
    beta=I(24*Q(73,50)**2*Q(25,193))
    return physical_level,maximum,min_t,beta*maximum,low,high


def singleton(L,a,t,d):
    z=I(a*L).exp()
    physical=primes(int(z.lo))
    volume,local=B(1),B(0)
    result=B(0)
    total=len(physical)
    for j,r in enumerate(physical,1):
        if r>=11:
            A=3*B('.7397')/(B('.9987')*volume)
            h=mn(d*L,t*L-A)
            full=total-j
            extra=B(0) if h.hi<I(a*L).lo else mx(B(0),h.exp()*P(h)-total)
            result+=(j-4-2*mn(B(1),local))*(full+extra/2)
            local+=1/B(r-1)
        if r>2:
            volume*=1-1/B(r-1)
    return result*(-t*L).exp()


def support(L,a,theta,d,b,improved=False):
    Y,k,actual=labels(L,a)
    aq=a
    a,d,b=map(I,(a,d,b)); t=I(theta)/k
    v=a*L;w=(t-d)*L/3;nu=I(theta)-3*a
    assert w.hi<v.lo and w.lo*(3)>2*v.hi and v.lo>B('4.6').hi
    assert (w.exp()).lo>11 and (t*L+B(105).log()).hi < (B('.6')*L).lo
    assert nu.lo>a.hi and (nu*L).lo>4
    parts=[B(0) for _ in range(3)]
    for r,m,dr,j in G.physical_weights():
        U=t*L-dr; ell=U-2*v-4
        threshold=mx(ell,v); S=actual-j
        assert S.lo>=0 and U.lo>4
        minor=0 if ell.hi<=v.lo else B(-4).exp()*P(ell)*P(v)*P(v)/4
        parts[0]+=m*((-U/2).exp()+((3*a-t)*L+dr).exp()*P(v)*P(v)*P(v)/6+minor)
        parts[1]+=m*(B('1.002')/U*(1+1/(U-4))+1/(2*v))*(prefix.cosh(S)-1-S*S/2)
        pair=(dr-w).exp()*P(w)*P(w)*(3-2*(w-v).exp())
        parts[2]+=m*mn(pair,S*S)/(4*threshold)
    single=3*(-w).exp()*P(w)*(P(w)+(-w).exp())*((-d*L/6).exp()+P(d*L/2))/2
    if improved:
        single=mn(single,singleton(L,aq,t,d))
    log251=B(251).log(); harm=actual-sum((1/B(p) for p in primes(251)),B(0))
    W=P(log251)/log251/251*(B('1.002')*(2-B(-1).exp()*(1-(log251/(log251+1))*(log251/(log251+1))))-B(232)/251)
    tail=W*((-nu*L/2).exp()+(B('1.002')/(nu*L)*(1+1/(nu*L-4))+1/(2*v))*(prefix.cosh(harm)-1))
    # The all-r singleton bound includes the large-r singletons.
    alpha=I(Q(50,193));K=B('.600001')+alpha*(t*L+B(105).log()/2)
    prefactor=15*v/Y*(K-4*alpha-B('.6575'))*((t-B('.5'))*L).exp()
    rest=15*v/Y*K*(64*((2*a-B('.5'))*L).exp()+B(-L/2).exp()+((d-B('.5'))*L).exp())
    prune=d if improved else b
    rest+=48*v/Y*((3*L**2+30*L+50)*((t-1)*L).exp()+I(Q(L,4))*((t+prune-1)*L).exp())
    rest+=40*v*L/Y*B(-L).exp()
    return [prefactor*u for u in [*parts,single,tail]]+[rest]


def ledger(L,theta,improved,cq=Q(31,96),bq=Q(65,192),sigma_override=None):
    aq,dq=Q(3,32),Q(21,80)
    sigma=square(L,aq,dq,bq)[0] if sigma_override is None else I(sigma_override)
    sigma=lo(sigma)
    Y,k,_=labels(L,aq)
    base,J,df=rank.coefficients(theta)
    a,d,c,b=map(I,(aq,dq,cq,bq))
    theta_b=I(theta)
    v=lambda s:1/(s.exp()-1)
    high=B('1.78108')*a/sigma*((c*(sigma-d)/(d*(sigma-c))).log()+
        (b*(b/c).log()+(b-sigma)*((sigma-c)/(sigma-b)).log())/(b-c))
    abel=B('1.78108')*a*((B('.000222')+rho(d*L)+v(a*L))/(theta_b-d)
            +(2*rho(d*L)+v(d*L))/(sigma-b))
    # The final ordinary square and endpoint bound before its rounding at 108.
    fee=(-a*L).exp()*B(9)*B('1.52')/(64*B('.70'))
    fee+=a*L/B('.70')*(12*I(-3*Q(L,10)).exp()+B('.22')*I(-Q(L,5)).exp())
    fee+=50*L*L*(-c*L).exp()
    eps=2*(-a*L/2).exp()/(a*L)
    tau=B(33)/40*(B(5)/16)*a/Y
    prim=lambda x:(x/(theta_b-x)).log()/(theta_b*theta_b)+1/(theta_b*(theta_b-x))
    J+=B('3.56214')*a*a*(prim(d)-prim(theta_b-3*a))-B('3.56216')*a*a*(
        B('.000222')+eps+v(a*L)/a)/((theta_b-d)*(theta_b-d))
    gain=3/(8*tau)*(df+J/2)/L-B('.000035')*tau*tau*L*L*(1+((d/a).log()+B('.000222')+eps+v(a*L))/2)
    sp=support(L,aq,theta,dq,bq,improved)
    principal=base-high-abel-fee
    ordinary=principal+mx(gain,B(0))-sum(sp,B(0))
    return ordinary,principal,high,abel,fee,gain,sp


if __name__=='__main__':
    a,d,b=map(Q,('3/32','21/80','65/192'))
    for L in (72,90):
        Y,k,_=labels(L,a)
        effective,t,_,absorb,rl,rh=square(L,a,d,b)
        print('square',L,'Y/k',Y.lo,k.lo,'effective',effective.lo,effective.hi,'max M/R',t.hi,'absorb',absorb.hi,'R',rl.lo,rh.hi,flush=True)
        for theta in (Q('0.465'),Q('0.475'),Q('.482')):
            sp=support(L,a,theta,d,b)
            print('physical Rosser',L,theta,'K-fourier',*[round(float(x.hi),8) for x in sp],
                  'sum',sum(sp,B(0)).hi,flush=True)
