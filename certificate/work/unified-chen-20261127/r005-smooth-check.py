"""Directed fixed-point verification of the ordinary squarefree-smooth multiplier."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt,prod,ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.parent/'our-proof-chen-source'/'certificate'))
from bounds import I,Interval,SCALE,exp,log

S=10**9
coupled_prime_tail=False
@cache
def primes(limit):
    return tuple(p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1)))
small=primes(107)
def up(v):return Q(I(v).hi,SCALE)
def lo(v):return Q(I(v).lo,SCALE)
def scaled(v):return -(-I(v).hi*S//SCALE)
def ceildiv(v,w):return -(-v//w)
def root(x):
    y=I(x)
    return Interval(isqrt(y.lo*SCALE),isqrt(y.hi*SCALE)+1)
def logerr(t):return Q('.12')*t*t*exp(-t/2)
def rho(t):return Q('.12')*t*exp(-t/2)
sq_sum=sum((log(p)/p for p in small if p!=2),I(0))

@cache
def grid(c,Z0,Z1,M):
    W=tuple(p for p in small if p<=min(19,c));k=len(W)
    delta=prod(Q(p-1,p) for p in W)
    C=2**(k-2)
    mu=prod(1/(1-Q(1,1)/lo(root(p))) for p in W)
    F=[]
    for j in range(M+1):
        t=Q(j,M)*Z0
        candidates=[scaled((prod(Q(p-1,p) for p in W[:i])+Q(2)**(i-2)*exp(-t))/delta)
                    for i in range(1,k+1)]
        candidates.append(scaled((1+C*exp(-t)/delta+Q(1,4345)/delta**2+mu*exp(-t/2)/delta)/2))
        F.append(min(candidates))
    assert all(b<=a for a,b in zip(F,F[1:]))
    Ctail=[]
    for i in range(5*M):
        f=exp(-Q(i,M)*Z0)/Z0
        if i<M:
            v=max(Q(i,M),lo(log(max(c,107)))/Z1)
            t=max(Q(4),v*Z0)
            kap=min(up(1-(Q('1.57')+sq_sum-logerr(Z0))/Z1),
                    up(1-v+(logerr(t)+logerr(Z0))/Z0))
            assert kap>=0
            prime_mass=I(kap)
            for p in small:
                if p>c and up(log(p))>=Q(i,M)*Z0:prime_mass+=log(p)/(p*Z0)
            if coupled_prime_tail:
                excluded=sum((log(p)/p for p in small if p>2 and
                              (p<=c or up(log(p))<Q(i,M)*Z0)),I(0))
                retained=Q('1.57')+excluded-logerr(Z0)
                assert lo(retained)>0
                prime_mass=min(up(prime_mass),up(1-retained/Z1))
            f+=prime_mass
        Ctail.append(scaled(f))
    for j in range(M+1,5*M+1):
        v=Ctail[0]*F[j-1]
        v+=sum(Ctail[i]*(F[j-i-1]-F[j-i]) for i in range(1,j))
        F.append(min(F[-1],ceildiv(M*v,S*j)))
    return F

@cache
def quotient(c,Z0,Z1,M,k0,front,theta_over_a,b_over_a):
    breaks=([x for x in map(Q,('1','1.8','2.1','2.4','2.7','3','3.3')) if x<b_over_a]
           +[b_over_a]) if front else [Q(1),b_over_a]
    groups=[]
    for l,h in zip(breaks,breaks[1:]):
        ga=min(1,(theta_over_a-l)/(3*k0)) if front else Q(1)
        F=grid(c,ga*Z0,ga*Z1,M)
        n=12 if front else 2*M
        weights=[]
        for i in range(n):
            t=l+(h-l)*i/n;z=t+(h-l)/n
            weights.append((z,up(log(z/t))))
        groups.append((ga,F,weights,up(rho(l*Z0))))
    return groups
def coeffs(c,Z0,Z1,M,k0,U,front,theta_over_a,b_over_a):
    f=grid(c,Z0,Z1,M)
    rootfee=Q(f[int(M*U)],S);upper=Q(0)
    if isinstance(front,tuple):
        for l,h in zip((Q(1),)+front,front+(b_over_a,)):
            ga=min(1,(theta_over_a-l)/(3*k0))
            F=grid(c,ga*Z0,ga*Z1,M)
            previous=l
            cuts=[U-ga*Q(j,M) for j in range(len(F)-1,0,-1)
                  if l<U-ga*Q(j,M)<h]+[h]
            for endpoint in cuts:
                mid=(previous+endpoint)/2
                q=Q(F[max(0,int(M*(U-mid)/ga))],S)
                upper+=up(log(endpoint/previous))*q/2
                previous=endpoint
            upper+=up(rho(l*Z0))*Q(F[max(0,int(M*(U-h)/ga))],S)
        return rootfee+upper
    if isinstance(front,int) and front>1:
        prev=0;amount=0
        for h,ga,F,mass in finegroups(c,Z0,Z1,M,k0,theta_over_a,b_over_a,front):
            iw=max(0,int(M*(U-h)/ga))
            iz=max(0,int(M*(U-h)))
            cell=min(F[iw],f[iz])
            prev=max(prev,cell)
            amount+=mass*prev
        return rootfee+Q(amount,2*S*S)+up(rho(Z0))*Q(prev,S)
    for ga,F,weights,error in quotient(c,Z0,Z1,M,k0,front,theta_over_a,b_over_a):
        for h,term in weights:
            q=Q(F[max(0,int(M*(U-h)/ga))],S)
            upper+=term*q/2
        upper+=error*q
    return rootfee+upper
@cache
def finegroups(c,Z0,Z1,M,k0,thetaa,ba,ngrid):
    rows=[]
    for i in range(ngrid,ceil(ba*ngrid)):
        l=Q(i,ngrid);h=min(ba,l+Q(1,ngrid))
        ga=min(1,(thetaa-l)/(3*k0))
        rows.append((h,ga,grid(c,ga*Z0,ga*Z1,M),scaled(log(h/l))))
    return rows

@cache
def costs(k0,limit):
    V=Q(1);a=[]
    for j,p in enumerate(primes(limit)):
        if p>=11:
            # Keep the lower logarithm for U, the upper real K for its multiplier.
            s=(I(-3*Q('.7397')/(k0*V)) if p<=251 else -3*log(p))
            K=up(exp(up(s))) if p<=251 else Q(1,p**3)
            a.append((j+1,p,lo(s),K))
        if 2<p<=251:V*=Q(p-2,p-1)
    return a

def bound(left,right,M=32,front=True,a=Q('.1'),bcut=Q('.3'),theta=Q('.4786'),siblings=False,
          ranges=None,exact=False,compress_tail=False,tail_bound=Q('.00022817'),tail_start=19,
          split_tail=False,label_parts=1):
    a,bcut,theta=map(Q,(a,bcut,theta))
    z0,z1=a*left,a*right
    assert z0>=18
    k0=Q('.9987') if z0<20 else Q('.99889')
    t=theta/k0
    if ranges is None:
        ranges=[(11,11),(13,13),(17,17),(19,31),(37,71),(73,127),
                (131,251),(257,997),(1009,5003)]
    count=I('.171025')*Q('.000005165551')
    B=Q('.6')+Q(50,193)*(t*left+log(105)/2)+Q('.000001')
    charged=count*B
    remaining=Q(0);moment=I(0)
    sibling_fees={}
    prime_costs=costs(k0,251 if compress_tail else 5003)
    for j,p,s,K in prime_costs:
        n=j-4
        total=n-2*min(1,remaining)
        # The negative label expression is needed from above for the fee.
        logk=up(log(K)) if p<=251 else -3*lo(log(p))
        sibling_fees[p]=total*(Q('.6')+Q(50,193)*(t*left+logk+log(p)+log(105)/2))+Q(50,193)*moment+Q('.000001')*n
        remaining+=Q(1,p-1);moment+=(1-Q(1,p-1))*log(p)
    rows=[]
    for c,b in ranges:
        delta=prod(Q(p-1,p) for p in small if p<=min(c,19))
        mass=I(0);base=Q(0);mx=Q(0)
        for j,p,s,K in prime_costs:
            if c<=p<=b:
                U=t/a+s/z0
                val=coeffs(c,z0,z1,M,k0,U,front,theta/a,bcut/a)
                if label_parts>1 and p<=251:
                    average=val
                    for i in range(1,label_parts):
                        ratio=1-Q(i,label_parts*(p-1))
                        U=t/a+s/(ratio*z0)
                        multiplier=up(exp(up(log(K))/ratio))/K
                        average+=multiplier*coeffs(c,z0,z1,M,k0,U,front,theta/a,bcut/a)
                    val=average/label_parts
                if label_parts<0 and p<=251:
                    pieces=-label_parts
                    decay=-up(log(K))/(p-1)
                    average=Q(0)
                    for i in range(pieces):
                        ratio=1-Q(i+1,pieces*(p-1))
                        U=t/a+s/(ratio*z0)
                        factor=up((exp(-decay*i/pieces)-exp(-decay*(i+1)/pieces))/decay)
                        average+=factor*coeffs(c,z0,z1,M,k0,U,front,theta/a,bcut/a)
                    val=average
                base+=(j-4)*K*delta
                mass+=val*(j-4)*K*delta;mx=max(mx,val)
                charged+=val*K*delta*(sibling_fees[p] if siblings else (j-4)*B)
        if compress_tail and b==5003:
            U=t/a-3*up(log(5003))/z0
            assert 19<=tail_start<=251
            val=coeffs(tail_start,z0,z1,M,k0,U,front,theta/a,bcut/a)
            tail_mass=delta*tail_bound
            tail_d=val*tail_mass
            if split_tail:
                U=t/a-3*up(log(1000))/z0
                first=coeffs(tail_start,z0,z1,M,k0,U,front,theta/a,bcut/a)
                assert first<=val
                tail_d=first*tail_mass+(val-first)*delta*Q('.0000393')
            base+=tail_mass;mass+=tail_d;mx=max(mx,val)
            charged+=tail_d*B
        rows.append((c,b,scaled(mass),scaled(base),scaled(mx)))
        count+=mass
    coeff=I(6*z0*Q('2.5'))/(I('.74')*(1-rho(z0)))
    # Errors outside H*count, each before the ordinary AP normalization.
    fee=coeff*(exp((t-Q(1,2))*left)*charged
               +B*(64*exp((2*t/3-Q(1,2))*left)+exp(-Q(left,2))+exp((bcut-Q(1,2))*left)))
    return (up(fee),up(count),rows) if exact else (float(up(fee)),float(up(count)),rows)

if __name__=='__main__':
    if '--middle-short' in sys.argv:
        coupled_prime_tail=True
        groups=[(11,11),(13,13),(17,17),(19,31),(37,71),(73,127),
                (131,251),(252,5003)]
        assert up(I('1.875')/(1000*log(1000)*log(1000)))<Q('.0000393')
        cases=[(200,205,32,18,4,'.006382897','.000028818635'),
               (205,250,24,12,2,'.006559343','.000030930042')]
        for left,right,steps,outer,labels,fee_limit,count_limit in cases:
            fee,count,_=bound(left,right,steps,outer,'.0925','.305','.481',True,
                              ranges=groups,exact=True,compress_tail=True,
                              tail_bound=Q('.000146434'),tail_start=251,
                              split_tail=True,label_parts=-labels)
            assert fee<Q(fee_limit) and count<Q(count_limit)
            print(left,right,fee_limit,count_limit,flush=True)
        sys.exit(0)
    if '--middle' in sys.argv:
        coupled_prime_tail=True
        fee,count,_=bound(200,250,32,18,'.0925','.305','.481',True,
                          exact=True,label_parts=-4)
        assert fee<Q('.006366586') and count<Q('.000029128168')
        t=Q('.481')/Q('.9987')
        assert Q(1,2)-t-Q(1,200)-1/(200-26/t)>Q('.00652533')
        print('200 250 .006366586 .000029128168')
        sys.exit(0)
    if '--short' in sys.argv:
        groups=[(11,11),(13,13),(17,17),(19,5003)]
        logarithm=log(251)
        factor=I(1)+I(1)/logarithm
        upper=I(Q(75,32))*(I(1)-I(2)/(logarithm*factor*factor*factor))
        upper=upper/(251*logarithm*logarithm)-Q(54**2,2*251**3)
        assert up(upper)<Q('.000146434')
        cases=[(250,333,8,(Q('2.5'),Q('2.9')),'.005297788','.000035285188'),
               (333,4600,4,False,'.003378052','.000059268093')]
        for left,right,steps,outer,fee_limit,count_limit in cases:
            fee,count,rows=bound(left,right,steps,outer,'.0925','.305','.481',
                                 ranges=groups,exact=True,compress_tail=True,
                                 tail_bound=Q('.000146434'),tail_start=251)
            assert fee<Q(fee_limit) and count<Q(count_limit)
            print(left,right,fee_limit,count_limit,[row[2] for row in rows])
        sys.exit(0)
    cases=[(180,185,32,True),(185,190,32,True),(190,195,32,True),
           (195,200,32,True),(200,200,32,True),(200,200,8,True),(200,200,16,False)]
    for args in cases:
        fee,count,rows=bound(*args)
        print(args,'fee',fee,'count/H',count,flush=True)
        if args in [cases[0],cases[4]]:print(rows,flush=True)
