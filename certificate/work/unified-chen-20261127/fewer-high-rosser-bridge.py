"""Freeze only the distribution and the sieve errors, with a fixed Rosser level."""
from fractions import Fraction as Q
from importlib import import_module
from bisect import bisect_right
from functools import cache

src=import_module('fewer-high-square-probe')
B,I,P=src.B,src.I,src.P
a,d=Q(3,32),Q(21,80)

@cache
def harmonic_table(h):
    z=I(a*h).exp()
    assert int(z.lo)==int(z.hi)
    p=src.primes(int(z.lo))
    H=[B(0)]
    for q in p:H.append(H[-1]+1/B(q))
    return p,H


def pair_blocks(r,dr,w,threshold,h,cutpoints,tempered=False,level=None,marked=None):
    p,H=harmonic_table(h)
    if cutpoints=='prime':
        total=B(0)
        n0=bisect_right(p,r)
        coefficient,at_low=dr.exp(),(-3*w).exp()
        for k in range(n0+1,len(p)):
            s=p[k]
            upper=coefficient*src.mn(at_low,1/B(s**3))
            # Either bound is valid for each prime. The real split only
            # chooses which upper bound is paid to each member.
            mid=min(k,max(n0,bisect_right(p,1/(s*float(upper.hi)))))
            total+=upper*(mid-n0)+(H[k]-H[mid])/s
        return total/(2*threshold)
    cuts=[r]+[q for q in cutpoints if r<q<p[-1]]+[p[-1]]
    groups=[]
    n0=bisect_right(p,r)
    for x in cuts[1:]:
        n=bisect_right(p,x)
        if n>n0:groups.append((n-n0,H[n]-H[n0],p[n0],p[n-1]))
        n0=n
    coefficient=dr.exp(); at_low=(-3*w).exp()
    result=B(0)
    density=1/threshold
    for j,(count_j,harm_j,prime_j,end_j) in enumerate(groups):
        rate=coefficient*src.mn(at_low,1/B(prime_j**3))
        ej=B(end_j).log()
        low,high=1/B(end_j),1/B(prime_j)
        cube_upper=(high*high+high*low+low*low)*harm_j-count_j*low*high*(low+high)
        cube_weight=src.mn(density,P(src.mx(threshold,level-3*ej))) if tempered else density
        box_weight=src.mn(density,P(marked)) if tempered else density
        for i,(count_i,harm_i,prime_i,end_i) in enumerate(groups[:j+1]):
            if i<j:
                n=count_i*count_j
                harmonic=harm_i*harm_j
                qden=count_i*cube_upper
            else:
                n=count_i*(count_i-1)//2
                harmonic=harm_i*harm_i*(1-1/B(count_i))/2
                qden=(count_i-1)*cube_upper/2
            if tempered:
                pair_weight=src.mn(density,P(src.mx(threshold,level-dr-ej-B(end_i).log())))
                result+=src.mn(src.mn(coefficient*at_low*box_weight*n,coefficient*cube_weight*qden),harmonic*pair_weight)
            else:
                result+=src.mn(rate*n,harmonic)*density
    return result/2


def spectrum(l,h,theta,b,pairs=(),half_single=False,tempered=False,exact_labels=False):
    a0,d0,b0=I(a),I(d),I(b)
    eps=2*(-a0*l/2).exp()/(a0*l)
    keep=1-eps-B('.000221635')
    Y=B('.741')*(1-eps)
    if exact_labels:
        Y,keep=import_module('fewer-high-actual-labels').labels(l,h)
    assert (Y/keep).lo>(B('.7397')/B('.9987')).hi
    t=I(theta)/keep; z=a0*l; w=(t-d0)*l/3
    nu=I(theta)-3*a0
    assert 2*z.hi<3*w.lo and w.hi<z.lo
    assert (t*l+B(105).log()).hi<(B('.6')*l).lo and w.exp().lo>11
    assert (a0*h).exp().hi<10**8 and z.lo> B('4.6').hi
    S=(a0*h).log()+B('.261498')+2*(-a0*h/2).exp()/(a0*h)
    parts=[B(0) for _ in range(3)]
    for r,m,dr,j in src.G.physical_weights():
        U=t*l-dr; threshold=src.mx(U-2*z-4,z)
        harm=S-j
        assert harm.lo>0 and U.lo>4
        minor=B(-4).exp()*P(threshold)*P(z)*P(z)/4
        parts[0]+=m*((-U/2).exp()+((3*a0-t)*l+dr).exp()*P(z)*P(z)*P(z)/6+minor)
        parts[1]+=m*(B('1.002')/U*(1+1/(U-4))+1/(2*z))*(src.prefix.cosh(harm)-1-harm*harm/2)
        pair=(dr-w).exp()*P(w)*P(w)*(3-2*(w-z).exp())
        pairterm=src.mn(pair,harm*harm)/(4*threshold)
        if pairs:
            pairterm=src.mn(pairterm,pair_blocks(r,dr,w,threshold,h,pairs,tempered,t*l,d0*l))
        parts[2]+=m*pairterm
    single=3*(-w).exp()*P(w)*(P(w)+(-w).exp())*((-d0*l/6).exp()+P(d0*l/2))/2
    if half_single:
        unmarked_w=(t-a0)*l/3
        unmarked=3*(-unmarked_w).exp()*P(unmarked_w)*(P(unmarked_w)+(-unmarked_w).exp())*((-a0*l/6).exp()+P(a0*l/2))/2
        single=(single+unmarked)/2
    log251=B(251).log()
    harm=S-sum((1/B(p) for p in src.primes(251)),B(0))
    ratio=log251/(log251+1)
    W=P(log251)/log251/251*(B('1.002')*(2-B(-1).exp()*(1-ratio*ratio))-B(232)/251)
    tail=W*((-nu*l/2).exp()+(B('1.002')/(nu*l)*(1+1/(nu*l-4))+1/(2*z))*(src.prefix.cosh(harm)-1))
    alpha=B(50)/193
    K=B('.600001')+alpha*(t*l+B(105).log()/2)
    disc=K-4*alpha-B('.6575')
    assert (1/B(l)+alpha*t/disc+t-B('.5')).hi<0 
    price=15*z/Y*disc*((t-B('.5'))*l).exp()
    rest=15*z/Y*K*(64*((2*a0-B('.5'))*l).exp()+(-B(l)/2).exp()+((d0-B('.5'))*l).exp())
    rest+=48*z/Y*((3*l*l+30*l+50)*((t-1)*l).exp()+B(l)/4*((t+b0-1)*l).exp())
    rest+=40*z*l/Y*B(-l).exp()
    assert (3/B(l)+t+b0-1).hi<0 and (2/B(l)+d0-B('.5')).hi<0
    return Y,eps,[price*m for m in (*parts,single,tail)]+[rest]


def bridge(l,h,theta=Q('.475'),c=Q(31,96),b=Q(65,192),sigma=Q('.4838'),pairs=(),half_single=False,tempered=False,exact_labels=False):
    Y,eps,parts=spectrum(l,h,theta,b,pairs,half_single,tempered,exact_labels)
    a0,d0,c0,b0=map(I,(a,d,c,b))
    mass,J,df=src.rank.coefficients(theta)
    theta0,level=I(theta),I(sigma)
    v=lambda s:1/(s.exp()-1)
    high=B('1.78108')*a0/level*((c0*(level-d0)/(d0*(level-c0))).log()+
        (b0*(b0/c0).log()+(b0-level)*((level-c0)/(level-b0)).log())/(b0-c0))
    abel=B('1.78108')*a0*((B('.000222')+src.rho(d0*l)+v(a0*l))/(theta0-d0)
            +(2*src.rho(d0*l)+v(d0*l))/(level-b0))
    fee=(-a0*l).exp()*9*B('1.52')/(64*B('.70'))
    fee+=a0*l/B('.70')*(12*I(-3*Q(l,10)).exp()+B('.22')*I(-Q(l,5)).exp())
    fee+=50*l*l*(-c0*l).exp()
    tau=B(33)/40*(B(5)/16)*a0/Y
    prim=lambda x:(x/(theta0-x)).log()/(theta0*theta0)+1/(theta0*(theta0-x))
    J+=B('3.56214')*a0*a0*(prim(d0)-prim(theta0-3*a0))-B('3.56216')*a0*a0*(
        B('.000222')+eps+v(a0*l)/a0)/((theta0-d0)*(theta0-d0))
    gain=3/(8*tau)*(df+J/2)/h-B('.000035')*tau*tau*h*h*(1+((d0/a0).log()+B('.000222')+eps+v(a0*l))/2)
    return mass-high-abel-fee+src.mx(B(0),gain)-sum(parts,B(0)),mass-high-abel-fee,gain,parts


if __name__=='__main__':
    upper=import_module('unify-high-20261129-logconcave')
    cuts=(59,179,383,941,2213,5500)
    for l,h,level,margin in ((104,108,'.4855','.00187964928'),(102,108,'.48535','.00020145461'),
                               (98,102,'.48548','.0004552949'),(96,98,'.48569','.00024053')):
        ordinary,bare,head,terms=bridge(l,h,sigma=Q(level),pairs=cuts if l<102 else ())
        cost=upper.switch(l,'90-pure')
        assert (ordinary-cost).lo>B(margin).hi
        print(l,h,'physical lower, upper, difference',ordinary.lo,cost.hi,(ordinary-cost).lo)
        print('bare,finitehead,six',float(bare.lo),float(head.lo),*[round(float(k.hi),11) for k in terms])
