"""The fixed-u Mellin interval preceding the physical strip."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod, isqrt, gcd

pro=import_module('r007-cut-selberg')
s=pro.old
q,eu,rt,rl,ln,down=s.q,s.eu,s.rt,s.cube.rl,s.cube.ln,s.old.lower
a,b,rho,eta=Q(3,32),Q(65,192),q('.215'),q('.0125')
delta,C=Q(8,35),Q(53,35)
ps=[p for p in range(11,510) if all(p%d for d in range(2,isqrt(p)+1))]


def harmonic(L,x,y):
    low=x*L-eta
    high=y*L+eta
    return ln(high/low)+pro.small.up(pro.small.old.rho(low))+pro.small.up(pro.small.old.rho(high))


def pricing(L,ell):
    sm=pro.small
    j=(1-a)/2
    windows=((a,1-2*b+2*eta/L),(b,j+eta/(2*L)),(j+3*eta/(2*L),1-a-b+2*eta/L))
    hs=rt(harmonic(L,*windows[0])*harmonic(L,*windows[1]))
    def col(i):
        c,d=sm.column(*windows[i],L,eta,7)
        return q('.255')*(c+d*ell)+q('.511')*d
    return hs*(col(1)/4+col(2)/2)


def estimate(left,right,mid=q('.28'),k=8,*,rho='.215',shift='0',prime_spacing=False,cut_factor=Q('.72'),exact_conductor=False):
    L,H=Q(left),Q(right)
    c=(1-a)/4
    rho,shift=Q(rho),Q(shift)
    cut_factor=Q(cut_factor)
    assert 3*rho/2>=mid and 0<cut_factor<=1
    R=down(s.old.exp(rho*L+shift))
    # On the entire interval the 210-wheel discrepancy times sum h_d is
    # at most (106/35) exp(1/9) H_210(R_max), by divisor convolution.
    # This verifies the absolute constant 100 used below at any admitted radius.
    assert Q(106,35)*eu(Q(1,9))*(delta*(rho*H+shift+q('2.547'))+2*C/R)<100
    Y=q('.741')*(1-2*eu(-a*L/2)/(a*L))
    Z=q('.23614')*(rho*L+shift+q('2.4543'))-q('5.128')/R
    F=q('.8')*down(s.old.exp(c*L))
    outer=cut_factor*eu(mid*L)
    den=prod(Q(p-1,p) for p in ps[:k])
    # In the v count use the first k actual prime divisors of N above seven.
    # Bound the de-normalized error separately from the normalized density.
    smallN=prod(Q(p-1,p-2) for p in ps[:k])
    tailN=Q(1)
    pp=prod(ps[:k])
    for p in ps[k:]:
        if pp*p>eu(H):break
        pp*=p;tailN*=Q(p-1,p-2)
    nDensity=tailN*prod(1+Q(1,p*(p-2)) for p in ps[:k])
    nError=tailN*smallN
    cap=1;K=Q(1)
    for p in ps:
        if cap*p>eu(rho*H+shift):break
        cap*=p;K*=Q(p-1,p-2)
    rsum=prod(1+Q(1,p-2)/rl(p) for p in ps if p<=251)*eu(Q(253,251)/rl(251))
    rone=prod(1+Q(1,p*(p-2)) for p in ps if p<=251)*eu(Q(1,502))
    rlist=[(1,Q(1))]
    for p in ps:
        if p>251:break
        rlist+=[(n*p,h/(p-2)) for n,h in rlist if n*p<=251]
    rtail=rsum-sum(h/rt(n) for n,h in rlist)
    hR=delta*(rho*L+shift+q('2.547'))+2*C/R
    collision=1/(1-1/(down(s.old.exp(a*L-eta))-2))**2
    norm=6*a*L**2/Y*q('2.5')/Z**2*cut_factor*eu((mid+rho/2-Q(1,2))*L+shift/2)
    norm*=collision*eu(1/(a*(down(s.old.exp(a*L))-2)))
    dset=(1,3,5,7,15,21,35,105)
    result={}
    for d in dset:
        W=outer/rl(d)
        Wlo=cut_factor*down(s.old.exp(mid*L))/rt(d)
        fmin=F/rt(d*eu(rho*L+shift))
        short=eu((1-2*b)*L+3*eta)/(2*F*rl(d)*rl(R))*eu(max(Q(0),(1-2*b-c-rho/2)*(H-L)))
        if prime_spacing:
            lower_log=a*L-eta
            upper_log=(1-2*b)*L+3*eta
            assert lower_log>5
            short*=min(1,4*(1+Q(3,2)/lower_log)/((1-2/lower_log)*upper_log*harmonic(L,a,1-2*b+2*eta/L)))
        ell=(mid+rho/2)*L+(ln(d)+max(0,shift))/2
        if exact_conductor:ell+=ln(cut_factor)
        one=pricing(L,ell)
        def local(y):
            # Short column by full character orthogonality, long by large sieve.
            # Or use the two large sieves with the arithmetic mean.
            if y==0:return 2*K
            return min(2*K,rt(2*K*(q('.237')+100/fmin)*(1+short/rl(y))))
        def cumulative(y):
            # Normalization W sqrt(R), with the N factors already included.
            jp=rt(y)*eu((3*rho/2-mid)*H+3*shift/2)*rt(d)/cut_factor
            jl=rl(y)*down(s.old.exp((3*rho/2-mid)*L+3*shift/2))*rl(d)/cut_factor
            if jp<1:
                hJ=Q(0)
            elif jp<31:
                hJ=sum(Q(1,n) for n in (1,11,13,17,19,23,29) if n<=jp)
            else:
                hJ=delta*(ln(jp)+q('2.547'))+2*C/jp
            # For j>J both indices are below the radial cap.  For J>=1,
            # J sum_{n>J} n^{-2}<=2 also follows by an integral comparison.
            tail=min(delta+2*C/jl,Q(2),q('1.1')*jp)
            if jl>=1:
                # zeta(2) prod_{p|210}(1-p^-2) is below 1.032.
                tail=min(tail,q('.032')*jp)
            cf=2*hJ+tail
            rpart=rtail+sum((h*min(rt(y),1/rl(n)) for n,h in rlist),Q(0))
            arithmetic=nDensity*q('.237')*rpart*cf
            error=nError*100*2**k*rt(eu(rho*L+shift))/Wlo*hR*rone
            return arithmetic+error
        edges=[0]+[Q(1,4**i) for i in range(7,0,-1)]+[Q(1)]
        rates=[local(t) for t in edges[:-1]]
        assert all(x>=y for x,y in zip(rates,rates[1:]))
        total=sum((r-(rates[i+1] if i+1<len(rates) else 0))*cumulative(edges[i+1]) for i,r in enumerate(rates))
        result[d]=total*one/rl(d)
    comb=max(sum(weight*result[d] for d,weight in s.cube.head_mix(mask)) for mask in range(8))
    print(left,right,float(mid),'K',float(K),'N',float(nDensity),float(nError),'one105',float(pricing(L,(mid+rho/2)*L)),'norm',float(norm),'combined',float(comb),'fee',s.disp(norm*comb))


if __name__=='__main__':
    estimate(105,105)
    estimate(105,120)
    estimate(105,105,prime_spacing=True)
    estimate(105,120,prime_spacing=True)
