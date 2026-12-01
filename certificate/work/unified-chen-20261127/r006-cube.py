"""Finite terminal-prime ranges for the cubic cut. No physical quadrature."""
from fractions import Fraction as Q
from functools import lru_cache
from importlib import import_module
from math import isqrt,prod

util=import_module("r006-small-count")
source,I,up,ln,exp,rr,rl,rho=util.source,util.I,util.up,util.ln,util.exp,util.rr if hasattr(util,"rr") else util.root_up,util.root_lo,util.rho
down=util.down
def power(x,s):
    return up(exp(s*(ln(x) if s>=0 else down(util.log(x)))))
def eu(x):return up(exp(x))
def el(x):return down(exp(x))
def rdown(x):return max(Q(0),rl(x))
def su(x):return rr(x)
def tent_density(whole,eps,y,wheel,error,even,r,ylog):
    if y<=1:return Q(1)
    base=wheel+error/y
    if whole:return base
    base=min(base,(base+Q(".00136")+14*(1+ln(y)/2)/rdown(y))/2)
    if even and r>=43:
        if y<=r*r:return min(base,1/y)
        lr=down(util.log(r))
        sx=max(Q(0),ln(min(ylog,ln(y/r))/lr)+2*rho(lr))
        base=min(base,1/y+Q(8,77)*sx+4*Q("1.256")/(r*lr))
    return base
def head_mix(mask):
    mix=[(1,Q(1))]
    for j,q in enumerate((3,5,7)):
        if mask>>j&1:mix=[(d,w/2) for d,w in mix];continue
        v=Q(q-1,2*(q-2))
        mix=[pair for d,w in mix for pair in ((d,w*(1-v)),(q*d,w*v)) if pair[1]]
    return mix
@lru_cache(None)
def check(L,theta):
    L,theta=Q(L),Q(theta)
    eta=Q(".0125"); a,b=Q(".0925"),Q(".305")
    hi=Q(".72")*eu(Q(".3475")*L)
    low=Q(".8")*eu(Q(".226875")*L)
    lowlo=Q(".8")*el(Q(".226875")*L)
    qlog=Q(".158")*L;E=Q("1.78108")*qlog*(1+rho(qlog))
    N=eu(L);B=eu(Q(".695")*L+eta)
    Htop,Hbottom=eu(theta*L/Q(".996")),el(theta*L)
    p=[v for v in range(2,252) if all(v%i for i in range(2,isqrt(v)+1))]
    small=[11,13,17,19,31,43,71,107,149,251]
    k0,n0=7,4
    ranges=[]
    for v in small:
        primes=[s for s in p if k0<s<=v]
        if primes:ranges.append((primes[0],primes[-1],len(primes)))
        k0=v
    large=[(251,54),(300,62),(400,78),(500,95),(700,125),(1000,168),(1500,239),(2500,367),(5000,669)]
    for (l,n),(h,m) in zip(large,large[1:]):
        ranges.append((l,h,m-n))
    ranges0=ranges.copy()
    rows={}
    cols=source.calculate(L)[1]
    def prime_harm(l,h):
        lo=l*L-eta;hi=h*L+eta
        return ln(hi/lo)+rho(lo)+rho(hi)
    nj=su(prime_harm(a,b)*prime_harm(b,(1-a)/2))
    nu=prime_harm(b,(1-b)/2)
    norms=[nj/4,nj/2,nu/6,nu/2]
    maxlog=Q(".3475")*L+ln(105*5000)
    prices=[Q(".255")*(c+d*maxlog)+Q(".511")*d for c,d in cols[1:]]
    for h in (1,3,5,7,15,21,35,105):
        joint=[Q(0),Q(0)]
        for j,(r,s,n) in enumerate(ranges+[(5000,5000,1)]):
            whole=j==len(ranges)
            if whole:v,u=Htop/5000,Hbottom/5000
            elif j<len(small):
                vp=prod(Q(z-2,z-1) for z in p if 2<z<r)
                vs=prod(Q(z-2,z-1) for z in p if 2<z<s)
                v=Htop*eu(-3*Q(".737")/(Q(".996")*vp))
                u=Hbottom*el(-3*Q(".740")/(vs*(1-Q(1,r-1))))
            else:v,u=Htop/(r**3),Hbottom/(s**3)
            if whole:
                wheel=Q(48,210);wheel_err=8;lo=7
            else:
                wheel=prod(Q(z-1,z) for z in p if z<=min(r,19))
                wheel_err=64 if r>=19 else 32 if r>=17 else 16 if r>=13 else 8
                lo=r
            vr=(prod(Q(z-1,z) for z in p if z<=lo) if lo<=251 else
                Q(".56147")*(1+rho(down(util.log(lo))))/down(util.log(lo)))
            ind=E*vr-1
            t1=Q(1,2*4998);t2=Q("1.001")/rl(4998)
            for v0,v1,nr in ranges0:
                if v1<=lo:continue
                if v1<=251:
                    pp=[z for z in p if max(lo,v0-1)<z<=v1]
                    t1+=sum(Q(1,z*(z-1)) for z in pp)
                    t2+=sum(Q(1,z-1)/rl(z) for z in pp)
                else:
                    t1+=Q(nr,v0*(v0-1));t2+=Q(nr,v0-1)/rl(v0)
            e1,e2=eu(t1)-1,eu(t2)-1
            if whole:
                units=[(1,1,1)]
            else:
                units=[(r,s,n)]+[(r*a0,s*a1,n*np) for a0,a1,np in ranges[:j]]
                if n>1:units.append((r*r,s*s,n*(n-1)//2))
            for gl,gh,number in units:
                m=h*gl
                F=low/rl(m);fmin=lowlo/rr(h*gh)
                fh=hi/rl(m)
                uc=power(N/(Q("3.9")*m*m),Q(1,3))
                ud=2*B/m/(u+rdown(u*u+4*B/m))
                fu=min(fh,max(F,uc,ud))
                rest=min(fh*ind,v*e1,su(fh*v)*e2)
                d0=tent_density(whole,0,fmin,wheel,wheel_err,False,lo,qlog)
                for box,(ex,elong) in enumerate(((b,Q(".45375")),(Q(".3475"),Q(".3475")))):
                    S=eu(ex*L+eta);G=S/(2*m)
                    U=min(v,fu if box==0 else min(fh,max(fu,G)))
                    if U<=fmin:pure=Q(0)
                    else:
                        dh=tent_density(whole,0,U,wheel,wheel_err,not whole,lo,qlog)
                        B1=eu(elong*L+eta)
                        diag=su(dh*U*(2*U+max(Q(0),(B1/(lowlo**2)-1)*F)))
                        gamma=min(G,U)
                        off=(min(2*gamma,su(8*d0*G*gamma)) if
                             S/(2*rl(m)*lowlo)>1 and gamma>fmin else Q(0))
                        pure=min(2*U,diag+off)
                    x=(su(8*d0)*min(G*ind,su(G*v)*e2)
                       if S/(2*rl(m)*lowlo)>1 else Q(0))
                    add=min(2*rest,su(3*d0)*rest+x)
                    joint[box]+=up(number*(pure+add))
        rows[h]=joint
    norm=6*a*Q("2.5")*L**2/(Q(".74")*(1-rho(a*L)))
    result=[]
    for i in range(4):
        j=0 if i<2 else 1
        weight=norm*norms[i]*prices[i]*max(sum(w*rows[h][j] for h,w in head_mix(mask)) for mask in range(8))
        result.append(up(util.old.exp_times(weight,-L/2)))
    return result,sum(result)
if __name__=="__main__":
    import sys
    for l,theta in [(int(sys.argv[1]),sys.argv[2])] if len(sys.argv)>2 else [(120,".45"),(140,".45"),(150,".45")]:
        vals,total=check(l,theta)
        print(l,theta,*[util.old.as_text(I(v),True,10) for v in vals+[total]],flush=True)
