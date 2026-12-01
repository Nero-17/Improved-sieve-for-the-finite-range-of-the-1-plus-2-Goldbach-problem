"""Complete lower three branches compatible with the existing fixed outer physical branch."""
from fractions import Fraction as Q
from functools import lru_cache
from importlib import import_module
from math import isqrt,prod

util=import_module("r006-small-count")
length=import_module("r006-length")
cube=import_module("r006-cube")
I,up,ln,exp,rr,rl,rho=util.I,util.up,util.ln,util.exp,util.root_up,util.root_lo,util.rho

@lru_cache(None)
def mass(L,theta,alpha,by_conductor=False,upper_uses_head=True):
    """Weighted sum of min(T,F), including every e, before 2 and the head 2.5."""
    qlog=Q(".158")*L
    D=Q("1.78108")*qlog*(1+rho(qlog))
    H=up(exp(theta*L/Q(".996")))
    F0=Q(".72")*up(exp(alpha*L))
    ps=[n for n in range(2,252) if all(n%i for i in range(2,isqrt(n)+1))]
    knots=[(251,54),(300,62),(400,78),(500,95),(700,125),(1000,168),
           (1500,239),(2500,367),(5000,669)]
    blocks=[]
    W=Q(1);V=Q(5,16);S=Q(0);cap_prev=Q(0)
    for r in ps:
        W*=Q(r-1,r)
        if r<11:continue
        a=1/rl(r)+(Q(1,r-1) if by_conductor else 0)
        full=Q(r,r-1) if by_conductor else Q(1)
        mass=a*(1+S)
        M=H*up(exp(-3*Q(".737")/(Q(".996")*V)))*full*(1+cap_prev)
        e1=Q(1,2*4998);e2=Q("1.001")/rl(4998)
        for p in ps:
            if p<=r:continue
            e1+=Q(1,p*(p-1));e2+=Q(1,p-1)/rl(p)
        for (l,n),(h,n1) in zip(knots,knots[1:]):
            e1+=Q(n1-n,l*(l-1));e2+=Q(n1-n,l-1)/rl(l)
        blocks.append((mass,M,D*W-1,up(exp(e1)-1),up(exp(e2)-1)))
        S+=a;cap_prev+=full;V*=Q(r-2,r-1)
    for j,((l,n),(h,nh)) in enumerate(zip(knots,knots[1:])):
        total=nh-n
        a=1/rl(l)+(Q(1,l-1) if by_conductor else 0)
        full=Q(l,l-1) if by_conductor else Q(1)
        m=total*a*(1+S)+total*(total-1)*a*a/2
        cap=H/Q(l**3)*(total*full*(1+cap_prev)+Q(total*(total-1),2)*full**2)
        e1=Q(1,2*4998);e2=Q("1.001")/rl(4998)
        for (y,ny),(z,nz) in zip(knots[j:],knots[j+1:]):
            e1+=Q(nz-ny,y*(y-1));e2+=Q(nz-ny,y-1)/rl(y)
        v=Q(".56147")*(1+rho(util.down(util.log(l))))/util.down(util.log(l))
        blocks.append((m,cap,D*v-1,up(exp(e1)-1),up(exp(e2)-1)))
        S+=total*a;cap_prev+=total*full
    blocks.append((Q(1),H/5000,Q(".065")*L-1,up(exp(Q(1,18))-1),Q(".4")))
    r={}
    for d in (1,3,5,7,15,21,35,105):
        f=F0/rl(d) if upper_uses_head else F0
        val=Q(0)
        for m,t,e0,e1,e2 in blocks:
            val+=min(f*m,t)+min(f*m*e0,t*e1,rr(f*m*t)*e2)
        r[d]=val
    return max(sum(w*r[d] for d,w in cube.head_mix(mask)) for mask in range(8))

def check(L,theta,u,original_k=False,parity=False):
    L,theta,u=map(Q,(L,theta,u))
    ps=util.source.calculate(L)[0][1:]
    eta=Q(".0125");a=Q(".0925");b=Q(".305")
    def hr(lo,hi):
        x,y=lo*L-eta,hi*L+eta
        return ln(y/x)+rho(x)+rho(y)
    n1=rr(hr(a,b)*hr(b,Q(".45375")))
    n2=hr(b,Q(".3475"))
    prices=[ps[0]*n1/4,ps[1]*n1/2,ps[2]*n2/6,ps[3]*n2/2]
    factor=6*a*Q("2.5")*L**2/(Q(".74")*(1-rho(a*L)))
    mid=up(util.old.exp_times(2*factor*mass(L,theta,u,original_k)*sum(prices),-L/2))
    norms=length.geom(L)[1]
    gap=up(util.old.exp_times(2*factor*mass(L,theta,Q(".3475"),original_k,not original_k)*sum(norms),-L/2))
    correction=sum(length.check(L,u,theta,original_k)[0])
    if parity:
        correction/=rl(2)
    return [mid,gap,correction,mid+gap+correction]

def single_length(L,theta,u,original_k=True):
    """Dense bounds for both physical columns; only the first length moment remains."""
    mid,gap,*_=check(L,theta,u,original_k)
    first=length.check(L,u,theta,original_k)[0][0]*rr(Q(2)/Q(".23"))
    return [mid,gap,first,mid+gap+first]

if __name__=="__main__":
    for l in (120,140,150):
        for t in (".44",".45",".46"):
            values=check(l,t,".31")
            print(l,t,*[util.old.as_text(I(v),True,9) for v in values],flush=True)
