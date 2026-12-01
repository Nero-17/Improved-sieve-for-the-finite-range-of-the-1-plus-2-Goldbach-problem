"""A swapped middle-Mellin charge for a symmetric lowest Selberg cutoff."""
from fractions import Fraction as Q
from importlib import import_module
from math import isqrt,prod

mi=import_module('r007-head-switch-middle')
s=mi.s
q,eu,rt,rl,ln,down=mi.q,mi.eu,mi.rt,mi.rl,mi.ln,mi.down


def wedge(left,right,rho,shift=0):
    L,H,rho,shift=map(Q,(left,right,rho,shift))
    a,b,eta=Q(3,32),Q(65,192),Q('.0125')
    c,mid=(1-a)/4,Q('.28')
    F=q('.8')*down(s.old.exp(c*L));R=down(s.old.exp(rho*L+shift))
    Y=q('.741')*(1-2*eu(-a*L/2)/(a*L))
    Z=q('.23614')*(rho*L+shift+q('2.4543'))-q('5.128')/R
    norm=6*a*L**2/Y*q('2.5')/Z**2*q('.8')*eu((c+rho/2-Q(1,2))*L+shift/2)
    z=down(s.old.exp(a*L-eta));norm/= (1-1/(z-2))**2
    pset=[p for p in range(11,254) if all(p%d for d in range(2,isqrt(p)+1))]
    def coeff(R):
        n,ans=1,Q(1)
        for p in pset:
            if n*p>R:break
            n*=p;ans*=Q(p-1,p-2)
        return ans
    K=coeff(eu(rho*H+shift)); nfac=coeff(eu(H))*eu(1/(a*(down(s.old.exp(a*L))-2)))
    rsum=prod(1+Q(1,p-2)/rl(p) for p in pset)*eu(Q(253,251)/rl(251))
    rone=prod(1+Q(1,p*(p-2)) for p in pset)*eu(Q(1,502))
    harmonic=Q(8,35)*(rho*H+shift+q('2.547'))+Q(106,35)/R
    width=q('.8')*rt(105)/q('.72')**2*eu(max((c+3*rho/2-2*mid)*t+3*shift/2 for t in (L,H)))
    # Even without this second middle cutoff, the same two-column large
    # sieve is legitimate all the way to the radial limit; the ell used
    # below comes directly from the original smallness inequality.
    sizes={}
    for d in (1,3,5,7,15,21,35,105):
        ell=(c+rho/2)*L+(ln(d)+max(0,shift))/2
        density=q('.474')*rsum+100*rone*rt(d*eu(rho*L+shift))/F
        sizes[d]=mi.pricing(L,ell)*density/rl(d)
    head=max(sum(w*sizes[d] for d,w in s.cube.head_mix(mask)) for mask in range(8))
    return norm*2*K*nfac*harmonic*head,width


if __name__=='__main__':
    for t in ('.19','.1925','.195','.20','.205'):
        print(t,*map(float,wedge(90,100,t)),flush=True)
