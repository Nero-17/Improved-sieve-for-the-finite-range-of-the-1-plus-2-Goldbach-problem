"""Wide-band ordinary budgets for the original high Rosser/Selberg family."""
from fractions import Fraction as F
from importlib import import_module

ep=import_module('r015-one-square-endpoints'); sq=ep.sq
band=import_module('r015-one-square-spectral-bands')
B,Q,ln,ar=ep.B,ep.Q,ep.ln,ep.ar
a,d,c,b,theta=ep.a,ep.d,ep.c,ep.b,ep.theta


def square(l,h,beta):
    lq,hq=Q(l),Q(h); fac=Q(beta)
    def rad(x,t):return fac*((B(1)/4-x/2)*t-t.log()/2).exp()
    zl,ps,_,_,vl=sq.data(l); zh,_,_,_,vh=sq.data(h)
    y=a*lq*vl;v=vl
    for p in ps:
        if zl<p<=zh:
            v*=B(p-2)/(p-1);y=ar.smaller(y,v*ln(p))
    rmin=rad(b,lq);rmax=rad(d,hq);cap=ar.integer(rmax)
    _,wt,gt=ar.factor_table(cap)
    supp=[n for n in range(1,cap+1) if wt[n]]
    K=B('3.562144835')*y/(B(3)/8)
    w=ar.larger(B(0),hq/40+fac.log()-hq.log()/2)
    assert w.hi<ln(7).lo
    loss=B(0) if w.hi==0 else ((w-1+(-w).exp())/(a*lq)+2*(-a*lq/2).exp()/(a*lq)*(1-(-w).exp())+1/((a*lq).exp()-2))
    alpha=B(50)/193
    second=(3*lq*lq+30*lq+50+lq*(rmax+2)/4)*(-lq/2).exp()
    constant=alpha*(2*fac.log()+ln(15)/2-lq.log())-B(1)/16+second+B('.6')/((d*lq).exp()-1)
    assert constant.hi<0
    assert (15*fac*fac/lq).log().hi<(lq/10).lo
    cand=B(99); worst=B(0);n=U=0; S=A=C=B(0)
    for j,k in enumerate(supp):
        n+=1;U+=wt[k];S+=1/B(wt[k]);A+=ln(k);C+=wt[k]*ln(k)
        left=ar.larger(rmin,B(k));right=B(supp[j+1]) if j+1<len(supp) else rmax
        if right.hi<left.lo:continue
        mmax=sq.max_quadratic(B(n),B(U),left,right)
        mmin=ar.smaller((n-U/left)/left,(n-U/right)/right)
        logmax=sq.max_quadratic(A,C,left,right)
        assert mmin.lo>0
        neg=ar.smaller(B(0),logmax-mmin*left.log())
        absorb=24*fac*fac*((alpha/2+constant/hq)*mmax+2*alpha*neg/hq)
        worst=ar.larger(worst,absorb)
        penalty=ar.larger(B(0),absorb-1)*mmax/(1-1/left)
        for R in (left,right):
            cand=ar.smaller(cand,K*(S-n/R-loss)/(1+penalty)-2*R.log())
    intercept=2*fac.log()+cand
    def value(x):return B(1)/2+(intercept-x.log())/x
    level=ar.smaller(value(lq),value(hq))
    station=(intercept+1).exp()
    if station.hi>=lq.lo and station.lo<=hq.hi:
        level=ar.smaller(level,B(1)/2-1/station)
    return B(level.lo),worst,rmin,rmax,B(y.lo),vh


def price(l,h,beta,spectral):
    ell,H=Q(l),Q(h)
    sigma,absorp,rl,rh,Y,V=square(l,h,beta)
    base,J,df=sq.rank.coefficients(F('.475'))
    _,twice,Dleft,*_=ep.harmonic(l)
    u=d*ell
    first=ar.larger(2*(-u/2).exp()/u,B('.000222')) if u.lo<8*ln(10).hi else B('.12')*u*(-u/2).exp()
    if (d*H).hi<8*ln(10).lo:first=2*(-u/2).exp()/u
    negative=B(0) if (d*H).hi<8*ln(10).lo else B('.000222')
    if (b*H).hi<8*ln(10).lo:change=2*(-u/2).exp()/u
    elif u.lo<8*ln(10).hi:change=first+B('.000222')
    else:change=2*first
    high=B('1.78108')*a/sigma*((c*(sigma-d)/(d*(sigma-c))).log()+
                 (b*(b/c).log()+(b-sigma)*((sigma-c)/(sigma-b)).log())/(b-c))
    abel=B('1.78108')*a*((negative+first+twice)/(theta-d)+(change+1/((d*ell).exp()-1))/(sigma-b))
    tau=B(33)/40*(B(5)/16)*a/Y
    prim=lambda v:(v/(theta-v)).log()/(theta*theta)+1/(theta*(theta-v))
    J+=B('3.56214')*a*a*(prim(d)-prim(theta-3*a))-B('3.56216')*a*a*(Dleft+negative)/((theta-d)*(theta-d))
    A=3/(8*tau)*(df+J/2)
    assert A.lo>0
    rebate=A/H-B('.000035')*tau*tau*H*H*(1+((d/a).log()+first+twice)/2)
    pre=base-high-abel+ar.larger(rebate,B(0))
    tail=(B(9)/64*twice+12*(-3*ell/10).exp()+B('.22')*(-ell/5).exp())/V
    restores=36*ell/V*((-ell/2).exp()+(-3*ell/4).exp()+(ell+1)*(-ell).exp()+B('1.5')*(-c*ell).exp()/(c*ell))
    restores+=B('1.5')*ell/V*((b-1)*ell).exp()*(rh+2)
    restores*=1+1/(2*a)
    return sigma,absorp,pre,spectral,tail,restores,pre-spectral-tail-restores


if __name__=='__main__':
    import sys
    pairs=zip(sys.argv[1::2],sys.argv[2::2]) if len(sys.argv)>1 else ((50,55),(55,65),(65,75),(75,85),(85,90))
    for l,h in pairs:
        l,h=F(l),F(h)
        sp,n=band.price(l,h)
        for beta in map(F,('1.46','1.6')):
            vals=price(l,h,beta,sp)
            print(l,h,beta,'level,absorption,pre,spectrum,terminal,restore,ordinary',
                  *(round(float(z.lo if j in (0,2,6) else z.hi),10) for j,z in enumerate(vals)),flush=True)
