"""A single two-column Mellin bound from the lowest cut to the full Selberg radius."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod

mi=import_module('r007-head-switch-middle')
low=import_module('r007-cut-low-side')
st=low.st
q,eu,rt,rl,ln,down=mi.q,mi.eu,mi.rt,mi.rl,mi.ln,mi.down
a,b,eta=Q(3,32),Q(65,192),Q(1,80)


def local_euler(log_limit, skipped, cutoff):
    """Upper bound for the remaining Euler factors after the first skipped primes."""
    from math import floor
    primes=[p for p in mi.ps if p<=cutoff]
    if primes[-1]!=cutoff or len(primes)<skipped:
        raise ValueError("Euler cutoff must include the specified prime prefix")
    bound,modulus=Q(1),1
    limit=eu(log_limit)
    for index,p in enumerate(primes):
        modulus*=p
        if modulus>limit:
            return bound
        if index>=skipped:
            bound*=Q(p-1,p-2)
    # For p>x the log of each factor is at most 1/(p-2).
    # Bound the sum up to T by partial summation and the rest by the log budget.
    x=Q(cutoff)
    T=max(x,Q(floor(log_limit)+1))
    theta=down(mi.s.old.log(prod([2,3,5,7,*primes])))
    log_x=down(mi.s.old.log(x))
    log_T=down(mi.s.old.log(T))
    error=q('1.002')-theta/x
    if error<0: raise ValueError("Endpoint correction requires directed signed division")
    partial=q('1.002')*ln(ln(T)/log_x)+error/log_x
    return bound*eu(x/(x-2)*partial+log_limit/((T-2)*log_T))


def costs(left,right,rho,k=14,simple=True,four=False,shift=0,cutoff=509):
    a0,b0=(q('.0925'),q('.305')) if four else (a,b)
    L,H,rho=map(Q,(left,right,rho)); c=(1-a0)/4
    shift=Q(shift);logR=rho*L+shift
    R=down(mi.s.old.exp(logR)); logRh=rho*H+shift
    Z=q('.23614')*(logR+q('2.4543'))-q('5.128')/R
    Y=q('.741')*(1-2*eu(-a0*L/2)/(a0*L))
    if four:
        ref=import_module('r006-center-check')
        error=ref.published_bounds(ref.Bound('.0925')*left)[0]
        Y=q('.741')*(1-Q(error.hi))
    norm=6*a0*L**2/Y*q('2.5')/Z**2*eu(2*logR-L/2)
    norm*=eu(1/(a0*(down(mi.s.old.exp(a0*L))-2)))/(1-1/(down(mi.s.old.exp(a0*L-eta))-2))**2
    if simple:
        corr=local_euler(H,k,cutoff)
    else:
        corr=Q(st.correction(k,H,3),st.S)
    minwheel=prod(Q(p-1,p) for p in mi.ps[:k]); density=q('.237')
    # Inclusion-exclusion in the extra wheel followed by the elementary divisor expansion of c_v.
    E=Q(106,35)*(1+logRh)*eu(Q(1,7))*2**k/minwheel
    H210=Q(8,35)*(logRh+q('2.547'))+Q(106,35)/R
    # Summing 1/(n(n-2)) over all odd n>=11 telescopes to 1/18.
    r1=eu(Q(1,18)); r0=eu(Q(1,9)); r2=eu(Q(1,198))
    j2=q('1.032')
    K=local_euler(logRh,0,cutoff)
    # sum h_r c_j c_v U, with one power of the extra wheel stripped off and R^2 removed.
    U0=density*r2*j2+E/R*r1*H210
    count=r1*r1*H210/R
    # Normalize the extra wheel in both the u and v counts before taking the square root.
    smallzero=density*U0+E*count/minwheel
    weighted_harm=r0*r1*H210**3/minwheel
    Fmin=q('.8')*down(mi.s.old.exp(c*L-logR/2))/rt(105)
    logUF=max(0,3*logRh/2-c*H+ln(105)/2+ln(Q(5,4)))
    # For every head mixture, (sum w_D) (sum w_D/D) <=17/225.
    def mean(x,y):
        BM=y*L+eta; HM=mi.harmonic(L,x,y)
        spacing=eu(BM)*min(1,4*(1+Q(3,2)/(x*L-eta))/((1-2/(x*L-eta))*BM*HM))/(2*R**2)
        short=smallzero+Q(17,225)*spacing*weighted_harm*(density*logUF+E/Fmin)
        return rt(2*K*U0*short)
    if four:
        j=(1-a0)/2; u=(1-b0)/2
        windows=[(a0,b0),(b0,j),(j,1-a0-b0),(b0,u),(u,1-2*b0)]
        cols=[mi.pro.small.column(x,y,L,eta,m) for (x,y),m in zip(windows,(7,7,7,6,6))]
        hs=[mi.harmonic(L,x,y) for x,y in windows]
        lowp=Q(0);price=Q(0);ell=c*L+(logR+ln(105))/2
        rows=[]
        for weight,(i,jj,j3) in mi.pro.small.boxes:
            c3,d3=cols[j3];nmean=mean(*windows[i]);rate=q('.255')*(c3+d3*(2*logR+ln(105)))+q('.511')*d3
            rows.append(norm*corr*weight*rt(hs[i]*hs[jj])*nmean*rate)
            pol=[1]
            for h in (i,jj,j3):
                x,y=cols[h];pol=[a1*(x+y*ell)+a2*y for a1,a2 in zip(pol+[0],[0]+pol)]
            lowp+=weight*sum(u1*v1 for u1,v1 in zip(pol,map(q,('.255','.511','1.15','5.54'))))
        nfac=local_euler(H,0,cutoff)
        raw=norm*q('.8')*eu(c*L-3*logR/2)*nfac*eu(Q(11,27))
        raw*=(2*Q(8,35)*H210+2*Q(8,35)*q('.55')+q('.55')**2)*(Q(8,35)+Q(53,35)/Fmin)
        head=max(sum(w/rl(d) for d,w in mi.s.cube.head_mix(mask)) for mask in range(8))
        return raw*head*lowp,rows
    price=mi.pricing(L,2*logR+ln(105))*mean(a,1-2*b+2*eta/L)
    lowfee=low.printed(low.lo.lowest,left,right,73,True,part=0 if simple else -2,rho=str(float(rho)),shift=str(float(shift)))
    return lowfee,norm*corr*price


def four_main(left,right,at,rho,shift=0):
    from importlib import import_module
    ref=import_module('r006-center-check');B=ref.Bound
    a,b,L,H,T,rho,shift=map(B,('.0925','.305',left,right,at,rho,shift))
    saving=B(79)/105*B('.38935166')+(1-B(79)/(105*L))*B('1.22245')*(B(5)/6-B('1.5')*(-L/25).exp())
    def family(x,c):
        hx=sum(ref.published_bounds(x*L),B(0));hb=sum(ref.published_bounds(b*L),B(0))
        first=(c/x).log()+hx
        return hx*((1-x-b)/b).log()/(1-x)+hb*first/b+B('1.555')*2*L*L*b*(-b*L/2).exp()/25*first*(((1-x)/(2*b)).log()+hb)
    raw=B('.38935168')-saving/T+family(a,b)/2+family(b,B(1)/3)
    raw+=3*L/(4*((b*L).exp()-1))
    ramp=ref.narrow_ramps(left,right,published_scaled=True)/(2*B('1.78108')*a/B('.460'))
    raw+=ramp/L  # Freeze the numerator and drop its Euler majorant >=1.
    z=(a*L).exp(); y=1-ref.published_bounds(a*L)[0]
    delta=shift+B('.57721')+B(2).log()+B(3).log()/2+B(5).log()/4+B(7).log()/6-B('10.85')*(-(rho*L+shift)/3).exp()
    collide=1/(1-1/(z*(-B('.0125')).exp()-2))
    factor=B('1.78108')*a*T/(rho*T+delta)/y*(1/(a*(z-2))).exp()*collide*collide
    endpoint=36*a*L*L/(B('.741')*y)*(-2*(1-rho)*L+2*shift).exp()
    return raw*factor+endpoint,rho*T+delta,raw


def endpoints(left,right,rho,four=False,simple=True,shift=0,cutoff=509):
    if four:
        assert Q(shift)+down(mi.s.old.log(105))>=0 and Q(shift)<=0
        p0,d0,_=four_main(left,right,left,rho,shift)
        p1,d1,_=four_main(left,right,right,rho,shift)
        raw,uppers=costs(left,right,rho,four=True,simple=simple,shift=shift,cutoff=cutoff);lf,hf=raw,sum(uppers)
    else:
        if Q(shift)>=0:
            p0,d0=low.center.principal(left,left,rho,True,False,shift=shift)
            p1,d1=low.center.principal(left,right,rho,True,False,shift=shift)
        else:
            p0,d0=shifted_two_main(left,left,rho,shift)
            p1,d1=shifted_two_main(left,right,rho,shift)
        lf,hf=costs(left,right,rho,shift=shift,simple=simple)
    # An increasing (A L-B)/(rho L+d) is concave. A decreasing one is convex.
    if p1.lo>=p0.hi:p1=p0+(p1-p0)*d1/d0
    elif p1.hi>p0.lo:raise ValueError('Sign of main-term derivative unresolved')
    L,H,rr=map(Q,(left,right,rho));c=(1-(q('.0925') if four else a))/4
    eL=eu(-(Q(1,2)-c-rr/2-6/L)*(H-L))
    # Z=.23614(rho*L+2.4543)-5.128 exp(-rho*L).  L^2/Z^2 grows
    # even more slowly than (L/(rho*L+2.4543))^2.
    intercept=q('2.4543')+Q(shift)
    beta=2*max(0,intercept)/(L*(rr*L+intercept))
    rate=max(1/L,2*rr/(2*rr*L+2*Q(shift)+down(mi.s.old.log(105))))
    eH=eu(-(Q(1,2)-2*rr-rate-beta)*(H-L))
    return (Q(p0.hi),lf,hf),(Q(p1.hi),lf*eL,hf*eH)


def shifted_two_main(left,at,rho,shift):
    B=low.center.B;cut=low.center.cut
    A=B(3)/32; M,T,rho,shift=map(B,(left,at,rho,shift));ell=rho*M+shift
    eta=B('.0125'); beta=B(65)/192-eta/M
    _,continuous,error,_=cut.main_bound(left,at,'.45','.0125')
    raw=continuous+error+3*M/(8*((beta*M).exp()-1))
    z=(A*M).exp();error_z=cut.published_bounds(A*M)[0];collision=1/(1-1/(z*(-eta).exp()-2))
    denom=rho*T+shift+B('.57721')+B(2).log()+B(3).log()/2+B(5).log()/4+B(7).log()/6-B('10.85')*(-ell/3).exp()
    factor=A*T*B('1.78108')/(1-error_z)/denom*(1/(A*(z-2))).exp()*collision*collision
    endpoint=36*A*M*M/(B('.741')*(1-error_z))*(-2*(1-rho)*M+2*shift).exp()
    return raw*factor+endpoint,denom


def between(start,end,left,right,at):
    x=Q(at-left,right-left)
    return (start[0]+x*(end[0]-start[0]),*[(u*eu(x*ln(v/u)) if x else u) for u,v in zip(start[1:],end[1:])])


if __name__=='__main__':
    import sys
    if '--global-four' in sys.argv:
        for l,h in ((155,200),(200,4600)):
            z=endpoints(l,h,'.2375',four=True,shift='-4',cutoff=509 if l==155 else 107)
            for at,fees in zip((l,h),z):
                print(l,h,at,*[mi.s.disp(v) for v in (*fees,sum(fees))])
            assert max(map(sum,z)) < (Q('.27889630') if l==155 else Q('.27896'))
        raise SystemExit
    if '--shared' in sys.argv:
        for left,right,four,points in ((120,155,False,(120,140,155)),(155,200,True,(155,200))):
            p=endpoints(left,right,'.2375',four=four,shift='-4')
            for T in points:
                terms=between(*p,left,right,T)
                print(left,right,T,*[mi.s.disp(v) for v in (*terms,sum(terms))])
        raise SystemExit
    if '--four' in sys.argv:
        p=endpoints(155,200,'.227',four=True,shift='-2.1')
        floor,rows=costs(155,200,'.227',four=True,shift='-2.1')
        print('low and four high boxes',*[mi.s.disp(v) for v in (floor,*rows)])
        for T in (155,160,165,175,180,190,200):
            terms=between(*p,155,200,T)
            print(T,*[mi.s.disp(v) for v in (*terms,sum(terms))])
        raise SystemExit
    for left,right,rho in ((120,155,'.205'),(155,200,'.215')):
        start,end=endpoints(left,right,rho)
        points=[left,right] if left!=120 else [120,140,155]
        for L in points:
            x=Q(L-left,right-left)
            parts=(start[0]+x*(end[0]-start[0]),*[(u*eu(x*ln(v/u)) if x else u) for u,v in zip(start[1:],end[1:])])
            print(left,right,rho,L,*(float(mi.s.disp(v)) for v in (*parts,sum(parts))),flush=True)
