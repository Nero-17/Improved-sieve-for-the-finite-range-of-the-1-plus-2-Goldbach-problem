"""Directed evaluation of the mixed family and its true finite center."""
from pathlib import Path
import runpy
from decimal import ROUND_FLOOR,localcontext

library=runpy.run_path(str(Path(__file__).with_name('r005-center-ramp-check.py')))
Bound=library['Bound']
rho=library['rho']
smaller,larger=library['smaller'],library['larger']

# Upper coefficients in the first column of Broadbent et al., Table 16.
harmonic_table = [Bound(v) for v in (
    '.0149 .0109 .00626 .00314 .00218 .00125 .000876 .000447 .000297 '
    '.000166 .000124 .0000646 .0000366 .0000250 .0000158 .00000797 '
    '.00000512 .00000331 .00000213 .00000115 .000000734').split()]

def endpoint_upper(v):
    last=Bound('29.8')
    if v.lo>=last.hi:
        return rho(v)
    result=larger(rho(v),rho(last))
    if v.lo>=9:
        result=larger(harmonic_table[int(v.lo)-9]/v,rho(last))
    rs_limit=8*Bound(10).log()
    if v.hi<=rs_limit.lo:
        result=smaller(result,larger(2*(-v/2).exp()/v,Bound('.000166')/18))
    return larger(result,rho(last))

def table_harmonic(v):
    last=Bound('29.8')
    if v.lo>=last.hi:
        return 2*rho(v)
    return smaller(2*rho(v),larger(endpoint_upper(v),2*rho(last)))

def label_bound(Z):
    upper=endpoint_upper(Bound(Z))
    return 1-upper-Bound('.000221635'),Bound('.741')*(1-upper)

def buthe_positive(v):
    return Bound('3.9')*(1+1/v)*(-v/2).exp()/v+Bound('1.8e-9')

def buthe_negative(v):
    return Bound('1.95')*(-v/2).exp()/v+Bound('1.8e-9')

def published_bounds(v):
    cutoff=8*Bound(10).log()
    lower_abs=smaller(rho(v),buthe_negative(larger(v,cutoff)))
    if v.lo>=cutoff.hi:
        return smaller(rho(v),buthe_positive(v)),lower_abs
    return smaller(rho(v),larger(2*(-v/2).exp()/v,buthe_positive(cutoff))),lower_abs

def elementary_level_gain():
    a,t,b=map(Bound,['.0925','.483','.305'])
    c=t-3*a
    def moment0(x):
        return (x/(t-x)).log()/(t*t)+1/(t*(t-x))
    def moment1(x):
        return 1/(t-x)
    def moment2(x):
        return t/(t-x)+(t-x).log()
    mass=moment0(c)-moment0(a)
    first=(moment1(c)-moment1(a))/mass
    second=(moment2(c)-moment2(a))/mass
    mean=(t-first)/a-3
    variance=(second-first*first)/(a*a)
    v=mean/(2+mean)
    lower=1+v*v-(3+mean)*(1+mean).log()/(2+mean)
    return Bound('.002')*Bound('1.78107')*a*(moment0(b)-moment0(c)+mass*(lower+Bound('.175')*variance))

def numerical_level_gain(n):
    a,b=map(Bound,['.0925','.305'])
    coeff=[2*sum((Bound(1)/j for j in range(1,k,2)),Bound(0))/k for k in range(2,21)]
    def integral_I(point):
        v=point/(2+point)
        poly=Bound(0)
        for k in reversed(coeff):
            poly=k+v*poly
        power=v
        for _ in range(20):
            power=power*v
        return v*v*poly+Bound(0,(power/(1-v)).hi)
    def ordinary(theta):
        s,c=theta/a,b/a
        H=s-4
        width=H/n
        total=Bound(0)
        for i in range(n):
            u=width*(2*i+1)/2
            total+=integral_I(u)*(1/(s-3-u)-1/(3+u))
        error=2*H*H*H/(24*n*n)
        integral=width*total+Bound(-error.hi,error.hi)
        return (((s-1)*(s-c)/c).log()-integral)/(2*s)
    return 2*Bound('1.78107','1.78108')*(ordinary(Bound('.483'))-ordinary(Bound('.481')))

def positive_correction(L, medium, large, right=None, table=False, published=False, components=False):
    L=Bound(L)
    right=L if right is None else Bound(right)
    a,b,o,cs=map(Bound,['.0925','.305','.481','.158'])
    t,s=Bound(medium),Bound(large)
    T=8*Bound(10).log()
    def negative(v):
        if published:
            return published_bounds(v)[1]
        return rho(larger(v,Bound('29.8') if table else T))
    def harmonic(v):
        if published:
            return sum(published_bounds(v),Bound(0))
        if table:
            return table_harmonic(v)
        if v.lo>T.hi:
            return 2*rho(v)
        assert v.hi<T.lo
        return smaller(2*rho(v),larger(2*(-v/2).exp()/v,2*rho(T)))
    def family(x,c):
        hx,hb=harmonic(x*L),harmonic(b*L)
        first=(c/x).log()+hx
        return (hx*((1-x-b)/b).log()/(1-x)+hb*first/b+
                Bound('1.555')*2*L*L*b*(-b*L/2).exp()/25
                *first*(((1-x)/(2*b)).log()+hb))
    common=2*Bound('1.78108')*a/t
    diff=Bound(0) if medium==large else 2*Bound('1.78108')*a*(1/s-1/t)
    all_large=family(b,Bound(1)/3)
    discrete=common*(family(a,b)/2+all_large)+diff*all_large
    z=(a*L).exp()
    fy=2*Bound('1.78108')*a/(o-b)
    local_count=1 if table or published else 13
    euler=fy/2*(rho(b*L)+negative(a*L)+1/(z-1))+Bound('.4')*(negative(cs*L)+local_count/(z-2))
    square=(Bound('1.5')/(Bound('.70')*(z-1))
            +Bound('2.25')*L*a/(Bound('.70')*Bound('.20'))*(-L/5).exp()
            +6*a*L*(L+1)/Bound('.70')*(-3*L/10).exp()+Bound('1e-8'))
    saving=(2*Bound('1.78107')*a/t/right*
            (Bound(79)/105*Bound('.38935166')+(1-79/(105*L))*
            (Bound('.96139')+Bound('.26106'))*(Bound(5)/6-Bound('1.5')*(-L/25).exp())))
    bare=Bound({'.440':'-.00429968','.445':'-.00102360','.450':'.00217967',
                '.455':'.00531252','.460':'.00837728'}[medium])
    boundary_surcharge=diff*Bound('.01634307')
    if components:
        return bare-boundary_surcharge,saving*right,discrete+euler+square
    return bare+ saving-boundary_surcharge-discrete-euler-square

def symmetric_box(left,right,first,last,b,j,weight):
    L,Q=map(Bound,[left,right])
    alpha=Bound('.0925')
    x,c,b,j,weight=map(Bound,[first,last,b,j,weight])
    T=8*Bound(10).log()
    def harmonic(v):
        if v.lo>T.hi:
            return 2*rho(v)
        assert v.hi<T.lo
        return smaller(2*rho(v),larger(2*(-v/2).exp()/v,2*rho(T)))
    peak=b+j
    def kernel(w):
        if w.hi<=2*b.lo or w.lo>=2*j.hi:
            return Bound(0)
        up=2/w*((w-b)/b).log()
        down=2/w*(j/(w-j)).log() if w.lo>j.hi else up
        return larger(Bound(0),smaller(up,down))
    def mass(y):
        return 3*(-2*y).exp()-2*(-3*y).exp()
    edges=list(map(Bound,['0','.25','.5','.75','1','1.5','2','3','4','6']))
    peak_value=kernel(peak)
    area=mass(edges[-1])*peak_value*(c/x).log()
    for l,h in zip(edges,edges[1:]):
        total=Bound(0)
        for i in range(64):
            x0=x+(c-x)*i/64
            x1=x+(c-x)*(i+1)/64
            lo=1-h/L-x1
            hi=1-l/Q-x0
            w=larger(lo,smaller(peak,hi))
            total+=(x1/x0).log()*kernel(w)
        area+=total*(mass(l)-mass(h))
    hx,hb=harmonic(x*L),harmonic(b*L)
    first_mass=(c/x).log()+hx
    err=(hx*peak_value+hb*first_mass/b+2*Bound('1.555')*2*L*L*b*(-b*L/2).exp()/25
        *first_mass*((j/b).log()+hb))
    endpoint=rho(alpha*L)
    if (alpha*L).hi<T.lo:
        endpoint=smaller(endpoint,2*(-alpha*L/2).exp()/(alpha*L))
    # On a block crossing the Rosser endpoint, rho(T) can be the larger upper bound.
    if (alpha*L).lo<T.hi and (alpha*Q).hi>T.lo:
        endpoint=larger(endpoint,rho(T))
    z=(alpha*L).exp()
    euler=(endpoint+rho(Bound('.158')*L)+12/(z-2)).exp()*(1+1/(z-2))
    return weight*euler*(area+err)

def narrow_ramps(left,right,eta=Bound('.0125'),table=False,published_scaled=False,medium='.460',large='.460'):
    a,b,t=map(Bound,['.0925','.305','.460'])
    L,Q=Bound(left),Bound(right)
    eps=eta/L
    cutoff=8*Bound(10).log()
    def harmonic(v):
        if published_scaled:
            return sum(published_bounds(v),Bound(0))
        if table:
            return table_harmonic(v)
        if v.lo>cutoff.hi:
            return 2*rho(v)
        assert v.hi<cutoff.lo
        return smaller(2*rho(v),larger(2*(-v/2).exp()/v,2*rho(cutoff)))
    m=(a,b)
    j=(b,(1-a)/2)
    k=(j[1],1-a-b)
    u=(b,(1-b)/2)
    v=(u[1],1-2*b)
    boxes=[(Bound(1)/4,[m,j,j]),(Bound(1)/2,[m,j,k]),
           (Bound(1)/6,[u,u,u]),(Bound(1)/2,[u,u,v])]
    total=Bound(0)
    for index,(weight,box) in enumerate(boxes):
        weight=weight*t/Bound(medium if index<2 else large)
        for idx,(lo,hi) in enumerate(box):
            pair=box[:idx]+box[idx+1:]
            for il,ih in [(lo-eps,lo),(hi,hi+eps)]:
                hedge=harmonic(il*L)
                if (ih*Q).hi < cutoff.lo:
                    hedge=smaller(hedge,2*(-il*L/2).exp()/(il*L))
                costs=[]
                for (d,e),(k,hk) in (pair,pair[::-1]):
                    if k.hi < b.lo:
                        continue
                    whole=((e+eps)/(d-eps)).log()+harmonic((d-eps)*L)
                    dl=larger(d-eps,1-4/L-ih-hk-eps)
                    dr=smaller(e+eps,1-il-k+eps)
                    core=Bound(0)
                    if dl.lo<=dr.hi:
                        core=(dr/dl).log()+harmonic(dl*L)
                    radius=k-eps
                    err=4*Bound('1.555')*2*L*L*radius*(-radius*L/2).exp()/25
                    costs.append(core/radius+whole*(3*Bound(-8).exp()/radius+err))
                best=costs[0]
                for cost in costs[1:]:
                    best=smaller(best,cost)
                if published_scaled:
                    v=il*L
                    if v.lo>=cutoff.hi:
                        # Only the short left ramp can start below log(10^8).
                        scaled_hedge=2*L*rho(v)
                    else:
                        rs=2*L*(-v/2).exp()/v
                        scaled_hedge=smaller(2*L*rho(v),larger(rs,Q*buthe_positive(cutoff))
                                               +Q*buthe_negative(cutoff))
                        if (ih*Q).hi<cutoff.lo:
                            scaled_hedge=smaller(scaled_hedge,rs)
                    volume=eta/(2*il)+scaled_hedge
                else:
                    volume=eps/(2*il)+hedge
                total+=weight*volume*best
    z=(a*L).exp()
    low_error=endpoint_upper(a*L) if table else rho(a*L)
    s_error=rho(larger(Bound('.158')*L,Bound('29.8'))) if table else rho(Bound('.158')*L)
    if published_scaled:
        low_error=published_bounds(a*L)[0]
        s_error=published_bounds(Bound('.158')*L)[1]
    return (total*2*Bound('1.78108')*a/t
            *(low_error+s_error+12/(z-2)).exp()
            *(1+1/((a*L-eta).exp()-2)))

if __name__=='__main__':
    print('independent true ordinary main gain',elementary_level_gain().lo)
    for n in (32,128,192,256,512):
        gain=numerical_level_gain(n)
        print('ordinary continuous gain midpoint comparison',n,gain.lo,gain.hi)
    for L in (75,80,100,120,140,170,175,190,200):
        values=[positive_correction(L,t,s) for t,s in
                [('.440','.400'),('.445','.400'),('.450','.400'),
                 ('.455','.400'),('.460','.400'),('.460','.460')]]
        with localcontext() as ctx:
            ctx.prec=9
            ctx.rounding=ROUND_FLOOR
            print(L,*[+x.lo for x in values])
    for l,h in [(175,190),(190,200)]:
        print('mixed block',l,h,positive_correction(l,'.460','.460',h).lo,
              positive_correction(l,'.455','.440',h).lo)
    for l,h in [(175,190),(190,200)]:
        print('MJJ upper',l,h,symmetric_box(l,h,'.0925','.305','.305','.45375','.25').hi)
        print('UUU upper',l,h,symmetric_box(l,h,'.305','.3475','.305','.3475',Bound(1)/6).hi)
    for l,h in [(175,190),(180,190),(182,190),(185,190),(190,200)]:
        print('original center lower / ramp upper',l,h,positive_correction(l,'.460','.460',h).lo,
              narrow_ramps(l,h).hi)
        print('extended table center lower / ramp upper',l,h,
              positive_correction(l,'.460','.460',h,table=True).lo,narrow_ramps(l,h,table=True).hi)
    for l in [100,120,140,150,160,170,175,180,190,200]:
        k,y=label_bound(Bound('.0925')*l)
        print('ordinary label',l,k.lo,y.lo)
    for l,h in [(150,200),(150,175),(175,200)]:
        for m,s in [('.460','.460'),('.455','.455'),('.460','.450')]:
            bare,saving,finite=positive_correction(l,m,s,h,published=True,components=True)
            slope=narrow_ramps(l,h,published_scaled=True,medium=m,large=s)
            print('published unified',l,h,m,s,bare.lo,(saving-h*finite-slope).lo)
