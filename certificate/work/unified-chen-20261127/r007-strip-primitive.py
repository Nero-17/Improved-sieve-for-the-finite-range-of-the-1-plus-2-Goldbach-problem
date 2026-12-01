"""Upper bounds after analytic integration over v and two fixed cuts in w."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import isqrt,prod

st=import_module('r007-cut-selberg-strip')
S=st.S
rho,gamma=Q('.237'),Q('1.59')
def lower_exp(x):return Q(st.exp_lo(x),S)
def upper_exp(x):return Q(st.exp_up(x),S)
def root_up(q):return Q(st.root(st.up(q)),S)
def root_lo(q):return Q(isqrt(st.down(q)*S),S)
def round_up(q):return Q(st.up(q),S)
def log_up(q):return Q(st.ln_ratio(q.numerator,q.denominator),S)

def groups_with_edges(top,edges):
    # Use the actual support for the two endpoints of each group.
    from bisect import bisect_left
    groups={}; cuts=[n*n for n in edges]
    for r in range(1,top+1):
        if r**3>top*top:break
        h,_=st.arith(r)
        if not h:continue
        for j in range(1,isqrt(top*top//r**3)+1):
            _,v=st.arith(j)
            if not v:continue
            t=r**3*j*j; k=bisect_left(cuts,t)
            first,last,mass=groups.get(k,(t,t,0))
            mass+=st.mul(st.up(h*v/(r*r*j*j)),st.root(st.up(r)))
            groups[k]=(min(first,t),max(last,t),mass)
    return [(root_lo(Q(l)),root_up(Q(h)),m) for l,h,m in groups.values()]

def integrate(c,h,d,E):
    """Four integrated nonnegative coefficients on each natural interval."""
    results=[]
    for y,z,lo,p in ((c*c,h*h,Q(1),0),(h*h,Q(1),c/h,-1)):
        if y>=z:continue
        # The upper u equals 1 at the left edge. Lower u is lo*sqrt(y/t).
        s=h/c if p==0 else 1/h
        k=2*log_up(s)
        J=2*(s-1)
        Hu=z-y if p==0 else y*J
        Lu=y*lo*J
        logratio=log_up(1/lo)
        n0=rho*(Hu-Lu)+E*(z-y)
        s0=gamma*(2*Hu-Lu)
        # p=0 gives log(u_upper/u_lower) = (1/2)log(t/y).
        # p=-1 makes this ratio constant on the entire interval.
        n1=(rho*(k*k/4 if p==0 else logratio*k)+E*J/lo)/(2*d)
        s1=gamma*J/(2*d*lo)
        vmax=lo/s
        n0peak=rho*(1-vmax)+E
        s0peak=gamma*(2-vmax)
        # sup(log(t/y)/(2t)) <= 1/(2ey). The other term is decreasing.
        logpeak=min(k/2,Q('.184')) if p==0 else logratio
        n1peak=(rho*logpeak+E/lo)/(2*d*y)
        s1peak=gamma/(2*d*y*lo)
        results.append(tuple(round_up(rho*moment+E*peak) for moment,peak in
                       ((n0,n0peak),(n1,n1peak),(s0,s0peak),(s1,s1peak))))
    return results

@cache
def setup(left,right,nx,scale,rad):
    a,b,eta=Q(3,32),Q(65,192),Q('.0125')
    l0=(1+a-eta/left)/2; l1=1-b+eta/left
    x=[l0+(l1-l0)*i/nx for i in range(nx+1)]
    weights=[round_up(st.source.frozen_geometry(Q(left),Q(right),a,b,
            {1-v:Q(int(j==i)) for j,v in enumerate(x[:-1])})) for i in range(nx)]
    R=lower_exp(rad*left)
    A=Q('.72')*lower_exp((Q('.28')-3*rad/2)*right)
    B=Q('.72')*upper_exp(((1-b)/2-3*rad/2)*right)
    top=int(root_up(Q(105))/A)+1
    groups=groups_with_edges(top,scale) if isinstance(scale,tuple) else st.supports(top,scale)
    eN=max(Q('1.00061'),upper_exp(1/(a*(lower_exp(a*left)-2))))
    wheels={k:(100*2**k/prod((Q(p-1,p) for p in st.ps[:k]),start=Q(1)),
               *(round_up(eN*Q(st.correction(k,right,i),S)) for i in (2,3,4)))
               for k in (0,5,8,10,12,14)}
    def power(s,z):return upper_exp(max((s-rad*z)*t for t in (left,right)))
    lens=[(power(h,2),power(1-l,2),power(h,3),power(1-l,3)) for l,h in zip(x,x[1:])]
    g=Q('.23614')*(rad*left+Q('2.4543'))-Q('5.128')/R
    vol=min(Q('.73990'),Q('.741')*(1-2*upper_exp(-a*left/2)/(a*left)))
    norm=round_up(6*a*left**2/vol*(1+Q(1,left))*Q('2.5')*upper_exp((2*rad-Q(1,2))*left)/g**2)
    return A,B,groups,R,wheels,weights,lens,norm

def evaluate(left=105,right=120,nx=8,scale=Q(3,2),cuts=(Q(1,64),Q(1,8)),rad=Q('.215')):
    A,B,groups,R,wheels,weights,lens,norm=setup(left,right,nx,scale,rad)
    table={}
    for t0,t1,weight in groups:
        k=max([k for k,w in wheels.items() if w[0]*t1/R<=Q('.0001')] or [0])
        E,c1,c2,c3=wheels[k]; E=round_up(E*t1/R)
        for d in (1,3,5,7,15,21,35,105):
            low=Q(st.down(A*t0/root_up(Q(d))),S)
            top=min(Q(1),round_up(B*t1/root_lo(Q(d))))
            if low>=top:continue
            ws=[low]+[z for z in cuts if low<z<top]+[top]
            cost=Q(0)
            for c,h in zip(ws,ws[1:]):
                for n0,n1,s0,s1 in integrate(c,h,d,E):
                    for w,(na,nb,sa,sb) in zip(weights,lens):
                        ca,cb=n0+n1*na*t1,n0+n1*nb*t1
                        ea,eb=s0+s1*sa*t1*t1,s0+s1*sb*t1*t1
                        cost+=w*min(c1*root_up(ea*eb),c2*root_up(ea*cb),
                                    c2*root_up(ca*eb),c3*root_up(ca*cb))
            table[t0,d]=round_up(Q(weight,S)*cost*norm)
    byD={d:sum(v for (t,dd),v in table.items() if d==dd) for d in (1,3,5,7,15,21,35,105)}
    masks=[sum(w*byD[d] for d,w in st.source.cube.head_mix(i)) for i in range(8)]
    return len(groups),byD,masks

def lower_slabs():
    rows=[
        (90,'.19393653634','.18971011344','.000433561'),
        (95,'.19072871710','.18660932621','.000413562'),
        (100,'.18599375626','.17974684842','.000401067')]
    rad=Q('.199'); a=Q(3,32); b=Q(65,192)
    model=import_module('r007-cut-low-side')
    assert Q('.72')**2*lower_exp((1-b-3*rad)*90)>105
    for left,o0,o1,sq in rows:
        right=left+5
        groups,_,masks=evaluate(left,right,7,(1,25),(),rad)
        short=(1-1/(lower_exp(a*left-Q('.0125'))-2))**(-2)
        new=max(masks)*short
        p0,d0=model.center.principal(left,left,'.199',True,False)
        p1,d1=model.center.principal(left,right,'.199',True,False)
        principal=[Q(p0.hi),Q((p0+(p1-p0)*d1/d0).hi)]
        low=model.printed(model.lo.lowest,left,right,47,True,rho='.199')
        middle=model.printed(model.mi.estimate,left,right,Q('.28'),rho='.199',prime_spacing=True)
        extra=model.wedge.wedge(left,right,'.199')[0]
        exponents=[Q(1,2)-(1-a)/4-rad/2-Q(6,left),
                   Q(1,2)-Q('.28')-rad/2-Q(3,left),
                   Q(1,2)-(1-a)/4-rad/2-Q(3,left),Q(1,2)-2*rad-Q(2,left)]
        start=[low,middle,extra,new]
        end=[v*upper_exp(-5*s) for v,s in zip(start,exponents)]
        yield left,groups,new,Q(o0)-Q(sq)-principal[0]-sum(start),Q(o1)-Q(sq)-principal[1]-sum(end)

if __name__=='__main__':
    n,byD,masks=evaluate()
    display=lambda x:-(-x*10**9//1)/10**9
    print('groups',n,'before head mix',{d:display(v) for d,v in byD.items()})
    print('all divisibility masks',list(map(display,masks)))
    z=lower_exp(Q(3,32)*105-Q('.0125'))
    short=(1-1/(z-2))**(-2)
    print('short-prime factor',display(short),'corrected',display(short*max(masks)))
    for left,groups,strip,ml,mr in lower_slabs():
        print(left,'groups',groups,'strip',display(strip),'margins',-display(-ml),-display(-mr))
