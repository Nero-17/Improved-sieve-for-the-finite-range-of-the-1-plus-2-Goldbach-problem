"""Analytic conductor-strip integral with the two physical lengths kept correlated."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import prod,isqrt,gcd
from bisect import bisect_left

z=import_module('r007-strip-primitive')
st=z.st
a,b,eta=Q(3,32),Q(65,192),Q(1,80)
integrate=cache(z.integrate)

def xedges(left,n,shape=Q(0)):
    l=(1+a-eta/left)/2;h=1-b+eta/left
    if isinstance(shape,tuple):return [l+(h-l)*v for v in (0,*shape,1)]
    return [l+(h-l)*(t+shape*t*(1-t)) for i in range(n+1) for t in (Q(i,n),)]

@cache
def geometry(left,right,n,shape):
    edges=xedges(left,n,shape)
    return [z.round_up(st.source.frozen_geometry(Q(left),Q(right),a,b,
              {1-v:Q(int(j==i)) for j,v in enumerate(edges[:-1])})) for i in range(n)]

@cache
def corners(left,right,n,rad,shape=Q(0)):
    edges=xedges(left,n,shape)
    return [[tuple(z.upper_exp((s-j*rad)*L) for s,j in ((x,2),(1-x,2),(x,3),(1-x,3)))
             for L in (left,right) for x in (x0,x1)] for x0,x1 in zip(edges,edges[1:])]

@cache
def four_range_euler(k,L,degree,bounds=(41,53,79)):
    # Split by the final selected prime.
    ps=st.ps; cap=z.upper_exp(Q(L))
    pmin=ps[k-1]
    def net(p):
        d=Q(p-1,p)
        x=Q(p-1,p-2)*d
        return (x if degree==2 else x*z.root_up(d) if degree==3 else x*d)
    answer=prod((max(1,net(p)) for p in ps[:k]),start=Q(1))
    for lo,hi in zip((7,*bounds),(*bounds,None)):
        if hi is not None and hi<pmin:continue
        lower=[p for p in ps[k-1:] if p>lo][0]
        used=prod(ps[:k-1])*lower
        if used>cap:continue
        if degree==2:
            gain=prod(net(p) for p in ps[:k])
        elif hi is None:
            gain=Q(1)
        else:
            gain=prod(net(p) for p in [p for p in ps if p<=hi][-k:])
        for p in [p for p in ps if p>lower]:
            if used*p>cap:break
            used*=p;gain*=Q(p-1,p-2)
        answer=max(answer,gain)
    return st.up(answer)

@cache
def high_setup(left,right,n,rad,common_euler=False):
    R=z.lower_exp(rad*left); logR=rad*right
    gamma=Q(1); primorial=1
    for p in st.ps:
        if primorial*p>z.upper_exp(logR):break
        gamma*=Q(p-1,p-2);primorial*=p
    weights=geometry(left,right,n,Q(0))
    eN=z.upper_exp(1/(a*(z.lower_exp(a*left)-2)))
    if right<=120:
        eN=max(eN,Q('1.00061'))
        gamma=z.gamma
    wheels={}
    for k in ((8,) if common_euler else (0,5,8,10,12,14)):
        wheel=prod((Q(p-1,p) for p in st.ps[:k]),start=Q(1))
        E=z.round_up(Q(106,35)*(1+logR)*z.upper_exp(Q(1,7))*2**k/wheel)
        if right<=120:E=Q(100*2**k)/wheel
        if common_euler:
            assert k==8 and right<=120
            assert four_range_euler(8,120,2)<st.up(Q('1.372'))
            assert four_range_euler(8,120,3)<st.up(Q('1.161'))
            wheels[k]=[E,eN*Q('1.372'),eN*Q('1.161'),eN*Q('1.161')]
        else:
            wheels[k]=[E,*[z.round_up(eN*Q(st.correction(k,right,i),st.S)) for i in (2,3,4)]]
    g=Q('.23614')*(rad*left+Q('2.4543'))-Q('5.128')/R
    vol=Q('.741')*(1-2*z.upper_exp(-a*left/2)/(a*left))
    if right<=120:vol=min(vol,Q('.73990'))
    norm=z.round_up(6*a*left**2/vol*(1+Q(1,left))*Q('2.5')*z.upper_exp((2*rad-Q(1,2))*left)/g**2)
    return None,None,None,R,wheels,weights,gamma,norm

@cache
def individual_masses(top,plain=False):
    terms=[]
    for r in range(1,top+1):
        if r**3>top*top:break
        m,_=st.arith(r) if not plain else (Q(1),0)
        if plain:
            if gcd(r,210)!=1:continue
            if 1<r<121:m=Q(1,r-2)
            elif r>=121:
                assert r<11*13*17
                m=Q(13,9*r)
        if not m:continue
        for j in range(1,isqrt(top**2//r**3)+1):
            _,v=st.arith(j) if not plain else (0,int(gcd(j,210)==1))
            if v:
                t=r**3*j**2
                terms.append((t,z.root_lo(Q(t)),z.root_up(Q(t)),r*j,z.round_up(m*v*z.root_up(Q(r))/(r*r*j*j))))
    return terms

def averaged(left,right,n,edges,rad=Q('.199'),mid=Q('.28'),wheel=None,coarse=False,shape=Q(0),cuts=(),plain=False,common_euler=False):
    _,_,_,R,wheels,weights,gamma,norm=high_setup(left,right,n,rad,common_euler)
    A=Q('.72')*min(z.lower_exp((mid-3*rad/2)*t) for t in (left,right))
    data=corners(left,right,n,rad,shape)
    if shape:weights=geometry(left,right,n,shape)
    fee=dict.fromkeys((1,3,5,7,15,21,35,105),Q(0))
    groups={}
    for t,t0,t1,rj,weight in individual_masses(int(z.root_up(Q(105))/A)+1,plain):
        g=bisect_left([v*v for v in edges],t)
        groups.setdefault(g,[]).append((t0,t1,rj,weight))
    for terms in groups.values():
        top=max(rj for _,_,rj,w in terms)
        k=wheel if wheel is not None else max([k for k,ww in wheels.items() if ww[0]*top/R<=Q('.0001')] or [0])
        if isinstance(k,tuple):k=k[int(top>1)]
        E,c1,c2,c3=wheels[k]
        for D in fee:
            sums={}
            items=[(t0,t1,rj,w) for t0,t1,rj,w in terms if A*t0<z.root_up(Q(D))]
            if not items:continue
            m0=min(t0 for t0,t1,rj,w in items)
            cap={hi:max((rj for t0,t1,rj,w in items if A*t0<hi*z.root_up(Q(D))),default=1)
                 for hi in (*cuts,Q(1))}
            for t0,t1,rj,w in items:
                c=Q(st.down(A*(m0 if coarse else t0)/z.root_up(Q(D))),st.S)
                real=Q(st.down(A*t0/z.root_up(Q(D))),st.S)
                if c>=1:continue
                for ix,(lo,hi) in enumerate(zip((0,*cuts),(*cuts,Q(1)))):
                    if real>=hi:continue
                    ii=integrate(max(c,lo),hi,D,z.round_up(E*(cap[hi] if coarse is True else rj)/R))
                    for j,(n0,n1,s0,s1) in enumerate(ii):
                        v=sums.setdefault((ix,j),[Q(0)]*4)
                        v[0]+=w*n0;v[1]+=w*n1*t1;v[2]+=w*s0;v[3]+=w*s1*t1*t1
            for a0,a1,b0,b1 in sums.values():
                b0*=gamma/z.gamma;b1*=gamma/z.gamma
                for coeff,cs in zip(weights,data):
                    pp=[[],[],[],[]]
                    for na,nb,sa,sb in cs:
                        ca,cb=a0+a1*na,a0+a1*nb
                        ea,eb=b0+b1*sa,b0+b1*sb
                        for i,p in enumerate((ea*eb,ea*cb,ca*eb,ca*cb)):pp[i].append(p)
                    fee[D]+=coeff*min(C*z.root_up(max(v)) for C,v in zip((c1,c2,c2,c3),pp))
    short=(1-1/(z.lower_exp(a*left-eta)-2))**(-2)
    return len(groups),z.round_up(norm*short*max(sum(w*fee[d] for d,w in st.source.cube.head_mix(k)) for k in range(8)))

def simple_middle(left,right,rad,mid):
    m=import_module('r007-head-switch-middle')
    _,_,_,R,wheels,_,K,_=high_setup(left,right,1,rad)
    H=Q(8,35)*(rad*right+Q('2.547'))+Q(106,35)/R
    E,ncorr,_,_=wheels[8]
    rsum=z.upper_exp(Q(11,9)*(1/(11*z.root_lo(Q(11)))+1/z.root_lo(Q(11))))
    norm=6*a*left**2/(Q('.741')*(1-2*z.upper_exp(-a*left/2)/(a*left)))*Q('2.5')
    g=Q('.23614')*(rad*left+Q('2.4543'))-Q('5.128')/R
    norm*=Q('.72')*z.upper_exp((mid+rad/2-Q(1,2))*left)/g**2
    norm*=ncorr*(1-1/(z.lower_exp(a*left-eta)-2))**-2
    discounts={}
    for d in (1,3,5,7,15,21,35,105):
        W=Q('.72')*z.lower_exp(mid*left)/z.root_up(Q(d))
        mass=2*Q('.237')*rsum+E*z.upper_exp(rad*left/2)*z.upper_exp(Q(1,18))/W
        ell=(mid+rad/2)*left+z.log_up(Q(d))/2
        discounts[d]=2*K*H*mass*m.pricing(Q(left),ell)/z.root_lo(Q(d))
    return z.round_up(norm*max(sum(w*discounts[d] for d,w in st.source.cube.head_mix(k)) for k in range(8)))

def low_rows(n,shape,wheel,plain=False,common_euler=False):
    gate=import_module('r007-cut-low-side'); rad=Q('.199')
    rows=[
        (90,'.19280601','.18674293','.00028284131','.00228446710'),
        (95,'.18291089','.18087686','.00617398686','.00347595366'),
        (100,'.17921708','.17884808','.00553204286','.00039304803')]
    for left,s0,s1,m0,m1 in rows:
        right=left+5; rho='.199'
        _,strip=averaged(left,right,n,(1,),wheel=wheel,coarse=True,shape=shape,plain=plain,common_euler=common_euler)
        p0,d0=gate.center.principal(left,left,rho,True,False)
        p1,d1=gate.center.principal(left,right,rho,True,False)
        principal=[Q(p0.hi),Q((p0+(p1-p0)*d1/d0).hi)]
        low=gate.printed(gate.lo.lowest,left,right,47,True,rho=rho)
        middle=gate.printed(gate.mi.estimate,left,right,Q('.28'),rho=rho,prime_spacing=True)
        wedge=gate.wedge.wedge(left,right,rho)[0]
        rates=[Q(1,2)-(1-a)/4-rad/2-Q(6,left),Q(1,2)-Q('.28')-rad/2-Q(3,left),
               Q(1,2)-(1-a)/4-rad/2-Q(3,left),Q(1,2)-2*rad-Q(2,left)]
        start=[low,middle,wedge,strip]
        end=[p*z.upper_exp(-5*t) for p,t in zip(start,rates)]
        yield left,strip,Q(m0)+Q(s0)-principal[0]-sum(start),Q(m1)+Q(s1)-principal[1]-sum(end)

def above_105(n,wheel,common_euler=False):
    _,cost=averaged(105,120,n,(1,64),Q('.215'),wheel=wheel,coarse=True,shape=Q(1,2),
                   cuts=(Q(1,64),Q(1,8)),plain=True,common_euler=common_euler)
    margins=[]
    for t,base in ((0,Q('.01462268')),(15,Q('.00961315'))):
        second=Q('.002390173')*z.upper_exp(-Q('.08392857')*t)
        if n==5 or common_euler:second=Q('.002097794')*(1+Q(t,105))**3*z.upper_exp(-Q('.1125')*t)
        margins.append(base-Q('.002707177')-second-cost*z.upper_exp(-Q('.0681')*t))
    return (cost,*margins)

def above_155():
    rad=Q('.215');mid=Q('.295')
    _,physical=averaged(155,200,5,(1,),rad,mid,wheel=8,coarse=True,shape=Q(1,2),plain=True)
    middle=simple_middle(155,200,rad,mid)
    start,end=import_module('r008-switch').endpoints(155,200,'.215')
    right=end[0]+end[1]+middle*z.upper_exp(-(Q(1,2)-mid-rad/2-Q(3,155))*45)
    right+=physical*z.upper_exp(-(Q(1,2)-2*rad-Q(2,155))*45)
    return middle,physical,start[0]+start[1]+middle+physical,right

if __name__=='__main__':
    up=lambda x:-(-x*10**9//1)/10**9
    down=lambda x:-up(-x)
    for n,shape,wheel,plain in ((4,Q(1,2),(8,5),False),(5,0,(8,5),False),
                               (5,Q(1,2),8,True),(6,Q(1,2),8,True)):
        for left,strip,l,r in low_rows(n,shape,wheel,plain):
            print(left,n,'wheel',wheel,'plain moments',plain,up(strip),down(l),down(r))
    for n,wheel in ((6,8),(5,(10,8))):
        cost,l,r=above_105(n,wheel)
        print('105--120',n,wheel,up(cost),down(l),down(r))
    print('155--200',*[up(v) for v in above_155()])
    for l,sp,ml,mr in low_rows(6,Q(1,2),8,True,True):
        print(l,'two Euler constants',up(sp),down(ml),down(mr))
    sp,ml,mr=above_105(6,8,True)
    print('105--120 two Euler constants',up(sp),down(ml),down(mr))

