"""Scalar checks for the fixed finite conversion wheels. No L-grid is used."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import pairwise
import sys
import runpy

here = Path(__file__).parent
sys.path.insert(0,str(here.parent/'our-proof-chen-source'/'certificate'))
from bounds import I, Interval, as_text, exp, log, SCALE
from math import isqrt, prod

odd = [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def rho(u): return Q('.12')*u*exp(-u/2)
def root(x):
    a=isqrt(x.lo*SCALE)
    b=isqrt(x.hi*SCALE)
    return Interval(a,b+1)
def survival(p): return prod(Q(x-2,x-1) for x in odd if x<=p)
def upper(x): return Q(x.hi,SCALE)
def log_moments(p):
    rows=[]
    for sigma in [0, Q(1,2)]:
        a,b,c=I(1),I(0),I(0)
        for x in odd:
            if x>p: break
            u=I(1) if sigma==0 else root(I(Q(2*x-3,x*(x-2))))
            v=log(x)
            a,b,c=a*(1+u),b*(1+u)+a*u*v,c*(1+u)+2*b*u*v+a*u*v*v
        rows.append((a-1,b,c))
    return rows

def spectral(p,beta,a=Q('.09'),zmax=Q('.10'),base=Q('42.83'),
             threshold=None,exact_volume=None,factors=(Q('.4'),Q('.75'))):
    L0=base
    L=L0 if threshold is None else threshold
    assert L>=L0
    top=1-2*beta
    pts=[a]+[a+x*(top-a) for x in factors]+[top]
    moment=log_moments(p)
    total=I(0)
    rhs=[]
    for l,h in pairwise(pts):
        A=beta*L0
        B=(1-beta-l)*L0+Q('.1')
        u=A-Q('.1')
        assert u>Q('13.9')
        H=log(B/A)+Q('.05')/u+1/(2*B)
        C=2/A
        D=2/(Q('.1')*u)+2*(B+1)/B**2+2/A**2
        candidates=[]
        for al in [Q(j,4) for j in range(5,11)]:
            M=max(upper(I(C*C)/H+H*al**2),D+C*C*al**2/D)
            candidates.append((M/(2*al),al))
        d,alpha=min(candidates)
        c=Q('.2')*d+H*exp(-u/2)/(1-exp(-2*u))
        c+=(log((B+1)/u)+rho(u/2)+rho((B+1)/2))/2+Q('.22')
        hq=log(h/l)+rho(l*L0)+rho(h*L0)
        poly=[Q('.255')*c*c+Q('1.022')*c*d+Q('1.15')*d*d,
              2*d*(Q('.255')*c+Q('.511')*d),Q('.255')*d*d]
        for j in range(2):
            toe=root(hq)*(exp(h*L/2)/root(I(2)) if j else 1)
            total+=toe*sum(x*y for x,y in zip(poly,moment[j]))
        rhs.append((alpha,as_text(c,True,6),as_text(I(d),True,6)))
    volume=(1/exact_volume if exact_volume else zmax*L/Q('.68'))
    return total*(Q(3,2)*L*exp(-L/2)*survival(p)*volume),rhs

for b in [Q(1,3),Q('.35'),Q('.355'),Q('.36')]:
    print('beta',b)
    for L in [Q('42.83'),Q(44),Q(46),Q(50)]:
        print(L,*[as_text(spectral(p,b,threshold=L)[0],True,8) for p in [23,31,37,41,43]])
    print('kernel',spectral(31,b)[1])

v=survival(53)
for p in [31,37,41,43]:
    e,_=spectral(p,Q('15.1875')/43,Q('4.0625')/43,exact_volume=v)
    m=Q('.169081')*survival(p)/v
    print('old first',p,as_text(e,True,8),as_text(I(m),True,8),
          as_text(Q('.19019')-m-e-Q('1e-28'),False,8))

u=Q('13.9')
pp=sum((exp(-u/2)+exp((Q(1,k)-Q(1,2))*u)/(Q(k,2)-1))/k for k in (3,4,5))
pp+=I(Q(1,4))/(6*(1-I(1)/root(I(2))))
assert upper(pp)<Q('.22')
assert (Q('.74')*(1-rho(Q('.09')*Q('42.83')))).lo>I('.68').hi

def pair_error(lo,hi,Ymin,Ymax,Z,e_z):
    t=Ymin-Q('.1')
    qmass=log((hi-2*Ymax+Q('.2'))/Z)+rho(lo-2*Ymin+Q('.2'))-e_z
    rmass=log((hi-Z-t)/t)+2*rho(t)
    coeff={2:1,3:1+1/lo,4:1/(2*lo),5:1/(6*lo),6:1/(12*lo),7:1/(4*lo)}
    d=sum(v*(k-1) for k,v in coeff.items())
    c=sum(v/(k-Q(1,2))*((k-1)*(k-2)+abs(3-2*k)/t+2/t**2) for k,v in coeff.items())
    error=Q('.047')*exp(-t/2)/t*(1+d+Q(4,27)/t+c)
    gamma=t*exp(-t/2)/25
    return Q(3,2)*hi*qmass*(2*gamma/(6*t)+Q(4,27)*gamma*gamma
                                 +error*(2*rmass+gamma)+Q('.1')/(6*t*t))

def full_spectral_window(lo,hi,beta,z):
    # The endpoint prime sets and the harmonic discrepancy are fixed.
    ps=[2]+odd+([59,61,67,71] if z==Q('4.28') else [])
    v=prod(Q(p-2,p-1) for p in ps if p>2)
    e_z=Q((sum(Q(1,p) for p in ps)-log(z)-Q('.26157')).lo,SCALE)
    upper_principal=runpy.run_path(str(here.parent/'first-main-range.py'))['principal']
    Y0,Y1=lo*beta,hi*beta
    principal=upper_principal(hi,Y1,z,e_z,step=Q(1,2))
    # At a single endpoint pair_error has the same formula as the imported principal.
    principal+=pair_error(lo,hi,Y0,Y1,z,e_z)-pair_error(hi,hi,Y1,Y1,z,e_z)
    print('interval',lo,hi,'Z',z,'triple mass',as_text(principal,True,7))
    for p in [23,31,37,41,43]:
        ch,_=spectral(p,beta,z/hi,base=lo,exact_volume=v)
        print(p,'center',as_text(principal*survival(p)/v,True,7),'character',
              as_text(ch,True,7),'combined',as_text(principal*survival(p)/v+ch,True,7))

for z in [Q('4.0625'),Q('4.28')]:
    for hi in [Q(43),Q('43.5'),Q(44),Q('44.1'),Q('44.25'),Q(45),Q(46)]:
        full_spectral_window(Q('42.83'),hi,Q('.35'),z)
full_spectral_window(Q('43.5'),Q('44.25'),Q('.35'),Q('4.28'))

def sharp_outer(L,beta,Z,endpoint_gap):
    """Three-moment Jensen brackets for the Fourier principal kernel."""
    from bounds import log_interval
    Y=beta*L
    end=L-2*Y
    def bracket(u):
        D=end-u
        if D==0: return Interval(0,0)
        # Exact moments of the positive density F_L on [0,D].
        f={2:1,3:-1-1/L,4:1/(2*L),5:1/(6*L),6:1/(12*L),7:1/(4*L)}
        M0=M1=M2=I(0)
        for k,c in f.items():
            z=exp(-k*D);kd=k*D
            M0+=c*(1-z)/k
            M1+=c*(1-(1+kd)*z)/k**2
            M2+=c*(2-(2+2*kd+kd*kd)*z)/k**3
        p=(D-M1/M0)/Y
        val=M0*log_interval(1+p)/(1+p/2)
        err=(M2-M1*M1/M0)/Y**2
        return Interval((val-err).lo,val.hi)*Q(3,2)/beta
    grid=[Z]+[Q(n,4) for n in range(int(4*Z)+1,int(4*end)+1) if Q(n,4)<end]+[end]
    nodes=[bracket(t) for t in grid]
    val=-endpoint_gap*nodes[0].lower()
    assert end<8*Q('2.30258') # Rosser-Schoenfeld harmonic bound through 10^8
    for j,(l,r) in enumerate(pairwise(grid)):
        left,right=nodes[j],nodes[j+1]
        slope=(right.upper()-left.upper())/(r-l)
        val+=(left.upper()-l*slope+L*(r-l)**2/(16*Y**3))*log(r/l)+slope*(r-l)
        disc=min(rho(l).hi,(2*exp(-l/2)/l).hi)
        val+=Q(disc,SCALE)*(left.upper()-right.lower())
    return val

def chord(lo,hi,strong=False):
    Z=Q('4.28'); beta=Q('.35'); w=41
    ps=[2]+odd+[59,61,67,71]
    volume=prod(Q(p-2,p-1) for p in ps if p>2)
    discrepancy=Q((sum(Q(1,p) for p in ps)-log(Z)-Q('.26157')).lo,SCALE)
    qmass=log(Q('.30')*hi/Z)+rho(Q('.30')*lo)-discrepancy
    h=Q('.30')/beta
    curvature=qmass/(4*beta)*((2*h*h+2*h)/lo**2+Q(25,6)/lo**3)
    allowance=curvature*(hi-lo)**2/8*survival(w)/volume
    upper_principal=runpy.run_path(str(here.parent/'first-main-range.py'))['principal']
    joint_error=pair_error(lo,hi,beta*lo,beta*hi,Z,discrepancy)
    costs=[]
    for L in [lo,hi]:
        if strong:
            mass=sharp_outer(L,beta,Z,discrepancy)+joint_error
        else:
            mass=upper_principal(L,beta*L,Z,discrepancy,step=Q(1,4))
            mass+=joint_error-pair_error(L,L,beta*L,beta*L,Z,discrepancy)
        spec,_=spectral(w,beta,Z/hi,base=lo,threshold=L,exact_volume=volume)
        fee=(survival(w)/volume)*mass+spec
        costs.append(fee)
    print('chord',hi,strong,'curv',as_text(curvature,True,9),'allow',as_text(allowance,True,9),
          'closed charges',[as_text(x+allowance,True,9) for x in costs],
          'common ramp/error',as_text(joint_error,True,8))
for hi in [Q(44),Q('44.25'),Q('44.5'),Q(45),Q(46)]:
    chord(Q('42.83'),hi)
for hi in [Q('44.25'),Q('44.5'),Q('44.75'),Q(45)]:
    chord(Q('42.83'),hi,True)
