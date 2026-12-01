"""Eight-prefix central direct Abel trial using analytic upper endpoints only."""
from contextlib import contextmanager,ExitStack
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import factorial,comb
from pathlib import Path
import sys
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
s=import_module('analytic-cap-spectrum')
low,m,both,paper,I=s.low,s.m,s.both,s.paper,s.I
from bounds import exp,log,log_interval,exp_times,as_text
lo,hi=m.lower,m.upper
a,c,b=Q(3,32),Q(31,96),Q(65,192)
sigma=Q(50,193)
shapes=((23,661,0,632),(17,359,0,632),(13,179,0,632),(11,157,0,632),
        (7,79,0,652),(7,71,5500,652),(7,47,2971,652),(5,41,2213,652),
        (5,31,941,652),(5,23,941,652),(5,19,587,652),(13,29,383,430),(11,19,179,430),(7,17,157,430))
rows=((90,95,5500,23),(95,100,9000,29),(100,105,14400,29),(105,108,20000,29))
herm=import_module('r009-low-hermite-prices')
def dep_mean(head,inner,outer,orders,tail,drift=None):
    x=2971
    def partial(es,k):
        return sum(((-1)**j*es[j] for j in range(k+1)),I(0))
    if inner==outer: # root
        es=m.signed(head,x,5)
        other=[partial(es,5-j) for j in range(6)]
    else:
        u=m.signed(head,inner,6);w=m.signed(inner,x,2)
        us=[partial(u,d) for d in orders]
        other=[sum(((-1)**k*w[k]*us[k+j] for k in range(len(orders)-j)),I(0))
               for j in range(len(orders))]
    A,B=tail
    if drift is not None:
        poly=I(0);der=I(0);err=Q(0)
        for j,v in enumerate(other):
            v=(-1)**j*v
            poly+=v*low.bounds(A**j,B**j)/factorial(j)
            if j:
                der+=v*low.bounds(A**(j-1),(B+drift)**(j-1))/factorial(j-1)
            if j>=2:
                err+=max(-lo(v),hi(v))*comb(j,2)*(B+drift)**(j-1)/(2971*factorial(j))
        return m.volume(head)*(poly+low.bounds(-err,err)),m.volume(head)*der
    def ep(j):
        if j==0:return I(1)
        if j==1:return low.bounds(A,B)
        # Union bound for repeated indices in (sum g)^j.
        small=A**j-comb(j,2)*B**(j-1)/2971
        return low.bounds(max(Q(0),small)/factorial(j),B**j/factorial(j))
    return m.volume(head)*sum(((-1)**j*v*ep(j) for j,v in enumerate(other)),I(0))

def calc(l,r,T,head,point=False,ramp=False):
    v0=log(T); V=I('.742')/v0
    delta=hi(I(2)/(m.root(T)*v0))
    capmass=paper.paper_prefix(2971,1)+Q(1,2)
    def mass(Tsel,pt):
        # D(Tsel)=epsilon or unspecified. Correction H(T)=sum_{2971<p<=T}1/[p(p-1)].
        v=log(Tsel); base=log_interval(v)+Q('.26149721')-capmass
        lim=hi(I(2)/(m.root(Tsel)*v))
        err=lim*pt if pt is not None else 0
        top=lim*pt if pt is not None else lim
        return lo(base)+err,hi(base)+top+Q('0.000000003')+hi(I('1.52')/(2971*log(2971)))
    P=[];spectrum=s.spec_kernel(m.marked)
    root_slope=0;upper_slopes=[]
    def abc(h,i,t,d):
        t=t or T
        if t<=2971:return both.abc(h,i,t,d)
        ratio=point if point is not False else None
        nonlocal root_slope
        if point=="affine" and t==T:
            val,der=dep_mean(h,i,t,d,mass(t,Q(0)),delta)
            if len(d)==1:
                root_slope=lo(der)
            else:
                upper_slopes.append(hi(der))
                val+=delta*max(0,hi(der))
            return val,*spectrum(h,i,t,d)
        mu=mass(t,ratio if t==T else None)
        return dep_mean(h,i,t,d,mu),*spectrum(h,i,t,d)
    root,_,rootC=abc(head,T,T,(5,))
    raw=[]
    for h,i,t,d in shapes:
        val,A,C=abc(h,i,t,tuple(map(int,str(d))))
        raw.append(tuple(map(both.rounded,(hi(val),A,C))))
    slope=lambda x:(l+r)/8*x[1]+x[2]
    hull=[];cross=[]
    for elt in sorted(raw):
        while hull and slope(hull[-1])>slope(elt):
            cut=(elt[0]-hull[-1][0])/(slope(hull[-1])-slope(elt))
            if cut>cross[-1]:break
            hull.pop();cross.pop()
        if not hull:hull.append(elt);cross.append(0)
        elif slope(hull[-1])>slope(elt):hull.append(elt);cross.append(cut)
    gates=[both.nearest(Q(3,5)*exp(l/2)*x) for x in cross[1:]]
    while gates and hi(log(gates[-1]))+(r-l)/2>=b*r:hull.pop();gates.pop()
    gates=[max(T+i,g) for i,g in enumerate(gates,1)]
    P,A,C=zip(*hull)
    A=[max(A[i:]) for i in range(len(A))];C=[max(C[i:]) for i in range(len(C))]
    if lo(log(gates[0]))<=a*l:raise ValueError('first gate')
    if max(gates)<1 or any(g>=h for g,h in zip(gates,gates[1:])):raise ValueError('disordered')
    rootC=max(Q(0),rootC-(A[0]*s.theta_lower(T)+C[0]*s.rank_bounds(T)[0])/2)
    Es=Q('.12')*b*l*exp(-b*l/2)
    D=delta*point if point is not False and point!="affine" else 0
    H=hi(I('1.52')/(T*v0))-D
    Vlo=I(".74100596")/v0*exp(-delta)
    gfull=hi(log_interval(I(b*r)/v0))+H+hi(Es)
    gextra=max(0,hi(log_interval(I(a*r)/v0)))+max(0,H+delta)
    principal=Q(3,5)*(1+I(P[-1]*gfull+P[0]*gextra)/(2*Vlo))
    squ=(Q(9,64)*hi(I("1.52")/(T*v0))+12*exp(-Q(".3")*l)+Q(".22")*exp(-Q(".2")*l)+I(3*l/4)/(exp(c*l)-1))/Vlo+Q("1e-8")
    assert hi(principal)<Q("1.41") and gextra<Q(".04") and hi(squ)<Q(".00007")
    const=P[0]*H+P[-1]*Es
    logs=[log(g) for g in gates]
    for i,(g,v) in enumerate(zip(gates,logs)):
        const+=(P[i+1]-P[i])*(I('1.52')/(g*v)+Q('.000222')*int(hi(v)+(r-l)/2>=lo(log(10**8))))
    def J(w):return (b-w-c*log(b/w))/(b-c)-Es-Q('.12')*w*l*exp(-w*l/2)
    refund=P[0]*lo(J(c))
    for i,v in enumerate(logs):
        w=max(c,hi(v)/l,(hi(v)+(r-l)/2)/r)
        if w<b:refund+=(P[i+1]-P[i])*max(Q(0),lo(J(w)))
    B0=1-(b*l)**2*exp(-b*l/2)/25-Q('1.002')*(1-exp(-(b-c)*l))/((b-c)*l)
    lam=Q(1,2)-b
    F=exp(-lam*r)*(A[-1]+C[-1]/(b*r))
    deriv=exp(-lam*r)*(-lam*(A[-1]+C[-1]/(b*r))-C[-1]/(b*r*r))
    output=[]
    for L in (l,r):
        knots=[v0,*[v+(L-l)/2 for v in logs],I(b*L)]
        main=const+sum((p*log_interval(y/x) for p,x,y in zip(P,knots,knots[1:])),I(0))
        extra=P[0]*(max(Q(0),hi(log_interval(I(a*L)/v0)))+max(Q(0),delta+H))
        expense=6*exp(-L/2)*(2*V+sigma*rootC)
        for i,v in enumerate(knots[1:]):
            da=A[i]-(A[i+1] if i+1<len(A) else 0)
            dc=C[i]-(C[i+1] if i+1<len(C) else 0)
            mult=Q('1.002')*da+dc*(I(1)/v+I('1.5')/(v*v))
            ep=exp_times(hi(gates[i]*mult),-l/2) if i<len(gates) else exp_times(hi(mult),-lam*L)
            expense+=3*sigma*ep
        last=(Q('1.002')*A[0]+C[0]*(1/(a*L)+Q('1.5')/(a*L)**2))
        expense+=3*sigma*exp_times(last,(a-Q(1,2))*L)
        rootpart=lo(root)-(main+extra)/2+refund/2-expense
        if point=="affine":rootpart+=min(Q(0),delta*(P[0]+root_slope))
        if ramp:rootpart+=3*sigma*B0*(F+deriv*(L-r))
        answer=(rootpart-(Q('.000070')+Q('1e-12'))*V)*a*L/Q('.742')
        output.append(lo(answer))
    if point=="affine" and "--der" in sys.argv:print("derivatives",float(P[0]+root_slope),float(max(upper_slopes)), "pole square", float(hi(principal)),float(hi(squ)))
    return output,len(hull)

def sw(l,T):
    if l<105:return Q('.208198458')+(Q('.203805975')-Q('.208198458'))*(T-90)/15
    return Q('.201386011')+(Q('.201012194')-Q('.201386011'))*(T-105)/3

if __name__=='__main__':
    prefixes=(359,383,587,641,661,941,2213,2971)
    shared={key:paper.paper_moments[key] for key in prefixes}
    with patch.dict(paper.paper_moments,shared,clear=True),herm.prices((11,37,179)):
        for l,r,T,h in rows:
            for split in ([False,Q(0),Q(1),"affine"] if '--diagnostic' in sys.argv else ["affine"]):
                vals,n=calc(Q(l),Q(r),T,h,split)
                print(l,r,T,h,split,n,[float(v) for v in vals], 'net',float(min(v-sw(l,x) for x,v in zip((l,r),vals))),flush=True)

