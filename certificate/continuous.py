"""Directed continuum principal at depth 25.2/L. No discrete prime cells."""
from fractions import Fraction as F
from math import ceil, factorial, floor
import sys
import numpy as np

unit=10**12
a,d,theta=F(3,32),F(21,80),F(19,40)

def cq(x,y):return -((-x)//y)

def states(mesh,targets,capacity):
    assert 2<=mesh<=2048 and max(targets)<=12*mesh and capacity<=65*mesh
    k=np.arange(capacity+1,dtype=np.int64)
    el=np.zeros_like(k);cl=el.copy();eu=el.copy();cu=el.copy()
    xl=el.copy();xu=el.copy();result={}
    for n in range(mesh+1,max(targets)+1):
        cut=np.maximum(3*(n-1),np.minimum(3*n,k))
        length=cut-3*(n-1)
        num=(3*n-cut)*mesh*unit; den=cut*n
        prev=np.maximum(0,k-(n-1))
        ell=el+cl[prev]//n
        cll=cl+num//den+length*el[prev]//(3*n)
        cuu=np.empty_like(k);euu=np.empty_like(k)
        cuu[:n]=cu[:n]+cq(num[:n],den[:n])
        euu[:n]=eu[:n]+cq(cuu[0],n-1)
        for l in range(n,len(k),n):
            h=min(len(k),l+n)
            ix=slice(l,h);back=slice(l-n,h-n)
            euu[ix]=eu[ix]+cq(cuu[back],n-1)
            cuu[ix]=cu[ix]+cq(num[ix],den[ix])+cq(length[ix]*euu[back],3*(n-1))
        # Supremum/infimum in one capacity cell, with the singleton removed.
        xl+=length*el[np.maximum(0,k+1-(n-1))]//(3*n)
        xu+=cq(np.maximum(0,np.minimum(3,k+1-3*(n-1)))*euu[np.maximum(0,k-n)],3*(n-1))
        el,cl,eu,cu=ell,cll,euu,cuu
        assert 3*mesh*unit<2**62 and max(eu.max(),cu.max())<20*unit
        assert np.all(el<=eu) and np.all(cl<=cu)
        if n in targets:
            result[n]=tuple(z.copy() for z in (el,eu,xl,xu))
    return result

def required(L):
    L=F(L)
    T=lambda v: 1+v+v*v/2+v**3/6
    t=L-90
    dist=(F('1.157')+F('.69')*(L-108)/(L-66))/(L+F('.0007')*t*(L-108))
    switch=F('1.78108')*a*(F('.27629')*L-F('1.345'))/((1-F('.000222'))*(F('.2375')*L-F('1.465')))
    switch+=F('.000046382')+90*F('.001193')/(L*T(3*t/64))+F('.004671')/T(F('.0141')*t)+F('.005212')/T(F('.105')*t)
    return F('.406574580')-F('.1990149')+dist+switch

def add(p,q):
    return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]

def mul(p,q):
    z=[0]*(len(p)+len(q)-1)
    for i,b in enumerate(p):
        for j,c in enumerate(q):z[i+j]+=b*c
    return z

def scale(p,b):return [F(b)*v for v in p]
def deriv(p):return [i*p[i] for i in range(1,len(p))] or [F(0)]

def decreasing():
    # t=L-90. Form -R' above a product of positive denominators.
    L=[F(90),F(1)]; s=lambda c:add(L,[-F(c)])
    T=lambda v:[F(v)**j/factorial(j) for j in range(4)]
    terms=[(add(scale(s(66),'1.157'),scale(s(108),'.69')),
            mul(s(66),add(L,scale(mul(s(90),s(108)),'.0007')))),
           (scale(add(scale(L,'.27629'),[-F('1.345')]),F('1.78108')*a),
            scale(add(scale(L,'.2375'),[-F('1.465')]),F('.999778'))),
           ([F(90)*F('.001193')],mul(L,T(F(3,64)))),
           ([F('.004671')],T('.0141')),([F('.005212')],T('.105'))]
    N,D=[F(0)],[F(1)]
    for p,q in terms:
        assert all(c>0 for c in q)
        num=add(mul(p,deriv(q)),scale(mul(q,deriv(p)),-1))
        den=mul(q,q)
        N,D=add(mul(N,den),mul(num,D)),mul(D,den)
    while N and not N[-1]:N.pop()
    print('negative derivative numerator degree',len(N)-1,'nonpositive powers',[j for j,b in enumerate(N) if b<=0],flush=True)
    assert N and min(N)>0

def exact_log(v,terms=80):
    assert v>=1
    t=(v-1)/(v+1)
    lower=2*sum(t**(2*k+1)/(2*k+1) for k in range(terms))
    return lower,lower+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))

def constants():
    z=90*a
    assert F('.741')*(1-2/(z*sum((z/2)**k/factorial(k) for k in range(16))))/(F(5,16)*a)>F('25.2')
    g=theta-3*a
    lo,hi=exact_log(g/a)
    v,w=exact_log(d*(theta-g)/(g*(theta-d)))
    assert F('.53585861388130')<(lo+3*a*v/theta)/2<=(hi+3*a*w/theta)/2<F('.53585861388132')

def certificate():
    constants();decreasing()
    knots=[90,105,120,140,165,200,285]
    ys=[F('25.2')/r for r in knots[1:]]
    m=128
    targets={fn(m/y) for fn in (floor,ceil) for y in ys}
    ds=states(m,targets,max(ceil(m*theta/(a*y)) for y in ys))
    margins=[]
    for l,r,y in zip(knots,knots[1:],ys):
        J=principal(y,m,ds)[0]
        # Costs are printed up and revenues down in millionths.
        ordinary=floor(J*10**6)
        needed=ceil(required(l)*10**6)
        margins.append(ordinary-needed)
        print('interval',l,r,'principal lower',ordinary,'required upper',needed,'margin',ordinary-needed,flush=True)
    assert margins==[920,1107,458,556,872,317]

def principal(y,m,cells):
    tl,tu=floor(m/y),ceil(m/y)
    el=(F(int(cells[tl][0][ceil(m*theta/(a*y))]),unit)/y)
    eu=(F(int(cells[tu][1][floor(m*theta/(a*y))]),unit)/y)
    lo,hi=0,0
    l=a
    for k in range(floor(m*(theta-a)/(a*y)),-1,-1):
        h=min(d,theta-a*y*F(k,m))
        if h>l:
            t=(h-l)/l
            z=t-t*t/2
            left=floor(z*unit/2); right=ceil((z+t**3/3)*unit/2)
            lo+=left*int(cells[tl][2][k])
            hi+=right*int(cells[tu][3][k])
            l=h
        if h==d:break
    assert l==d
    H=F(hi,unit**2)/y
    return 1-eu-F('.53585861388132')-H,1-el-F('.53585861388130')-F(lo,unit**2)/y,el,eu,H

def check(mesh,ls):
    ys=[F('25.2')/F(l) for l in ls]
    ns={fn(mesh/y) for y in ys for fn in (ceil,floor)}
    cap=max(ceil(mesh*theta/(a*y)) for y in ys)
    ds=states(mesh,ns,cap)
    for L,y in zip(ls,ys):
        low,high,el,eu,extra=principal(y,mesh,ds)
        q=required(L)
        print(L,'y',float(y),'root',float(1-eu),float(1-el),'extra <=',float(extra),
              'J',float(low),float(high),'against',float(q),'net',float(low-q),'slope>',float((low-F('.40657458'))/y),flush=True)
if __name__=='__main__':
    if len(sys.argv)==1:certificate()
    else:check(int(sys.argv[1]),[F(l) for l in sys.argv[2:]] or [90,108,140,200,285])
