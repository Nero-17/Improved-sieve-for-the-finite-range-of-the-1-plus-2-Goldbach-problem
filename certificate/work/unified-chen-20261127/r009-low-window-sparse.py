"""Paired endpoint costs for shortened ordinary menus in the 60--68 interval."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import combinations
from math import exp, log
from unittest.mock import patch

env=import_module('r009-low-window-envelope')
env.initialize()
b,m,I=env.both,env.m,env.I
l,r,Z,beta,cap,head=Q(60),Q(68),Q('5.89'),Q('.3525'),359,7
nu,original_gates,rows,prices=env.menu(l,r,Z,beta,cap)
sw=(Q('.170947685774'),Q('.171547582326'))
square=Q('.000857828')


def verify(indices,gates,speed=nu):
    def chosen(*args):
        return speed,list(gates),[rows[i] for i in indices],[prices[i] for i in indices]
    with patch.object(b,'choose_menu',chosen):
        o=b.ordinary(l,r,Z,beta,cap,head)
    net=env.ordinary.z.outer.mixed(l,r,[m.lower(v) for v in o],[I(v) for v in sw],square)
    return o,net


def components(ii,gates,speed=nu):
    rates=[tuple(map(float,prices[i])) for i in ii]
    mass0,mass1,log0=zip(*rates)
    rho=float(speed); z=float(Z);lf,rg=float(l),float(r)
    S=m.scalar(2,cap)
    d0=float(m.lower(Q(1,2)+S[0]-S[5]-b.log_interval(b.log(cap))-Q('.261497213')))
    tail=float(Q('.002584')-m.scalar(71,cap)[4]);ee=.12*18.42*exp(-18.42/2)
    constant=mass0[0]*(tail-d0)+mass0[-1]*ee
    for i,t in enumerate(gates):
        d=mass0[i+1]-mass0[i]
        constant+=d*(1.52/(t*log(t))+(.000222 if log(t)+rho*(rg-lf)>=log(1e8) else 0))
    result=[]
    for L in (lf,rg):
        ts=[float(v)*exp(rho*(L-lf)) for v in gates]+[exp(float(beta)*L)]
        ys=[log(cap)]+[log(t) for t in ts]
        harm=constant+sum(v*log(b/a) for v,b,a in zip(mass0,ys[1:],ys))
        spec=0
        for j,t in enumerate(ts):
            nxt= j+1 if j<len(gates) else None
            da=mass1[j]-(mass1[nxt] if nxt is not None else 0)
            dc=log0[j]-(log0[nxt] if nxt is not None else 0)
            spec+=t*(1.002*da+dc*(1/ys[j+1]+1.5/ys[j+1]**2))
        result.append((harm+6*float(b.sigma)*exp(-L/2)*spec)/(2*float(m.volume(cap))))
    return result


original=tuple(range(len(rows)))
base_ends,base_net=verify(original,original_gates)
base_components=components(original,original_gates)


def net_estimate(ii,gates,speed=nu):
    costs=components(ii,gates,speed)
    a,h=[float(m.lower(v))+old-new for v,old,new in zip(base_ends,base_components,costs)]
    c,d=map(float,sw)
    v=float((r-l)/8)
    tests=[a-c,h-d]
    if h>a and d>c:
        t=v*(d-c)/((h-a)*(1-exp(-v)))
        if 1<t<exp(v):
            tests.append(a-c-(d-c)/(1-exp(-v))+(h-a)*(1+log(t))/v)
    return min(tests)-float(square)-1e-12


@cache
def edge(i,j,alpha,speed):
    p,a,c=(float(y-x) for x,y in zip(prices[i],prices[j]))
    alpha=float(alpha);s=float(speed);p,a,c=p,-a,-c
    leftL,rightL,delta=float(l),float(r),float(r-l)
    def cost(t):
        return p*(1.52/(t*log(t))+(.000222 if log(t)+delta*s>=log(1e8) else 0))+sum(
            w*(-p*log(u)+6*float(b.sigma)*exp(-L/2+u)*(1.002*a+c*(1/u+1.5/u**2)))
            for L,w,u in ((leftL,alpha,log(t)),(rightL,1-alpha,log(t)+delta*s)))
    def gradient(v):
        return -p*1.52*exp(-v)*(1/v+1/v**2)+sum(
            w*(-p/u+6*float(b.sigma)*exp(-L/2+u)*(1.002*a+c*(1/u+.5/u**2-3/u**3)))
            for L,w,u in ((leftL,alpha,v),(rightL,1-alpha,v+delta*s)))
    left,right=log(cap),min(float(beta*l),float(beta*r)-float(r-l)*s)
    lower,upper=left,right
    for _ in range(40):
        v=(lower+upper)/2
        if gradient(v)>0:upper=v
        else:lower=v
    vals=[round(exp((lower+upper)/2)),int(1e8*exp(-delta*s))]
    vals=[t for t in vals if left<log(t)<right]
    return min(vals,key=cost) if vals else None


def probe(K,alpha,speed):
    fits=[]
    for idx in combinations(original,K):
        ts=[edge(i,j,alpha,speed) for i,j in zip(idx,idx[1:])]
        if None in ts or ts!=sorted(set(ts)):continue
        fits.append((net_estimate(idx,ts,speed),idx,ts))
    return max(fits) if fits else None


if __name__=='__main__':
    for K in (4,5,6,7,8,9):
        screen=[(candidate,alpha,speed) for speed in (Q(15,32),Q('.45'),Q('.48'))
                for alpha in (Q(0),Q('.25'),Q('.5'),Q('.75'),Q(1))
                if (candidate:=probe(K,alpha,speed)) is not None]
        (guess,idx,gates),alpha,speed=max(screen)
        o,net=verify(idx,gates,speed)
        print(K,idx,'alpha',alpha,'speed',speed,'gates',gates,'O',
              *[env.ordinary.as_text(v,False,10) for v in o],
              'net',env.ordinary.as_text(net,False,12),flush=True)
