"""Explore grouped harmonic and conductor prices for the low ordinary sieve."""
from fractions import Fraction as Q
from importlib import import_module
from math import exp, log

env=import_module("r009-low-window-envelope")
env.initialize()
ordinary, both, m=env.ordinary,env.both,env.m


def shape_table(l,r,z,beta,cap):
    if l<60:
        factor=Q(5,8) if cap==83 else 1
        gates=[factor*v for v in [8*cap,*[cap*cap*6**i for i in range(4)]]]
        values=[]
        for h,t in ordinary.z.old.bands:
            head=max(p for p in ordinary.small if p*p<=h*h*cap)
            end=max(p for p in ordinary.small if p<=t*cap)
            mean,a,c=both.abc(head,end,end,(2,))
            values.append((m.upper(mean),a,c))
        return Q(9,20), gates, values
    if l==80:
        rows=env.last_template()
        speed,gates,_,values=env.envelope(rows,env.tail_prices(rows),l,r,beta,cap,True)
        return speed,gates,values
    speed,gates,_,values=env.menu(l,r,z,beta,cap)
    return speed,gates,values


def check(l,r,z,beta,cap):
    speed,gates,values=shape_table(l,r,z,beta,cap)
    d=float(speed*(r-l)); p,a,c=(list(map(float,col)) for col in zip(*values))
    a=[max(a[i:]) for i in range(len(a))]
    c=[max(c[i:]) for i in range(len(c))]
    v=float(m.lower(ordinary.volume(cap)))
    for groups in (1,2,3):
        sets=[list(range(len(gates)*k//groups,len(gates)*(k+1)//groups)) for k in range(groups)]
        ph=0;ps=0;rad=0;far=0; errors=[]
        for ss in sets:
            h=[log(gates[j]) for j in ss]
            dp=[p[j+1]-p[j] for j in ss]
            total=sum(dp)
            assert total>0
            hm=exp(sum(x*log(t) for x,t in zip(dp,h))/total)
            ph+=sum(x*log(1+d/t) for x,t in zip(dp,h))-total*log(1+d/hm)
            for anchor in (0,1/max(h)):
                one=sum(x*(1/t-anchor) for x,t in zip(dp,h))
                two=sum(x*(1/t-anchor)**2 for x,t in zip(dp,h))
                lower=total*log(1+d*anchor)
                if two: lower+=(one*one/two)*log(1+d/(1+d*anchor)*two/one)
                loss=sum(x*log(1+d/t) for x,t in zip(dp,h))-lower
                if anchor: far+=loss
                else: rad+=loss
            w=[float(gates[j])*(c[j]-c[j+1]) for j in ss]
            w0,w1,w2=(sum(x/t**i for x,t in zip(w,h)) for i in (0,1,2))
            if w0:
                est=w1/(1+d*w1/w0)+1.5*w2/(1+d*w2/w1)**2
                real=sum(x*(1/(t+d)+1.5/(t+d)**2) for x,t in zip(w,h))
                ps+=est-real
            errors.append(hm)
        ph/=2*v
        ps*=3*50/193*exp(d-float(r)/2)/v
        print(float(l),groups,"right losses",*(format(x,".8f") for x in [ph,ps,rad/(2*v),far/(2*v)]))


if __name__=="__main__":
    cases=[("42.83",52,"4.45",".35",83),(52,60,"5.19",".35",179),(60,68,"5.89",".3525",359),
           (68,73,"6.5",".3525",661),(73,80,"6.85",".3475",941),(80,90,8,Q(65,192),2971)]
    for l,r,z,beta,c in cases:
        check(Q(l),Q(r),Q(z),Q(beta),c)
