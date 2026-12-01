"""Check the shifted weights and pair derivatives independently against every prime."""
from fractions import Fraction as Q
from importlib import import_module
from math import isqrt

source=import_module('r009-low-coarse-pairs')
I,log,logi=source.I,source.log,source.log_interval
root=source.m.root


def counts(x):
    ps=[i for i in range(2,x+1) if all(i%j for j in range(2,isqrt(i)+1))]
    assert source.moment(x,0)==sum(p>7 for p in ps)
    return ps


def exact(left,right):
    ps=[p for p in counts(right) if p>left]
    raw=[sum((Q(1,p**j) for p in ps),Q(0)) for j in (1,2)]
    before=source.estimates(left,right,'brief')
    assert len(ps)==before[0]
    for q,interp in zip(raw,before[4:6]):
        assert interp.lo<=I(q).lo<=I(q).hi<=interp.hi
    for weighted,(upper,pair) in enumerate(before[-1]):
        values=[Q(p-2,p-1)*(root(Q(2*p-3,p*(p-2))) if weighted else I(1)) for p in ps]
        one=[I(0)]*3
        two=[I(0)]*3
        for p,t in zip(ps,values):
            lp=log(p)
            v=(t,t*lp,t*lp*lp)
            product=(one[0]*v[0],one[0]*v[1]+one[1]*v[0],
                     one[0]*v[2]+2*one[1]*v[1]+one[2]*v[0])
            one=[a+b for a,b in zip(one,v)]
            two=[a+b for a,b in zip(two,product)]
        assert all(v.hi<I(u).lo for v,u in zip(one,upper))
        assert all(v.hi<I(u).lo for v,u in zip(two,pair))


def reciprocal_chord(C,T,brief=True):
    one,_=old_harmonic(C,T,True)
    D=I(Q(1,2)+sum(Q(1,p) for p in source.local_odds(C)))-logi(log(C))-source.Interval(I('.261497210').lo,I('.261497213').hi)
    w=Q(1,C)-Q(1,T)
    lower=w*(I(1)/log(C)+I(1)/log(T))/2-D/C
    upper=I(w)/log(Q(2*C*T,C+T))+I(2)/(T*root(T)*log(T))-D/C+I(4)/(3*C*root(C)*log(C))
    return one,source.Interval(lower.lo,upper.hi)


old_harmonic,old_estimates=source.analytic_moments,source.estimates


def no_diagonal(*args):
    n,gl,gu,sqlo,one,two,jets=old_estimates(*args)
    simple=[]
    for upper,_ in jets:
        jet=source.m.times(upper,upper)
        simple.append((upper,tuple(t/2 for t in jet)))
    return n,gl,gu,sqlo,one,two,simple


def relaxed(C,T,mode):
    n,gl,gu,sqlo,one,two,jets=old_estimates(C,T,mode)
    ell,high=log(C),log(T)
    sumlog=I(T)-sum((log(p) for p in (2,*source.local_odds(C))),I(0))
    t=one.upper()/n
    y=-logi(t)
    common=n*root(2*t)
    marks=[(I(n),sumlog,(ell+high)*sumlog-n*ell*high),(common,common*y,common*y*y)]
    upper=[(v,tuple(x/2 for x in source.m.times(v,v))) for v in marks]
    return n,gl,gu,sqlo,one,two,upper


def verify():
    all_rows=((52,60,'5.19','.35',179,17,1097,0),(60,68,'5.89','.3525',359,29,2903,0),
              (68,73,'6.5','.3525',661,37,6007,0),(73,80,'6.85','.3475',941,13,10009,113))
    for _,_,_,_,C,_,T,_ in all_rows:
        exact(C,T)
        print('prime counts',C,len(counts(C)),T,len(counts(T)),flush=True)
    for kind in ('published','concave-no-diagonal','relaxed'):
        if kind!='published':
            source.analytic_moments=reciprocal_chord
            source.estimates=no_diagonal if kind=='concave-no-diagonal' else relaxed
        for ll,rr,z,b,C,H,T,middle in all_rows:
            l,r,Z,beta=map(Q,(ll,rr,z,b))
            ordinary=source.ordinary(l,r,Z,beta,C)
            switched=source.mixed_switch(l,r,Z,beta,C,H,(T,),'brief',middle)
            fixed=Q(source.sq.price(ll,Z,beta).hi)
            net=source.outer.mixed(l,r,tuple(map(source.m.lower,ordinary)),switched,fixed)
            print(kind,ll,'switch',*[source.as_text(v,True,12) for v in switched],'net',source.as_text(net,False,12),flush=True)
            assert net.lo>I('.0000437').hi


if __name__=='__main__':
    verify()
