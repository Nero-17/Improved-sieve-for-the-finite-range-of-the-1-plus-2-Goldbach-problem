"""Replace the four remote counts in the relaxed moment proof by published bounds."""
from fractions import Fraction as Q
from importlib import import_module
from unittest.mock import patch

audit = import_module('r009-low-coarse-pairs-audit')
source = audit.source
I, log = source.I, source.log


def count_limits(t):
    assert 599 <= t <= 10009
    x = I(t)
    ell = log(t)
    low = x*(1+I(1)/ell)/ell
    if t >= 5393:
        low = x/(ell-1)
    high = x*(1+I(Q('1.2762'))/ell)/ell
    return -(-source.m.lower(low)//1), source.m.upper(high)//1


def published(c,t,mode):
    one,two = audit.reciprocal_chord(c,t)
    lo = (one+two).lower()
    hi = (one+two*(1+Q(1,c))).upper()
    base_count = len(source.local_odds(c))+1
    nlo,nhi = (n-base_count for n in count_limits(t))
    ell,right = log(c),log(t)
    short_theta = sum((log(p) for p in (2,*source.local_odds(941))),I(0))
    assert len(source.local_odds(941)) + 1 == 160 and short_theta.hi < I(902).lo
    theta_cap = I(min(t, source.m.upper(I(902)+(nhi+base_count-160)*right)))
    sumlog = theta_cap-sum((log(p) for p in (2,*source.local_odds(c))),I(0))
    squared=(ell+right)*sumlog-nlo*ell*right
    marks = [(I(nhi),sumlog,squared)]
    y = one.upper()/nhi
    lv = -source.log_interval(y)
    common = nhi*source.m.root(2*y)
    marks.append((common,common*lv,common*lv*lv))
    jets = [(v,tuple(x/2 for x in source.m.times(v,v))) for v in marks]
    return None,lo,hi,two.lower(),one,two,jets


def run():
    rows=import_module('r009-low-smooth-count').rows
    with patch.object(source,'estimates',published):
        for ll,rr,z,b,c,h,t,middle in rows:
            l,r,Z,beta=map(Q,(ll,rr,z,b))
            oo=source.ordinary(l,r,Z,beta,c)
            ss=source.mixed_switch(l,r,Z,beta,c,h,(t,),'brief',middle)
            charge=Q(source.sq.price(ll,Z,beta).hi)
            net=source.outer.mixed(l,r,tuple(map(source.m.lower,oo)),ss,charge)
            assert net.lo > I('.00008766').hi
            print(ll,rr,count_limits(t),source.as_text(net,False,12),flush=True)


if __name__=='__main__':
    run()
