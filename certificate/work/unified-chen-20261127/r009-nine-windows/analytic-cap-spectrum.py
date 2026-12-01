"""Analytic upper character prices above 2971, without prime counts or moments there."""
from contextlib import contextmanager
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb,factorial
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
low=import_module('r009-low-two-moment-main')
m,both,paper=low.sieve,low.both,low.paper
from bounds import I,log,log_interval,exp
lo,hi=m.lower,m.upper

@cache
def rank_bounds(x):
    if x<=2971:
        return m.rank(x),m.rank(x)
    v=log(x)
    li=I(".5772156649015328606")+log_interval(v)
    term=I(1)
    for k in range(1,72):
        term=term*v/k
        li+=term/k
    err=m.root(x)/v*(Q("1.95")+I("3.9")/v+I("19.5")/(v*v))
    return (lo(li-err)).__ceil__()-1,(hi(li+Q("1e-17"))).__floor__()-1

@cache
def large_mass(x):
    # Sum g over (2971,x] using the absolute Mertens difference at x.
    p1=paper.paper_prefix(2971,1)+Q(1,2)
    v=log(x)
    base=log_interval(v)+Q(".26149721")-p1
    delta=I(2)/(m.root(x)*v)
    return lo(base),hi(base+Q(".000000003")+delta+I("1.52")/(2971*log(2971)))

@cache
def theta_lower(cap):
    if cap>=1423:
        return lo(cap-Q("1.95")*m.root(cap)-log(2))
    n0=low.small_prefix(min(len(paper.small),m.rank(cap)))[3]
    answer=log(n0)
    if cap>179:
        n=m.rank(cap)-m.rank(179)
        maxrec=hi(paper.paper_prefix(cap,1)-paper.paper_prefix(179,1))
        answer+=n*log(Q(n)/maxrec)
    return lo(answer)

def spec_kernel(small_marked):
    @cache
    def terms(left,right,degree,k):
        if right<=2971:
            gs=m.scalar(left,right)
            return small_marked(left,right,degree,False,k),gs[1]
        assert left<=2971
        small=m.scalar(left,2971)
        a,b=large_mass(right)
        mass_min,mass_max=small[0]+a,small[1]+b
        n=rank_bounds(right)[1]-m.rank(left)
        mean=1-k*mass_min/n
        # Last coordinate of the primewise marks has (1-g)log p <= log p.
        tags=right-Q(".05")*lo(m.root(right))-lo(log(2))-theta_lower(left)
        output=[m.unit]
        for j in range(1,degree+1):
            W=comb(n,j)*mean**j
            Y=comb(n,j)*Q(j,n)*mean**(j-1)*tags
            output.append((I(W),I(Y),I(0)))
        return output,mass_max

    @cache
    def spectrum(head,inner,outer,orders):
        cols=[]
        for k in (2,1):
            u,first=terms(head,inner,7,k)
            if inner==outer:
                w,second=[m.unit]+[m.zero]*7,0
            else:w,second=terms(inner,outer,7,k)
            cols.append((u,w))
        spec=m.zero
        for j,d in enumerate(orders):
            for i in range(d+1):
                f=m.times(cols[0][0][i],cols[0][1][j])
                excess=2*max(0,int(i<d)*first+int(j+1<len(orders) and i<=orders[j+1])*second-1)
                f=m.add(f,m.coeff(excess,m.times(cols[1][0][i],cols[1][1][j])))
                spec=m.add(spec,f)
        fac=2**m.rank(head)*m.volume(head)
        mass=fac*spec[0]
        mark=fac*spec[1]+mass*log(low.small_prefix(m.rank(head))[3])/2
        return hi(mass),hi(mark)
    return spectrum

@contextmanager
def prices():
    old=both.abc
    spectral=spec_kernel(m.marked)
    @cache
    def abc(h,i,t,d):
        M,A,C=old(h,i,t,d)
        if t<=2971:return M,A,C
        return M,*spectral(h,i,t,d)
    def rc(h,cap,A,C):
        bound=(A*theta_lower(cap)+C*rank_bounds(cap)[0])/2
        return min(bound,abc(h,cap,cap,(5,))[2])
    with patch.object(both,'abc',abc),patch.object(low,'capped_refund',rc):
        yield

if __name__=='__main__':
    if '--eight' not in sys.argv: sys.argv+=['--eight','--hermite','11,37,179','--no-spectral-refund']
    b=import_module('fixed-z-check')
    herm=import_module('r009-low-hermite-prices')
    original=herm.prices
    @contextmanager
    def outer(*args):
        with original(*args),prices():yield
    with patch.object(herm,'prices',outer):b.run()

