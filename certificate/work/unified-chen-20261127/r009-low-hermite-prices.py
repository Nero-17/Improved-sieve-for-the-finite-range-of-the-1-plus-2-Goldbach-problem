"""Two-node Hermite bounds from the count and two reciprocal-prime moments."""
from argparse import ArgumentParser
from bisect import bisect_right
from contextlib import ExitStack, contextmanager
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from unittest.mock import patch

direct = import_module('r009-low-support-direct')
review = import_module('r009-low-support-direct-review')
local, m = direct.local, direct.m
from bounds import I,log_interval,as_text


def power(x,j):
    result=I(1)
    for _ in range(j):
        result *= x
    return result


class Block:
    def __init__(self, lo, hi):
        self.n,self.mu,self.nu=local.moments(lo,hi)
        if not self.n: return
        primes=local.paper.small
        self.a=Q(1,(primes[bisect_right(primes,hi)-1] if hi<=179 else hi)-1)
        self.b=Q(1,primes[bisect_right(primes,lo)]-1) if lo<179 else Q(1,lo)

    def quadrature(self, fixed, f, fallback):
        if self.n==1: return f(self.mu)
        centered=self.mu-self.n*fixed
        if centered.lo<=0<=centered.hi:return fallback
        delta=self.nu-fixed*self.mu
        tangent=delta/centered if centered.lo>0 else -delta/(-centered)
        tangent=local.bounds(max(self.a,m.lower(tangent)),min(self.b,m.upper(tangent)))
        difference=tangent-fixed
        if difference.lo<=0<=difference.hi:return fallback
        count=centered/difference if difference.lo>0 else -centered/(-difference)
        return self.n*f(I(fixed))+count*(f(tangent)-f(I(fixed)))

    def powers(self, degree):
        if self.n==0:return [I(0)]*(degree+1)
        p=[I(self.n),self.mu,self.nu]
        for j in range(3,degree+1):
            f=lambda x:power(x,j)
            low=self.quadrature(self.a,f,self.nu*self.a**(j-2))
            high=self.quadrature(self.b,f,self.nu*self.b**(j-2))
            p.append(local.bounds(m.lower(low),m.upper(high)))
        return p[:degree+1]

    def log_mark(self):
        if self.n==0:return I(0)
        f=lambda x:(1-x)*log_interval(1+I(1)/x)
        return self.quadrature(self.a,f,self.n*f(I(self.a)))


@contextmanager
def prices(cuts, use_jets=True):
    @cache
    def pieces(lo,hi):
        knots=sorted({lo,hi,*(p for p in cuts if lo<p<hi)})
        return [Block(a,b) for a,b in zip(knots,knots[1:])]

    @cache
    def signed(lo,hi,degree):
        blocks=pieces(lo,hi)
        top=min(degree,sum(o.n for o in blocks))
        powers=[sum(s,I(0)) for s in zip(*(o.powers(top) for o in blocks))]
        coeff=[I(1)]
        for j in range(1,top+1):
            coeff.append((sum(((-1)**(i-1)*powers[i]*coeff[j-i]
                               for i in range(1,j+1)),I(0))/j).positive())
        return coeff+[I(0)]*(degree-top)

    def tags(lo,hi,plain_tags):
        return sum((item.log_mark() for item in pieces(lo,hi)),I(0))

    local.maclaurin.cache_clear()
    with ExitStack() as active:
        active.enter_context(local.pricing(plain_tags=True))
        active.enter_context(patch.object(m,'signed',signed))
        if use_jets:
            active.enter_context(patch.object(local,'tagged_sum',tags))
        yield


def run(cuts, use_jets=True):
    with prices(cuts,use_jets):
        result=[]
        for ix,(data,cost) in enumerate(zip(direct.grid.parameters,direct.grid.charges)):
            l,r,z,beta=map(Q,data[:4]);cap,head=data[4:]
            try:
                p,a,d,g,*_=review.line_gates(ix,l,r,beta,cap)
                ends,_=review.ordinary_end(l,r,beta,cap,head,p,a,d,g)
                net,where=review.continuous(ix,l,r,ends,cost)
                result.append((as_text(net,False,10),where))
            except AssertionError:
                result.append(('gate order or price failed',''))
        print(cuts, result,flush=True)


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('cuts',nargs='+')
    p.add_argument('--old-tags',action='store_true')
    opts=p.parse_args()
    for s in opts.cuts:
        run(tuple(int(k) for k in s.split(',') if k!='none'),not opts.old_tags)
