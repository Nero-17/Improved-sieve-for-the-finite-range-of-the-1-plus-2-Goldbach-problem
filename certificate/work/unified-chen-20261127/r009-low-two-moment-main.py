"""Signed ordinary coefficients from a quadratic logarithm and a bounded tail."""
from argparse import ArgumentParser
from bisect import bisect_right
from contextlib import ExitStack, contextmanager
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb
from unittest.mock import patch

environment = import_module('r009-low-window-envelope')
paper, both, sieve, I = environment.ordinary, environment.both, environment.m, environment.I
Interval = paper.Interval
DEFAULT_CUTS = (11,19,37,179)
PHYSICAL_BLOCKS = set()
PHYSICAL_ROWS = set()


def bounds(left, right):
    return Interval(I(left).lo, I(right).hi)


@cache
def small_prefix(k):
    if k == 0:
        return Q(0),Q(0),Q(0),1,Q(1)
    first,second,tail,primorial,volume = small_prefix(k-1)
    p = paper.small[k-1]
    g=Q(1,p-1)
    return first+g,second+g*g,tail+g-Q(1,p),primorial*p,volume*(1-g)


@cache
def weighted_prefix(k):
    if not k:
        return I(0)
    p=paper.small[k-1]
    return weighted_prefix(k-1)+(1-Q(1,p-1))*both.log(p)


@cache
def moments(lo, hi):
    """Only the first two g sums, reconstructed from the printed physical prefixes."""
    lower, upper = bisect_right(paper.small,lo),bisect_right(paper.small,hi)
    below, above = small_prefix(lower),small_prefix(upper)
    first, second = I(above[0]-below[0]),I(above[1]-below[1])
    n = upper-lower
    left = max(lo, 179)
    if hi > left:
        n += sieve.rank(hi)-sieve.rank(left)
        p1, p2 = [paper.paper_prefix(hi, j)-paper.paper_prefix(left,j) for j in (1,2)]
        a, h = Q(1, hi-1), Q(1, left)
        first += bounds(sieve.lower(p1+(1+a)*p2), sieve.upper(p1+(1+h)*p2))
        second += bounds(sieve.lower((1+a)**2*p2), sieve.upper((1+h)**2*p2))
    return n, first, second


@cache
def scalar(lo,hi):
    _, first, second = moments(lo,hi)
    x,y = bisect_right(paper.small,lo),bisect_right(paper.small,hi)
    small = small_prefix(y)[2]-small_prefix(x)[2]
    low, high = small,small
    x=max(lo,179)
    if x<hi:
        _,_,sq=moments(x,hi)
        low+=sieve.lower(sq)-sieve.upper(sq)/x
        high+=sieve.upper(sq)
    return (sieve.lower(first),sieve.upper(first),sieve.lower(second),sieve.upper(second),low,high)


@cache
def volume(cap):
    value=small_prefix(bisect_right(paper.small,cap))[4]
    if cap<=179:
        return I(value)
    _,first,second=moments(179,cap)
    error=sieve.upper(second)/(3*178)
    exponent=-first-second/2-bounds(0,error)
    return value*Interval(both.exp(sieve.lower(exponent)).lo,both.exp(sieve.upper(exponent)).hi)


@cache
def upper_logsum(lo,hi):
    n=sieve.rank(hi)-sieve.rank(lo)
    if n<2:
        return n*both.log(hi)
    p1,p2=[paper.paper_prefix(hi,j)-paper.paper_prefix(lo,j) for j in (1,2)]
    start=lo+1
    width=1-Q(start,hi)
    return (n*both.log(start)+n-start*p1+
            (both.log(Q(hi,start))-width)/width**2*(n-2*start*p1+start**2*p2))


@cache
def tagged_sum(lo,hi,plain_tags):
    x,y=bisect_right(paper.small,lo),bisect_right(paper.small,hi)
    if plain_tags:
        tags=both.log(Q(small_prefix(y)[3],small_prefix(x)[3]))
    else:
        tags=weighted_prefix(y)-weighted_prefix(x)
    x=max(lo,179)
    if hi>x:
        knots=(x,661,hi) if x<661<hi else (x,hi)
        tags+=sum((upper_logsum(a,b) for a,b in zip(knots,knots[1:])),I(0))
        if not plain_tags:
            tags-=moments(x,hi)[1]*both.log(x+1)
    if plain_tags:
        knots=sorted({lo,hi,*(x for x in DEFAULT_CUTS if lo<x<hi)})
        for x,y in zip(knots,knots[1:]):
            n,mu,nu=moments(x,y)
            if n:
                u=Q(1,paper.small[bisect_right(paper.small,x)]-1) if x<179 else Q(1,x)
                tags-=sieve.lower(mu)*both.log(sieve.lower(mu)/sieve.upper(nu))+sieve.lower(nu)/(1+u)
    return tags


@cache
def maclaurin(lo,hi,degree,weighted,k,plain_tags=False):
    assert not weighted and k in (1,2)
    PHYSICAL_BLOCKS.add((lo,hi,degree))
    n, first,_=moments(lo,hi)
    if not n:
        return [sieve.unit]+[sieve.zero]*degree
    tags=tagged_sum(lo,hi,plain_tags)
    mean=1-k*sieve.lower(first)/n
    assert 0<=mean<=1 and sieve.lower(tags)>0
    output=[sieve.unit]
    for j in range(1,degree+1):
        if j>n:
            output.append(sieve.zero)
        else:
            mass=comb(n,j)*mean**j
            mark=comb(n,j)*Q(j,n)*mean**(j-1)*tags
            output.append((I(mass),mark,I(0)))
    return output


def capped_refund(head,cap,absolute,marked):
    """Deduction from the root mark, using the same two initial suffix bounds."""
    theta=both.log(small_prefix(bisect_right(paper.small,cap))[3])
    if cap>179:
        knots=(179,661,cap) if cap>661 and cap==2971 else (179,cap)
        for lo,hi in zip(knots,knots[1:]):
            n=sieve.rank(hi)-sieve.rank(lo)
            if n:
                maximum=sieve.upper(paper.paper_prefix(hi,1)-paper.paper_prefix(lo,1))
                theta+=n*both.log(Q(n)/maximum)
    boundary=sieve.lower((absolute*theta+marked*sieve.rank(cap))/2)
    root_mark=both.abc(head,cap,cap,(5,))[2]
    return min(boundary,root_mark)


@cache
def local_poly(lo, hi, degree, mode):
    n, first, second = moments(lo, hi)
    top = min(degree, n)
    quadratic = [I(1)]
    for j in range(1,top+1):
        x = first*quadratic[j-1]
        if j >= 2:
            x -= second*quadratic[j-2]
        quadratic.append(x/j)
    if top < 3:
        return tuple(quadratic+[I(0)]*(degree-top))
    primes = paper.small
    a = Q(1, (primes[bisect_right(primes,hi)-1] if hi <= 179 else hi)-1)
    u = Q(1, primes[bisect_right(primes,lo)]-1) if lo < 179 else Q(1, lo)
    low3 = sieve.lower(second*second/first)
    high3 = sieve.upper(u*second)
    if mode=='tight':
        below, above = first-n*a, n*u-first
        if sieve.lower(below)>0:
            x=(second-a*first).positive()
            low3=max(low3,sieve.lower(a*second+x*x/below))
        if sieve.lower(above)>0:
            x=(u*first-second).positive()
            high3=min(high3,sieve.upper(u*second-x*x/above))
    if mode=='secant':
        mean = second/first
        high3 = sieve.upper((u+a)*second-u*a*first)
    third=bounds(low3, high3)
    log_tail=[I(0)]*3
    for j in range(3,top+1):
        if mode=='secant':
            term = bounds(sieve.lower(first)*sieve.lower(mean)**(j-1),
                          sieve.upper(((u*first-second)*a**(j-1)
                                        +(second-a*first)*u**(j-1))/(u-a)))/j
        else:term=bounds(low3*a**(j-3),high3*u**(j-3))/j
        log_tail.append(term if j%2 else -term)
    correction=log_tail.copy()
    if top>=6:
        correction[6]+=third*third/18
    if top>=7:
        correction[7]+=log_tail[3]*log_tail[4]
    assert top<=7
    out=[(quadratic[j]+sum((quadratic[j-k]*correction[k] for k in range(3,j+1)),I(0))).positive()
         for j in range(top+1)]
    return tuple(out+[I(0)]*(degree-top))


def all_coefficients(cuts, mode):
    @cache
    def signed(lo, hi, J):
        knots=sorted({lo,hi,*(k for k in cuts if lo<k<hi)})
        out=[I(1)]+[I(0)]*J
        for a,b in zip(knots,knots[1:]):
            segment=local_poly(a,b,J,mode)
            out=[sum((out[j-i]*segment[i] for i in range(j+1)),I(0)) for j in range(J+1)]
        return out
    return signed


@contextmanager
def pricing(cuts=DEFAULT_CUTS, mode='secant',plain_tags=False):
    """Install pure two-moment prices for every ordinary block, including degree five."""
    ordinary_abc=both.abc.__wrapped__
    ranks={n+len(paper.small):p for p,(n,_,_) in paper.paper_moments.items()}
    def prime_at(k):
        return paper.small[k-1] if k<=len(paper.small) else ranks[k]
    def head_volume(cap,endpoint):
        if cap<=179:
            return small_prefix(bisect_right(paper.small,cap))[4]
        return endpoint(volume(cap))
    @cache
    def abc(h,i,j,d):
        PHYSICAL_ROWS.add((h,i,j,d))
        return ordinary_abc(h,i,j,d)
    with ExitStack() as active:
        active.enter_context(patch.object(environment,'initialize',lambda: None))
        active.enter_context(patch.object(paper,'moment',paper.paper_prefix))
        active.enter_context(patch.object(sieve,'small',paper.small))
        active.enter_context(patch.object(sieve,'rank',paper.ranks))
        active.enter_context(patch.object(sieve,'prime_at',prime_at))
        active.enter_context(patch.object(sieve,'signed',all_coefficients(cuts,mode)))
        active.enter_context(patch.object(sieve,'marked',lambda *args:maclaurin(*args,plain_tags=plain_tags)))
        active.enter_context(patch.object(sieve,'scalar',scalar))
        active.enter_context(patch.object(paper,'volume',volume))
        active.enter_context(patch.object(sieve,'volume',lambda cap:head_volume(cap,sieve.lower)))
        active.enter_context(patch.object(sieve,'volume_upper',lambda cap:head_volume(cap,sieve.upper)))
        active.enter_context(patch.object(both,'abc',abc))
        yield environment


if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('--cuts',default=','.join(map(str,DEFAULT_CUTS)))
    args.add_argument('--mode',choices=['tight','simple','secant'],default='secant')
    args.add_argument('--plain-tags',action='store_true')
    options=args.parse_args()
    cuts=tuple(int(k) for k in options.cuts.split(',') if k)
    print('physical cuts',cuts,'logarithm bound',options.mode,flush=True)
    with pricing(cuts,options.mode,options.plain_tags):
        study=import_module('r009-low-maclaurin-all')
        for row in study.first_params:
            ends,net=study.early(row,True)
            print(row[0],*[paper.as_text(x,False,12) for x in (*ends,net)],flush=True)
        for row in environment.middle_ranges:
            ends,net=study.middle(row,True)
            print(row[0],*[paper.as_text(x,False,12) for x in (*ends,net)],flush=True)
        environment.last(environment.last_template(),True)
