"""Independent jump-by-jump audit of the physical square, with a fixed-cutoff alternative."""
from functools import cache
from importlib import import_module
from math import isqrt

arithmetic = import_module('r005-center-ramp-check')
B, smaller, larger = arithmetic.Bound, arithmetic.smaller, arithmetic.larger
a, d, b = B(3)/32, B(21)/80, B(65)/192


def integer(x):
    assert int(x.lo) == int(x.hi)
    return int(x.lo)


@cache
def ln(n):
    return B(n).log()


def radius(L, x):
    return B('1.46')*(((B(1)/4-x/2)*L)-ln(L)/2).exp()


def factor_table(cap):
    # Least prime divisor, then the coefficient from that of the proper quotient.
    least = list(range(cap+1))
    for p in range(2,isqrt(cap)+1):
        if least[p] == p:
            for n in range(p*p,cap+1,p):
                if least[n] == n:
                    least[n] = p
    weights, greatest = [0]*(cap+1), [0]*(cap+1)
    weights[1] = 1
    for n in range(2,cap+1):
        p = least[n]
        m = n//p
        greatest[n] = max(p,greatest[m])
        if p>5 and m%p:
            weights[n] = (p-2)*weights[m]
    return [n for n in range(2,cap+1) if n==least[n]],weights,greatest


def jump_products(primes,l,h):
    first, last = (l*a).exp(), (h*a).exp()
    low, high = integer(first),integer(last)
    v = B(1)
    # Potential right endpoint for the label lower bound is a pre-prime limit.
    maximum = B(7397)/9987
    peak_at = 'head ratio'
    for p in (p for p in primes if 2<p<=low):
        if p>=13 and (v*ln(p)).hi > maximum.hi:
            maximum,peak_at = v*ln(p),p
        v *= B(p-2)/(p-1)
    minimum, trough_at = l*a*v, l
    for p in (p for p in primes if low<p<=high):
        trial = v*ln(p)
        if trial.hi>maximum.hi:
            maximum,peak_at = trial,p
        v *= B(p-2)/(p-1)
        trial = v*ln(p)
        if trial.lo<minimum.lo:
            minimum,trough_at = trial,p
    k = smaller(B(1),minimum/maximum)
    return B(minimum.lo),B(k.lo),trough_at,peak_at,maximum


def support_extrema(weights,greatest,zlimit,low,high,k):
    cap = integer(high)
    # Partition by squarefree jumps of the truncated support. Include the
    # pre-jump and post-jump one-sided values, even at integer arguments.
    left = low
    count, sum_u, mass = 0,0,B(0)
    best, max_absorption = B(100), B(0)
    witness = None
    jumps = 0
    def interval(x,y):
        nonlocal best,max_absorption,witness
        for radius_here in (x,y):
            logarithm = ln(int(radius_here.lo)) if radius_here.hi==int(radius_here.lo) else radius_here.log()
            value = k*(mass-count/radius_here)-2*logarithm
            if value.lo < best.lo:
                best,witness = value, (str(radius_here.lo)[:15],count)
            max_absorption = larger(max_absorption,(count-sum_u/radius_here)/radius_here)
        vertex = 2*B(sum_u)/count
        if vertex.hi>=x.lo and vertex.lo<=y.hi:
            max_absorption = larger(max_absorption,B(count*count)/(4*sum_u))
    for n in range(1,cap+1):
        u = weights[n]
        if not u or greatest[n]>zlimit:
            continue
        if n>integer(low):
            interval(left,B(n))
            left = B(n)
            jumps+=1
        mass += 1/B(u)
        count += 1
        sum_u += u
    interval(left,high)
    return best,max_absorption,jumps,witness


def row(primes,weights,greatest,l,h,target):
    low,high = radius(l,b),radius(h,d)
    z = (l*a).exp()
    if l<96:
        Y,k,trough_at,peak_at,_ = jump_products(primes,l,h)
        print('label', l,h,'Y',Y.lo,'k',k.lo,'Y minimum at',trough_at,'peak at',peak_at)
    else:
        Y = B('.741')*(-2*(-a*l/2).exp()/(a*l)).exp()
    factor = B('3.562144835')*Y/(B(3)/8)
    def level(minval,loss):
        intercept = 2*B('1.46').log()+minval-factor*loss
        assert ln(l).lo > 1+intercept.hi
        return B(1)/2+(intercept-ln(l))/l
    print('support: z_l, z_h, radius endpoints',integer(z),integer((a*h).exp()),integer(low),integer(high))
    minval,amount,count,where = support_extrema(weights,greatest,integer(high),low,high,factor)
    w = B(h)/40+B('1.46').log()-ln(h)/2
    assert 0<w.lo<w.hi<ln(7).lo
    loss = (w-1+(-w).exp())/(a*l)+2*(-a*l/2).exp()/(a*l)*(1-(-w).exp())+1/(z-2)
    result = level(minval,loss)
    print('untruncated',count,where,'W, loss, minimum, level',w.hi,loss.hi,minval.lo,result.lo)
    print('unrestricted M/R, absorption',amount.hi,(24*B('1.46')*B('1.46')*(B(25)/193)*amount).hi)
    assert result.lo>B(target).hi
    assert (24*B('1.46')*B('1.46')*(B(25)/193)*amount).hi<1
    fixed,count_m,jumps,where = support_extrema(weights,greatest,integer(z),low,high,factor)
    result = level(fixed, B(0))
    print('fixed cutoff',jumps,where,'minimum, level, max M/R',fixed.lo,result.lo,count_m.hi,flush=True)
    return result,jumps


if __name__=='__main__':
    # Late rows are independently rechecked by rational physical support alone.
    data = factor_table(max(integer(radius(108,d)),integer((108*a).exp())))
    for l,h,s in ((90,92,'.48667478'),(92,96,'.48644260'),(96,102,'.48533'),(102,108,'.48535')):
        row(*data,l,h,s)
