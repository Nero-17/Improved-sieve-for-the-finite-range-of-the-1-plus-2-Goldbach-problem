"""Uniform label and square bounds using only their support endpoints."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module

p=import_module('fewer-high-square-probe')
B,I=p.B,p.I
a=I(Q(3,32))

@cache
def labels(l,h):
    left,right=(a*l).exp(),(a*h).exp()
    atoms=p.primes(int(right.hi))
    product=B(1)
    peak=I(Q(7397,9987)); minimum=B(1)
    for n in atoms:
        if n==2:continue
        if n>=13:peak=p.mx(peak,product*B(n).log())
        product*=1-1/B(n-1)
        if n<left.lo:minimum=product*a*l
        else:minimum=p.mn(minimum,product*B(n).log())
    keep=p.mn(B(1),minimum/peak)
    return p.lo(minimum),p.lo(keep)

@cache
def square(l,h,x=Q(21,80),y=Q(65,192)):
    Y,k=labels(l,h)
    k=B('3.562144835')*Y/(B(3)/8)
    radius=lambda L,x:B('1.46')*((B('.25')-I(x)/2)*L-B(L).log()/2).exp()
    low,high=radius(l,y),radius(h,x)
    terms=p.divisors(int(high.hi),int(high.hi))
    count=0; mass=B(0); minval=B(10)
    for j,(left,u) in enumerate(terms):
        count+=1;mass+=1/B(u)
        right=B(terms[j+1][0]) if j+1<len(terms) else high
        if right.hi<low.lo:continue
        for v in (p.mx(B(left),low),right):
            test=k*(mass-count/v)-2*v.log()
            minval=p.mn(minval,test)
    logz=a*l
    W=p.mx(B(0),((B('.25')-I(x)/2)-a)*h+B('1.46').log()-B(h).log()/2)
    assert W.hi<B(7).log().lo
    loss=(W-1+(-W).exp())/logz+2*(-logz/2).exp()/logz*(1-(-W).exp())+1/(logz.exp()-2)
    c0=2*B('1.46').log()+minval-k*loss
    assert B(l).log().lo>1+c0.hi
    return B('.5')+(c0-B(l).log())/l

if __name__=='__main__':
    for l,h in ((90,92),(90,94),(90,96),(92,96),(94,98),(96,102)):
        print(l,h,'Y and k',*[float(t.lo) for t in labels(l,h)],'effective',square(l,h).lo,flush=True)
