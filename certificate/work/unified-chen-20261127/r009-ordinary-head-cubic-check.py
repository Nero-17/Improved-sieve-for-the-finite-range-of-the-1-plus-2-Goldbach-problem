"""Exact rational checks of the three-cell Hermite comparison."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt

@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q
    def __add__(self, other):
        return Interval(self.lo+other.lo,self.hi+other.hi)
    def __neg__(self):
        return Interval(-self.hi,-self.lo)
    def __sub__(self, other):
        return self+(-other)
    def __rmul__(self, x):
        a,b=x*self.lo,x*self.hi
        return Interval(min(a,b),max(a,b))

def exact(x):return Interval(Q(x),Q(x))

amplitude=Interval(Q('3.562144835'),Q('3.562144837'))
degree=22
coef=[[Q(1)]+[Q(0)]*degree]
for j in range(1,6):
    c=1-Q(2,j)
    cosines=[Q(1),c]
    for n in range(2,degree+1):
        cosines.append(2*c*cosines[-1]-cosines[-2])
    coef.append([Q(0)]+[
        2*sum((coef[j-1][k]*(1-cosines[n-k]) for k in range(j-1,n)),Q(0))/n
        for n in range(1,degree+1)])

@cache
def g(s,p):
    a=Q(1-p); b=Q(1-p)
    for j in range(2-p,6,2):
        v=max(Q(0),s-j-1)
        if not v:continue
        scale=10**16
        root=Q(isqrt(((1+v)*scale*scale).__floor__()),scale)
        wl=(root-1)/(root+1); root+=Q(1,scale)
        wh=(root-1)/(root+1)
        lv=Q(0); uv=Q(0)
        for c in reversed(coef[j]):lv=c+wl*lv;uv=c+wh*uv
        a+=lv
        b+=uv+4**j*wh**(degree+1)/(1-wh)
    val=Interval(amplitude.lo*a/s,amplitude.hi*b/s)-exact(1)
    if p:val=-val
    scale=10**12
    return Interval(Q((val.lo*scale).__floor__(),scale),
                    Q((val.hi*scale).__ceil__(),scale))

@cache
def deriv(s,p,n,left=False):
    if n==0:return g(s,p)
    if p==0 and (s<3 or s==3 and left):
        return (Q(factorial(n))/s**(n+1))*amplitude
    if p==1 and (s<2 or s==2 and left):return exact(0)
    return (1/s)*(n*deriv(s,p,n-1,left)+deriv(s-1,1-p,n-1,left))

def minimum(q):
    scale=10**12
    a,b,c,d=[Q((x.lo*scale).__floor__(),scale) for x in q]
    def at(t):return a+t*(b+t*(c+t*d))
    out=min(at(0),at(1))
    disc=c*c-3*b*d
    if disc<=0:return out
    if not d:
        if c and 0 < -b/(2*c) < 1:return min(out,at(-b/(2*c)))
        return out
    den=10**19
    root=Q(isqrt((disc*den*den).__floor__()),den)
    slope=abs(b)+2*abs(c)+3*abs(d)
    for sign in (-1,1):
        t=(-c+sign*root)/(3*d)
        err=1/(3*abs(d)*den)
        if t+err>=0 and t-err<=1:
            out=min(out,at(max(0,min(1,t)))-slope*err)
    return out

def cubic(u,v,p,penalty):
    w=v-u
    hu=deriv(u,p,1)
    hv=deriv(v,p,1,True)
    du=g(u,p)-g(v,p)
    G=[g(v,p),w*hv,3*du-w*(hu+2*hv),w*(hu+hv)-2*du]
    H=[hv,w*deriv(v,p,2,True),(w*w/2)*deriv(v,p,3,True)]
    H.append(hu-sum(H,exact(0)))
    poly=[x-Q('.36')*y for x,y in zip(G,H)]
    poly[0]+=exact(Q('.000014')-penalty(v))
    poly[1]-=exact(penalty(u)-penalty(v))
    return minimum(poly)

if __name__=='__main__':
    for p in (0,1):
        knots=[Q(x) for x in ('2','3','4','4.5','5','5.5','6','7')][1-p:]
        end=Q('4.515625') if p==0 else Q('3.8125')
        rate=Q('.00262') if p==0 else Q('.045')
        vals=[min(cubic(u,v,p,lambda x:0*x),cubic(u,v,p,lambda x:rate*(end-x)))
              for u,v in zip(knots,knots[1:])]
        print(('upper','lower')[p],*[round(float(z)*1e6,6) for z in vals])
        assert min(vals) > Q('0.0000008')
        assert (Q('.36')*deriv(Q(7),p,1)).hi<Q('.00000572')
    # The head bound is identical. Compare the printed ordinary and switched chords.
    for left, ordinary, switched in (
        (108,('.20123515','.20055646'),('.201014558721','.199804924600')),
        (120,('.20073201','.20035413'),('.199804924600','.198702421208')),
        (140,('.20215111','.20225226'),('.198702421208','.198152481319')),
        (155,('.19971352','.19971352'),('.198152481319','.198152481319')),
    ):
        gap=min(Q(x)-Q(y) for x,y in zip(ordinary,switched))
        assert gap > Q('.00022059')
        print('net from',left, float(gap))

