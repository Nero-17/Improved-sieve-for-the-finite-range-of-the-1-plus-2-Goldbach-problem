"""Forty-nine terminal primes and four cumulative prime ranges in the low branch."""
from fractions import Fraction as Q
from importlib import import_module
from math import isqrt, prod

source=import_module("r006-small")
old=source.old
I,up,log,exp=source.I,source.up,source.log,source.exp
def down(x): return Q(I(x).lo,old.SCALE)
def sqrt(x): return old.root(x)
def ln(x): return up(log(x))
def rho(x):return up(old.rho(x))
def root_up(x):return up(sqrt(x))
def root_lo(x):return down(sqrt(x))

def check(L):
    L=Q(L)
    three,norm=source.calculate(L,details=True)
    alpha=Q(".226875")
    F=down(Q(".8")*exp(alpha*L))
    head=(1,3,5,7,15,21,35,105)
    def M(r):
        return sum(three(alpha*L+ln(j*r)) for j in head)/8
    prime=[n for n in range(2,252) if all(n%j for j in range(2,isqrt(n)+1))]
    qlog=Q(".158")*L
    D=Q("1.78108")*qlog*(1+rho(qlog))
    def density(u,v):
        W=prod(Q(p-1,p) for p in prime if p<=min(u,19))
        y=F/v
        return (W+Q(".00136")+14*(1+ln(y)/2)/root_lo(y)+64/y)/2
    s,m0,W=Q(0),Q(0),Q(1)
    for r in prime:
        W*=Q(r-1,r)
        if r<11: continue
        ar=(1+Q(r-2)/root_lo(r))/(r-1)
        m0+=ar*(1+s)*density(r,r)*D*W*M(r)
        s+=ar
    def cpi(v):
        return min(Q("1.256"),1+Q("1.5")/down(log(v)))*v/down(log(v))
    rows=[]
    knots=[251,500,1000,2000,5000]
    i1=i2=Q(0)
    for l,v in zip(knots,knots[1:]):
        ll,lv=down(log(l)),down(log(v))
        # Trapezoids in sqrt(x) and log(x) for two positive convex integrands.
        h=lambda z:(1+Q("1.5")/z)/z
        i1+=(root_up(v)-root_lo(l))*(h(ll)+h(lv))/2
        i2+=ln(Q(v,l))*(h(ll)+h(lv))/2
        sv=(cpi(v)/root_lo(v)-54/root_up(251)+i1
            +Q(252,251)*(cpi(v)/v-Q(54,251)+i2))
        cum=sv*(1+s)+sv*sv/2
        odd=density(l,v)
        # Every nontrivial even-length f has at least two distinct prime divisors.
        harmonic=max(Q(0),ln(min(qlog,ln((F+1)/l))/ll)+2*rho(ll))
        even=min(odd,Q(v)/F+Q(8,77)*harmonic+4*Q("1.256")/(l*ll))
        V=Q(".56147")*(1+rho(ll))/ll
        cost=M(v)
        rows.append((cum,even*cost,odd*(D*V-1)*cost,l,v,odd*D*V*cost))
    def abel(rows,index):
        weights=[max(row[index] for row in rows[i:]) for i in range(len(rows))]
        return sum((wi-wj)*row[0] for wi,wj,row in zip(weights,weights[1:]+[Q(0)],rows))
    m1=abel(rows,1)
    m2=abel(rows,2)
    # Last group e>1 bound from the total capacity times the Euler tail.
    l,v=2000,5000
    ll,lv=down(log(l)),down(log(v))
    H=up(exp(Q(".460")*L/Q(".996")))
    sumr3=(cpi(v)/v**3-Q(1,l*l)/up(log(l))
           +Q(3,2)*Q("1.256")/ll*(Q(1,l*l)-Q(1,v*v)))
    cap=(H/F*Q("1.001")*Q("1.256")/(2*(1-Q(2,l))*ll)*sumr3)
    errors=64*Q(700**2,2)/F*D*Q(".56147")*(1+rho(ll))/ll
    capcost=(Q(".171025")*cap+errors)*M(v)
    m2=min(m2,abel(rows[:-1],2)+capcost)
    # Aggregate large-r real tail with wheel 210, then the one empty factor.
    anchors=Q(".065")*L*(Q(48,210)+Q(9)/F)*M(1)
    values=[up(norm*c) for c in (m0,m1,m2,anchors)]
    return values,sum(values),up(norm*(m0+abel(rows,5)+anchors))

if __name__=="__main__":
    for lo in (100,120,150,180):
        vals,upper,uniform=check(lo)
        print(lo,*[old.as_text(I(v),True,11) for v in vals+[upper,uniform]])
