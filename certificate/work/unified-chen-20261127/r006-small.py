"""Fixed-low-conductor and one-column moment checks; positive rational upper bounds."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from importlib import import_module
from io import StringIO
from math import isqrt

with redirect_stdout(StringIO()):
    old = import_module("r005-small-conductors")
I,log,exp,up,as_text = old.I,old.log,old.exp,old.up,old.as_text

def upper_power_correction(u,L):
    # Every p>19 contributes at most its geometric tail beginning at the cube.
    tail = up(I(1)/(3*(1-I(1)/old.root(21))*old.root(19)))
    for p in (2,3,5,7,11,13,17,19):
        j=3
        while (j*log(p)).hi < I(u).lo:
            j+=1
        inv=up(I(1)/old.root(p))
        tail+=inv**j/(j*(1-inv))
    # Crude support bound log M <= L+log(105).
    return tail+up((2*L+log(105))*exp(-u/2)/u)

def column(l,h,L,eta,m):
    A,B=l*L,h*L
    u=A-eta
    H=up(log(B/A)+eta/(2*u)+eta/(2*B))
    C=2/A
    if C/H < Q(".55"):
        c,d=old.fejer_window(A,B,eta,Q(m))
    else:
        # Here H applies on the complete central interval |t| <= .55.
        s=Q(".55")
        D=2/(eta*u)+2*(B+eta)/(eta*B**2)+2/A**2
        V=Q(-((-D)//C))
        x=m*s/2
        term=sinc=Q(1)
        for j in range(1,10):
            term*=-x*x/((2*j)*(2*j+1))
            sinc+=term
        A0=H/sinc**2
        v0=Q("1.25")
        d0=max(2*C/Q("3.1415"),C*(v0/s+s/v0)/2)
        dc=up(C/Q("3.1415")*log(V/v0))
        central=(Q(7,3)-log(Q("6.28")))/m+2*Q("1.23")/m*(4*(exp(Q(m,2))-1)/m-1)
        d=A0/m+d0+C+dc
        c=A0*central+Q(".2")*d0+(C+dc)*(Q(".2")+log((V+Q("1.5"))/4))
        c=up(c+H*exp(-u/2)/(1-exp(-2*u))+
             (log((B+eta)/u)+old.rho(u/2)+old.rho((B+eta)/2))/2+Q(".22"))
    correction=upper_power_correction(u,L)
    return up(c+correction-Q(".22")),up(d)

boxes=((Q(1,4),(0,1,1)),(Q(1,2),(0,1,2)),(Q(1,6),(3,3,3)),(Q(1,2),(3,3,4)))
def calculate(L, eta=Q(".0125"), b=Q(".305"), a=Q(".0925"), details=False):
    intervals=((a,b),(b,(1-a)/2),((1-a)/2,1-a-b),(b,(1-b)/2),((1-b)/2,1-2*b))
    cols=[column(l,h,L,eta,m) for (l,h),m in zip(intervals,(7,7,7,6,6))]
    max_log=Q(".3475")*L+up(log(105*5000))
    one=[Q(".255")*(c+d*max_log)+Q(".511")*d for c,d in cols]
    moment=list(map(Q,(".255",".511","1.15","5.54")))
    def three(ell):
        result=Q(0)
        for wt,idx in boxes:
            pol=[1]
            for j in idx:
                c,d=cols[j]
                pol=[t*(c+d*ell)+s*d for t,s in zip(pol+[0],[0]+pol)]
            result+=wt*sum(s*v for s,v in zip(pol,moment))
        return result
    lowexp=Q(".226875")
    # Density by the wheel 2310, error <=8, and the whole inducing Euler product.
    fmin=Q(".8")*exp(lowexp*L)/5000
    wheel=Q(16,77)+up(I(8)/fmin)
    big=Q(48,210)+up(I(8)/(Q(".8")*exp(lowexp*L)))
    labels=(old.blk-2)*wheel+big+up(I(1)/(Q(".8")*exp(lowexp*L)))
    volume=Q(".74")*(1-up(old.rho(a*L)))
    norm=6*a/volume*Q("2.5")*L**2
    fee=norm*labels*Q(".065")*L*Q(".8")*exp((lowexp-Q(".5"))*L)*three(lowexp*L+up(log(105*5000)))
    if details:
        return three, norm*Q(".8")*exp((lowexp-Q(".5"))*L)
    return one,cols,up(fee)

if __name__=="__main__":
    for L in (80,90,100,120,150,175,180,190):
        one,cols,fee=calculate(Q(L))
        print(L,"one [J,K,U,V]",*[as_text(I(s),True,7) for s in one[1:]],
              "small",as_text(I(fee),True,10))
