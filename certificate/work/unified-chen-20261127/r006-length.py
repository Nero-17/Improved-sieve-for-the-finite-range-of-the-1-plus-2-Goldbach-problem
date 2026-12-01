"""Two fixed-upper-cut length corrections. All displayed totals are upper bounds."""
from fractions import Fraction as Q
from importlib import import_module
from math import isqrt
core=import_module("r006-small-count")
I,up,ln,exp,rr,rho=core.I,core.up,core.ln,core.exp,core.root_up,core.rho
paper=import_module("r005-235-bridge")
def pw(x,p):
    if p>=0:return up(exp(p*ln(x)))
    return up(exp(p*core.down(core.log(x))))
def eb(p):return up(exp(p))
def moments(L,by_conductor=False):
    primes=[n for n in range(2,252) if all(n%i for i in range(2,isqrt(n)+1))]
    knots=[(251,54),(300,62),(400,78),(500,95),(700,125),
           (1000,168),(1500,239),(2500,367),(5000,669)]
    values=[]
    for v,u,s in [(Q(1,4),Q(1,2),Q(1,2)),(Q(5,8),Q(1,4),Q(1,4)),
                   (Q(3,4),Q(0),Q(0))]:
        total=acc=Q(0)
        V,W=Q(5,16),Q(1)
        D=Q("1.78108")*Q(".158")*L*(1+rho(Q(".158")*L))
        def euler(r):
            if s==0:
                return (D*W if r<=251 else D*Q(".56147")*(1+rho(core.down(core.log(r))))/
                        core.down(core.log(r)))
            start=max(r,251)
            rem=Q(start,start-1)*pw(start,-s)/(2*s)
            return eb(rem+sum(pw(p,-s)/(p-1) for p in primes if p>r))
        for p in primes:
            W*=Q(p-1,p)
            if p<11:continue
            K=eb(-u*3*Q(".737")/(Q(".996")*V))
            b=pw(p,-v)+(Q(1,p-1) if by_conductor else 0)
            total+=K*b*(1+acc)*euler(p)
            acc+=b;V*=Q(p-2,p-1)
        for (l,nl),(h,nh) in zip(knots,knots[1:]):
            n=nh-nl
            b=pw(l,-v)+(Q(1,l-1) if by_conductor else 0)
            total+=pw(l,-3*u)*euler(l)*(n*b*(1+acc)+n*(n-1)*b*b/2)
            acc+=n*b
        tail=(Q(".065")*L if not s else (1+pw(11,-s)/10)*eb(
            Q(251,250)*pw(251,-s)/(2*s)+
            sum(pw(p,-s)/(p-1) for p in primes if p>11)))
        values.append(total+pw(5000,-u)*tail)
    return values

def head_average(s):
    worst=Q(0)
    for mask in range(8):
        val=Q(1)
        for j,p in enumerate((3,5,7)):
            uniform=Q(p-1,2*(p-2))
            val*=Q(1,2) if mask>>j&1 else 1-uniform+uniform*pw(p,-s)
        worst=max(worst,val)
    return worst

def geom(L):
    norms,_=paper.budget(L,8,Q(".0125"))
    ret=[]
    for row in paper.boxes:
        a,A,b,B,c,C,m,w=map(Q,row)
        a,b,c=a*L-Q(".0125"),b*L-Q(".0125"),c*L-Q(".0125")
        A,B=A*L+Q(".0125"),B*L+Q(".0125")
        def harmonic(x,y):
            return ln(y/x)+rho(x)+rho(y) if y>x else Q(0)
        pair=min(harmonic(a,A)*(2/b+2*rho(b)),harmonic(b,B)*(2/a+2*rho(a)))
        pair*=m
        if m==1:pair+=harmonic(max(a,b),min(A,B))**2
        ret.append(w*rr(pair*(2/c+2*rho(c))/Q("13.75"))*(1+1/L))
    return ret,norms

def check(L,u,level,by_conductor=False):
    L,u,level=map(Q,(L,u,level))
    lengths,norms=geom(L)
    m1,m2,m3=moments(L,by_conductor)
    c=Q(".72")
    base=6*Q(".0925")*Q("2.5")*L**2/(Q(".74")*(1-rho(Q(".0925")*L)))
    d=rr(Q(".23"))
    c1=base*eb((level/Q(".996")-Q(".305")-u)*L/2+Q(".0125")/2)*(
         d*pw(c,Q(-1,2))*head_average(Q(1,4))*m1)
    c2=base*eb((level/(4*Q(".996"))-3*u/4)*L)*(
         d*pw(c,Q(-3,4))*head_average(Q(5,8))*m2)
    c3=base*eb(-u*L/2)*pw(Q(".8")*c,Q(-1,2))*head_average(Q(3,4))*m3
    return list(map(up,(c1*sum(lengths),c2*sum(norms),c3*sum(norms)))),m1,m2,m3

if __name__=="__main__":
    for L in (120,140,150):
        for u in (".30",".31",".32"):
            vals,*mom=check(L,u,".45")
            print(L,u,*[core.old.as_text(I(v),True,9) for v in vals+[sum(vals)]],flush=True)
