"""One-freeze trial with positive upper functions of L for the five Rosser charges."""
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from pathlib import Path
from unittest.mock import patch
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"unified-chen-20261127"))
u=import_module("fewer-high-from-90")
f=import_module("r012-high-single-freeze-audit")
rs=u.rosser
s=u.src
B,I,P=s.B,s.I,s.P
mn,mx=s.mn,s.mx
theta=F(19,40)
a,d=I(F(3,32)),I(F(21,80))


def groups(r,p,H):
    i=bisect_right(p,r)
    for x in [t for t in u.cuts if r<t<p[-1]]+[p[-1]]:
        k=bisect_right(p,x)
        if k>i:
            yield k-i,H[k]-H[i]
        i=k


@cache
def state(label_end=108,sigma=".4852313"):
    l,h=90,108
    if label_end==l:
        es=2*(-a*l/2).exp()/(a*l)
        Y,k=B(".741")*(1-es),1-es-B(".000221635")
    else:
        Y,k=u.labels.labels(l,label_end)
    if l < label_end < h:
        es=2*(-a*label_end/2).exp()/(a*label_end)
        Y=mn(Y,B(".741")*(1-es))
        k=mn(k,1-es-B(".000221635"))
    t=I(theta)/k
    z=a*l
    w=(t-d)*l/3
    eps=2*(-z/2).exp()/z
    K=B(".600001")+B(50)/193*(t*l+B(105).log()/2)
    rate=15*z/Y*(K-4*B(50)/193-B(".6575"))*((t-B(".5"))*l).exp()
    p,H=rs.harmonic_table(l)
    S=z.log()+B(".261498")+eps
    delta=S-H[-1]
    with patch.object(u.labels,"labels",return_value=(Y,k)):
        _,bare,head,parts=rs.bridge(l,l,sigma=F(sigma),pairs=u.cuts,
                                    half_single=True,tempered=True,exact_labels=True)
    rho=B(33)/40*(B(5)/16)*a/Y
    Bh=B(".000035")*rho*rho*(1+((d/a).log()+B(".000222")+eps+1/(z.exp()-1))/2)
    Ah=(head+Bh*l*l)*l
    tail_start=sum((1/B(q) for q in s.primes(251)),B(0))
    log251=B(251).log()
    rr=log251/(log251+1)
    W=P(log251)/log251/251*(B("1.002")*(2-B(-1).exp()*(1-rr*rr))-B(232)/251)
    g=I(theta)-3*a
    ta=(B("1.002")/(g*l)*(1+1/(g*l-4))+1/(2*z))
    rows=[]
    for r,m,dr,J in s.G.physical_weights():
        U=t*l-dr
        th=mx(U-2*z-4,z)
        ca=B("1.002")/U*(1+1/(U-4))+1/(2*z)
        pair=rs.pair_blocks(r,dr,w,th,90,u.cuts,True,t*l,d*l)
        coefficient=sum((mn(n*dr.exp()/p[-1]**2,Hj) for n,Hj in groups(r,p,H)),B(0))
        rows.append((r,rate*m,S-J,ca,pair,coefficient,th,mn(B(1),dr.exp()/p[-1])))
    assert (B(".14")+3/B(l)+t+B(65)/192-1).hi<0
    assert (a*l/6).lo>1 and ((t-d)*l/3).lo>1
    return z,rate,W,g,ta,tail_start,bare,Ah,Bh,parts,rows,delta,t


def certificate(x,origin=101,logorigin=101,vary_error=False,label_end=108,
                sigma=".4852313",keep_old_decay=False,single_power=0):
    z,rate,W,g,ta,J,bare,A,Bh,parts,rows,delta,t=state(label_end,sigma)
    dt=B(x)-90
    epslog=2*(-a*logorigin/2).exp()/(a*logorigin)
    eps90=2*(-z/2).exp()/z
    inc=(B(logorigin)/90).log()+(B(x)-logorigin)/logorigin
    if vary_error:
        inc+=epslog-eps90-(B(x)-logorigin)*(a/2+1/B(logorigin))*epslog
    S=z.log()+B(".261498")+2*(-z/2).exp()/z+inc
    D=delta+inc
    second=third=B(0)
    for r,m,S0,ca,old,C,th,split in rows:
        ssum=S0+inc
        second+=m*ca*(s.prefix.cosh(ssum)-1-ssum*ssum/2)
        old_bound=old*90/x if keep_old_decay else old
        third+=m*(old_bound+(D*C+split*D*D/2)/(2*th))
    tail=rate*W*((-g*90/2).exp()+ta*(s.prefix.cosh(S-J)-1))
    single=parts[3]*(-((t-d)/3)*dt).exp()
    for _ in range(single_power):
        single*= B(90)/x
    rest=parts[5]*(-B(".14")*dt).exp()
    head=A*(2/B(origin)-B(x)/(origin*origin))-Bh*B(x)*B(x)
    total=bare+head-parts[0]-second-third-single-tail-rest
    switch=f.switched(B(x),0)+B(".000046381")
    return total,switch,[head,parts[0],second,third,single,tail,rest]


if __name__=="__main__":
    for xx in (90,93,96,99,102,105,108):
        oo,ss,parts=certificate(xx)
        print(xx,float(oo.lo),float(ss.hi),float((oo-ss).lo),[round(float(v.hi),8) for v in parts])
