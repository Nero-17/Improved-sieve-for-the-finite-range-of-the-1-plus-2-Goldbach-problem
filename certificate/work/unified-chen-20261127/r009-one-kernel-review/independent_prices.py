"""Independent single-resolvent frequencies and conductor prices, including the threefold simplex."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import gcd,isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
B=import_module('r008-long-two-switch').B
alpha,bottom,top=Q(3,32),Q(31,96),Q(65,192)
rate,cut,eta=Q(19,80),Q(29,128),Q(1,80)
delta,C210=Q(8,35),Q(53,35)
ordinals={90:((90,'.20982907'),(105,'.20477681')),
          105:((105,'.20453535'),(108,'.20107391'),(120,'.20055646'),(140,'.20035413'),(155,'.19971352'))}
principal_ceil={(90,90):'.199211977',(90,105):'.198743414',(105,105):'.197139280',
                (105,108):'.197070213',(105,120):'.196830348',(105,140):'.196526158',(105,155):'.196351665'}
phys={90:('.277227011','1.37039128','.168022239','-1.48678270'),
      105:('.276471425','1.37506364','.167336480','-1.46376105')}
paper={90:('.002729362','.006257102','.527742264','.1075055485','.0095642555','.0692956190'),
       105:('.000388983','.003857738','.848726926','.1144331446','.0116630161','.0777388346')}


def sq(t): return t*t
def root(t): return (B(t).log()/2).exp()
def bol(t): return B(t).log()
def cap(x,y): return type(x)(max(x.lo,y.lo),max(x.hi,y.hi))


def simplex():
    # Above 45 use d(log X+2.547)+2C/X. Below 45 the maximum occurs at a unit jump.
    assert delta*Q('2.547')+2*C210/45 < Q('.65')
    H=Q(1)
    for n in range(11,45):
        if gcd(n,210)==1:
            H+=Q(1,n)
            assert (B(H)-B(delta)*bol(n)).hi < B('.607').lo
    h=Q('.35')
    p0=1-3*h+6*h*h-Q(9,2)*h**3
    p1=3-6*h+Q(9,2)*h*h
    p2=Q(3,2)*(1-h)
    c=delta*Q('2.547')
    assert min(3*p0-c*p1,2*(p1-c*p2),p2-c/2)>0
    for s,floor in ((90,'.340'),(105,'.311')):
        y=delta*(rate*s-4)
        value=(1+3*(y-h)+Q(3,2)*(y-2*h)**2+(y-3*h)**3/6)/(y+c)**3
        assert value<Q(floor)
        print('simplex',s,float(value))


def zeta_offsets():
    for width,bound in ((Q('.7'),'.7'),(Q(1),'1')):
        sigma=width+Q(1,2)
        sigma=B(sigma)
        num=sum((bol(n)*(-sigma*bol(n)).exp() for n in range(1,129)),B(0))
        den=sum(((-sigma*bol(n)).exp() for n in range(1,129)),B(0))
        tail=(1-sigma)*bol(128)
        num+=tail.exp()*(bol(128)+1/(sigma-1))/(sigma-1)
        den+=((1-sigma)*bol(129)).exp()/(sigma-1)
        offset=2*num/den+1/(3*sigma*sigma)-bol('6.28')
        assert offset.hi<B('7.322' if bound=='.7' else '1.326').lo


def rho(x):
    return B('.12')*x*(-x/2).exp()


def hat(s,name):
    long=(1-alpha-bottom)*s
    if name=='M':
        low,flat,r,dr,w1,w2=alpha*s-eta,alpha*s,(1-2*bottom)*s,0,eta,1
    elif name=='H':
        low,flat,r,dr,w1,w2=bottom*s,top*s,long,eta,(top-bottom)*s,(top-bottom)*s
    else:
        low=flat=(1-alpha)*s/2
        r,dr,w1,w2=long,eta,Q(1,5),(top-bottom)*s
    low,flat,r,dr,w1,w2=map(B,(low,flat,r,dr,w1,w2))
    mass=((r+dr)/flat).log()+w1/(2*low)+w2/(2*r)
    one=2/flat
    two=2/(w1*low)+2/(w2*r)+2/sq(flat)
    power=1/(3*root(19)*(1-1/root(21)))
    for p in (2,3,5,7,11,13,17,19):
        k=3
        while (k*bol(p)).hi<low.lo: k+=1
        power+=(-k*bol(p)/2).exp()/(k*(1-1/root(p)))
    star=mass*(-low/2).exp()/(1-(-2*low).exp())+power
    star+=(((r+dr+w2)/low).log()+rho(low/2)+rho(r/2))/2
    star+=(2*s+bol(105))*(-low/2).exp()/low
    assert (two*mass-sq(one)).lo>0
    return mass,one,two,star


@cache
def freq(s):
    def long(name,width,offset):
        h,c,d,star=hat(s,name)
        w=B(width)
        q=cap(w*w*h+c*c/h,d+w*w*c*c/d)/(2*w)
        return star+B(offset)*q,q
    H,q=long('H','.7','7.322')
    K,qq=long('K','1','1.326')
    r=rate*s-4
    high_ell=B(2*r)+bol(105)
    low_ell=B(cut*s+r/2)+bol('.8')+bol(105)/2
    ll=B(alpha*s-eta);rr=B((1-2*bottom)*s)
    sc=B(bottom*s);en=B((1-alpha)*s/2+eta/2+Q(1,5))
    hm=(rr/ll).log()+rho(ll)+rho(rr)
    hj=(en/sc).log()+3*rho(sc)+rho(en)-B(2*(top-bottom)/(3*top))
    hi=root(hm*hj)*(B('.79961')*(H+K+(q+qq)*high_ell)+B('1.60191')*(q+qq))/(4*B('3.14159'))
    beta=4*(1+B('1.5')/ll)/((1-2/ll)*rr*hm)
    beta=type(beta)(min(1,beta.lo),min(1,beta.hi))
    h,c,d,star=hat(s,'M')
    J=c*(2+(h*d/(c*c)).log())/B('3.14159')
    Q0=star+J*(low_ell+B('.2')+(4+d/c).log())+d*(1+4*c/d).log()/(4*B('3.14159'))
    A=H+q*(low_ell+bol(Q(79,4))/2)
    # Integral of the coefficients of 1,z,z², using j!/(2d) and the j!j correction.
    sums=(Q0,Q0+J,2*Q0+4*J)
    low=(sums[0]*sq(A)+sums[1]*2*A*q+sums[2]*sq(q))/(8*root(Q(15,4)))
    return hi,low,beta,low_ell,high_ell


def euler(x):
    n=1;factor=Q(1)
    for p in range(11,400):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        if bol(n*p).lo>B(x).hi:
            k=1/((p-2)*bol(p))
            return B(factor)*((B(x)-bol(n))*k).exp(),k
        assert bol(n*p).hi<B(x).lo
        n*=p;factor*=Q(p-1,p-2)


def costs(s,L,frozen):
    r=rate*s-4;R=B(r).exp()
    H=B(delta)*(B(r)+B('2.547'))+B(2*C210)/R
    F=B('.8')*B(cut*s).exp()
    f=F/root(105*R)
    span=B(3*r/2)+bol(105)/2-F.log()
    t1,t3,beta,lowell,hiell=freq(s)
    kn,knrate=euler(s)
    kr,krrate=euler(r)
    residue=1-1/(B(alpha*s-eta).exp()-2)
    z=B(alpha*s)
    V=B('.741')*(1-2*(-z/2).exp()/z)
    den=B('.2365')*(B(r)+B('2.51'))
    norm=B(15*alpha*s*s)*B(-Q(s,2)).exp()*(1/(B(alpha)*(z.exp()-2))).exp()/(V*sq(den*residue))
    s0=B('.242')*B('1.032')*B(Q(1,198)).exp()+1420*sq(H)*B(Q(1,18)).exp()/R
    s1=B('.242')*s0+B(Q(9,5))*1420*sq(H)*B(Q(1,9)).exp()/R
    s2=B(Q(9,5)*Q(17,450))*B(Q(1,6)).exp()*H*sq(H)*B((1-2*bottom)*s-2*r).exp()*beta*(B('.242')*span+1420*H/f)
    assert f.lo>9000 and (B('1.5')*(B(2*delta**2)+(B(2*delta*C210)+B(C210**2)/H)/f)).hi<B('.158').lo
    lr=(B(Q(1,2)-cut-rate/2)-knrate-B(rate)/(B(r)+B('2.547'))-B(3*(cut+rate/2))/lowell)
    tail=1/(99*bol(101))
    hr=B(Q(1,2)-2*rate)-B(2*rate)/hiell-B(rate)*krrate/2-tail
    er=B(2*rate-(1-2*bottom))-B(3*rate)/(B(r)+B('2.547'))-B(Q(3,2)*rate-cut)/span
    step=L-s
    low=norm*F*root(R)*kn*B('.158')*H*t3*B('.229')*(-lr*step).exp()
    high=norm*R*R*(tail*s-hr*step).exp()*t1*root(2*kr*s0*(s1+B(frozen)*s2*(-er*step).exp()))
    return low,high,s1/(s1+B(frozen)*s2),lr,hr,er


if __name__=='__main__':
    simplex();zeta_offsets()
    want_old='--original' in sys.argv
    for s,arr in ordinals.items():
        print('frequency',s,*[float(v.hi) for v in freq(s)[:2]])
        factor='.30' if want_old else ('.340' if s==90 else '.311')
        for pt,o in arr:
            p=B(principal_ceil[s,pt])
            u,v,k,d=map(B,phys[s])
            assert (k*(u*pt-v)/(B(rate*pt)+d)+B('1e-58')).hi < p.lo
            low,high,q,lr,hr,er=costs(s,pt,factor)
            total=p+low+high
            print(s,pt,factor,*[format(t.hi,'.14f') for t in (low,high,total)],format((B(o)-total).lo,'.14f'))
            if not want_old:
                c0,c1,qq,d0,d1,e=map(B,paper[s])
                assert (s!=pt or (low.hi<c0.lo and high.hi<c1.lo)) and q.hi<qq.lo
                assert min(lr.lo-d0.hi,hr.lo-d1.hi,er.lo-e.hi)>0
                t=pt-s
                printed=p+c0*(-d0*t).exp()+c1*(-d1*t).exp()*root(qq+(1-qq)*(-e*t).exp())
                assert printed.lo>total.hi and (B(o)-printed).lo>B('.00006172712').hi
                print('printed',s,pt,format(printed.hi,'.14f'),format((B(o)-printed).lo,'.14f'))
