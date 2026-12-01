"""Two physical endpoints of a fixed 632 or sparse Bonferroni weight."""
from contextlib import ExitStack
from fractions import Fraction as Q
from importlib import import_module
from math import exp,log,isqrt
from unittest.mock import patch
import sys

k=import_module("next-low-switch")
sw,B,I=k.sw,k.B,k.I

def density(m,t,box):
    if not box:return k.family.sieve.main_coefficient(m,t,True)
    u,cuts,c6=box
    ev=sw.coeff(13,c6,6,"principal",0)
    return sw.density(m,u,t,cuts)[0]+ev[6]-ev[5]

def combine():
    zs=[B(1),B(".81"),B(".56"),(-B(15)/19).exp(),(-B(18)/19).exp()]
    lower=[(".15586338",".16638714"),(".16638714",".16738"),
           (".16738",".16321499"),(".16465113",".16709029")]
    upper=[(".1533181542",".1651354764"),(".1654424501",".1650488957"),
           (".1651196085",".1620899947"),(".1620899947",".1653509384")]
    for j,((o0,o1),(s0,s1)) in enumerate(zip(lower,upper)):
        a,b=zs[j+1],zs[j]
        loss=B(0)
        if B(o1).lo>B(o0).hi:
            quotient=(b-a)/a
            loss=(B(o1)-B(o0))*quotient*quotient/(8*(b/a).log())
        gap=min((B(o0)-B(s0)).lo,(B(o1)-B(s1)).lo)-loss.hi-B(".000017").hi
        print("ordinary-switch gap",j+1,gap,flush=True)
        assert gap>B(".00086067").hi

def extended_price(l,r,c,m,t,box=None):
    beta=k.b
    assert m<=c<t and B(t).log().hi<min(I(l/4).lo,I(beta*l).lo-B(".1").hi)
    z,g,ramp,coll,win=k.geom(l,r,c,None)
    if box:
        u,cuts,c6=box; tilt=Q(9,2)/l
        costs=[]
        for mode in ("flat","decaying"):
            marked=sw.marked(m,u,t,cuts,mode,tilt)
            col=sw.coeff(13,c6,6,mode,tilt)
            head=B(1)
            for p in (3,5,7,11,13):
                h=sw.power(p,I(tilt))
                if mode=="decaying":h*=sw.root(I(Q(2*p-3,p*(p-2))))
                head*=1+h
            costs.append(marked+head*(col[5]+col[6]))
        flat,dec=costs
    else:
        flat,dec=[k.family.sieve.positive_coefficient(m,t,Q(9,2)/l,s) for s in ("flat","decaying")]
    coef=density(m,t,box)
    out=[]
    for n in (l,r):
        principal=(k.w.radial.radial(n,beta,z,g)+ramp)*sw.volume(13)*coef/sw.volume(c)+coll*sw.shifted(c,t)[2]
        v=I(n)
        spec=v*sum((val*(flat*(-v/2).exp()+dec/sw.root(2)*(-(1-h)*v/2).exp()) for h,val in win),B(0))
        out.append((k.ceil(principal+spec),k.ceil(principal),k.ceil(spec)))
    return out

def prices():
    l=Q(next((s[2:] for s in sys.argv if s.startswith("l=")),"72"))
    r=Q(next((s[2:] for s in sys.argv if s.startswith("r=")),"90"))
    c=int(next((s[2:] for s in sys.argv if s.startswith("c=")),"1699"))
    beta=Q(next((s[2:] for s in sys.argv if s.startswith("b=")),"65/192"))
    outer=sorted({5500,8000,10000,12000,16000,22000,30000,44000,65536,70000,84000,110000,155000,160000,200000})
    if "--tight-slope" not in sys.argv:sys.argv.append("--tight-slope")
    with ExitStack() as st:
        k.family.prepare(st,(),tuple(outer))
        table=dict(sw.paper)
        p=[n for n in range(180,c+1) if all(n%d for d in range(2,isqrt(n)+1))]
        h=Q(0)
        for n in p:h+=Q(1,n)
        table[c]=(len(p),(10**8*h).__floor__())
        st.enter_context(patch.object(sw,"paper",dict(sorted(table.items()))))
        st.enter_context(patch.object(k.w.radial,"rational",k.bound))
        st.enter_context(patch.object(k,"b",beta))
        z,g,_,_,_=k.geom(l,r,c,None)
        if "--ideal" in sys.argv:
            from decimal import Decimal,localcontext
            cap=int(I(Q(158,1000)*l).exp().hi)
            mask=bytearray(b"\x01")*(cap+1)
            for n in range(2,isqrt(cap)+1):
                if mask[n]:mask[n*n::n]=bytes((cap-n*n)//n+1)
            with localcontext() as ctx:
                ctx.prec=45
                a=Decimal(1)
                for p in range(c+1,cap+1):
                    if mask[p]:a*=Decimal(p-2)/Decimal(p-1)
                sharp=k.w.radial.radial(r,beta,z,g)
                floor=sharp*B(a-Decimal("1e-37"))
                print("perfect-sieve lower bound on present no-error bill",l,c,cap,float(floor.lo),flush=True)
            return
        shapes=[(83,2971,None),(97,5500,None),(179,12000,None),
                (359,30000,(5500,(359,179,59),359)),
                (641,44000,(10000,(383,179,59),383)),
                (641,70000,(10000,(383,179,59),383))]
        if "--certificate" in sys.argv:
            assert (l,r,c,beta)==(72,90,1699,Q(7,20))
            shapes=[(97,8000,None),(359,30000,(5500,(359,179,59),359)),(941,155000,(16000,(383,179,59),383))]
        elif "--middle" in sys.argv:
            shapes=[(179,30000,(5500,(179,83,29),179)),(359,30000,(5500,(179,83,29),179)),
                    (359,30000,(5500,(359,179,59),359)),(359,44000,(5500,(179,83,29),179))]
        elif "--single" in sys.argv:
            shapes=[(641,110000,(10000,(383,179,59),383)),(641,155000,(10000,(383,179,59),383)),
                    (641,200000,(10000,(383,179,59),383)),(941,155000,(16000,(383,179,59),383))]
        elif "--bridge" in sys.argv:
            shapes=[(97,8000,None),(139,10000,None),(179,16000,None),(179,22000,None),
                    (359,30000,None),(359,65536,None),(641,70000,(10000,(383,179,59),383)),
                    (359,160000,None)]
        elif "--light" in sys.argv:
            shapes=[(97,8000,None),(118,8000,None),(139,10000,None),(139,12000,None)]
        elif "--brief" in sys.argv:
            shapes=[(97,5500,None),(179,12000,None),(359,65536,None),
                    (641,70000,(10000,(383,179,59),383))]
        elif "--far" in sys.argv:
            shapes=[(941,84000,(16000,(383,179,59),383)),(c,110000,(16000,(383,179,59),383)),
                    (c,110000,(16000,(383,179,59),c)),
                    (c,155000,(16000,(383,179,59),c))]
        curves=[]
        for j,(m,t,box) in enumerate(shapes):
            if B(t).log().hi>=I(Q(158,1000)*l).lo:
                if not any(v in sys.argv for v in ("--bridge","--single","--certificate")):continue
                q=extended_price(l,r,c,m,t,box)
            else:q=k.price(l,r,c,m,t,boxes=box)
            print("fixed",float(l),c,str(beta),m,t,"left",*q[0],"right",*q[-1],flush=True)
            if "--certificate" in sys.argv:
                t0=I(beta*l)-B(".1");tr=I(beta*r)-B(".1")
                J=((I(r)-z-tr)/tr).log()+2*sw.rho(t0)
                Qr=((I((1-2*beta)*r)+B(".2"))/z).log()+sw.rho(I((1-2*beta)*l)+B(".2"))-g
                increase=I(3*r/2)*I(Q(8,27))*J*(import_module("section4-schoenfeld-handoff").err(t0)-B("2.4")*(-t0/2).exp()/t0)
                surcharge=increase*(Qr*sw.volume(13)*density(m,t,box)+sw.shifted(c,t)[2])/sw.volume(c)
                (pl,sl),(pr,sr)=[tuple(map(B,e[1:])) for e in q]
                nu=I(Q(19,18))*(I(r)*sl/(I(l)*sr)).log()-I(Q(19,l))
                power,fraction=((8,Q(0)),(8,Q(4,5)),(9,Q(0)))[j]
                assert nu.lo>I(power+fraction).hi
                end=(-I(Q(r-l,19))).exp()
                for x in ((B(1),B(".81")),(B(".81"),B(".56")),
                          (B(".56"),(-B(13)/19).exp(),(-B(15)/19).exp(),end))[j]:
                    val=pl+(pr-pl)*(1-x)/(1-end)+sl*sw.power(x,B(power))*(1-I(fraction)*(1-x))
                    print("polynomial",j+1,"z",float(x.lo),"Büthe price",k.ceil(val),
                          "Schoenfeld price",k.ceil(val+surcharge),"surcharge",k.ceil(surcharge),"spectral exponent lower",float(nu.lo),flush=True)
            curves.append(((m,t),[tuple(map(float,e[1:])) for e in q]))
        if "--bridge" in sys.argv:
            for v in range(int(l),int(r)+1):
                u=float((v-l)/(r-l)); gamma=float((2/beta-2)/l)
                pos=(1-exp(-gamma*float(v-l)))/(1-exp(-gamma*float(r-l)))
                a=min((p0+(p1-p0)*pos+v*(s0/float(l))**(1-u)*(s1/float(r))**u,mt)
                      for mt,((p0,s0),(p1,s1)) in curves)
                print("interpolation diagnostic",v,a,flush=True)

if __name__=="__main__":
    if "--combine" in sys.argv:combine()
    else:prices()
