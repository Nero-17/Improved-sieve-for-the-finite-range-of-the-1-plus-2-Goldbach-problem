"""Physical 632 prices with a common real-log cutoff and frozen conductor kernel."""
from contextlib import ExitStack
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import isqrt
from unittest.mock import patch
import sys

family=import_module("r013-common-switched-weight")
w,sw,B,I=family.w,family.sw,family.B,family.I
b=Q(7,20)
def bound(x): return x if isinstance(x,B) else I(x)
def ceil(x):return x.hi.quantize(Decimal("1e-10"),rounding=ROUND_CEILING)

@cache
def geom(l,r,c,Z):
    z=(B(c)+B(".5")).log() if Z is None else B(Z)
    g=sw.harmonic(c)-z.log()-B(".26157")
    bb=I(b)
    t=I(b*l)-B(".1")
    lim=I((1-2*b)*l)+B(".2")
    Qmass=((I((1-2*b)*r)+B(".2"))/z).log()+sw.rho(lim)-g
    J=((I(r)-z-t)/t).log()+2*sw.rho(t)
    K=I(3*r/2)*(I(Q(8,27))*J*B("2.4")*(-t/2).exp()/t+B(".1")/(6*t*t))
    xx=(1-2*bb-z/I(r))/bb
    collision=((1+xx).log()/(1+xx/2)/(4*bb)+K)/sw.volume(c)
    ramp=K*Qmass
    if "--disp" in sys.argv:
        col=I(3*r/2)*I(Q(8,27))*J*B("2.4")*(-t/2).exp()/t
        K=col+I(3*l/2)/(60*t*t)
        ramp=K*Qmass
        collision=((1+xx).log()/(1+xx/2)/(4*bb)+K)/sw.volume(c)
    if "--tight-slope" in sys.argv:
        small=(lim/z).log()+sw.rho(lim)-g
        assert ((lim/z).log()-g).lo>1
        ub=I(b*r)-B(".1")
        J=((I(r)-z-ub)/ub).log()+2*sw.rho(t)
        col=I(3*r/2)*I(Q(8,27))*J*B("2.4")*(-t/2).exp()/t
        disp=I(3*l/2)/(60*t*t)
        ramp=col*Qmass+disp*small
        collision=((1+xx).log()/(1+xx/2)/(4*bb)+col+disp)/sw.volume(c)
    parts=[]
    a,zmax=z/I(r),1-2*bb
    for x,y in pairwise((a,a+I(Q(2,3))*(zmax-a),zmax)):
        F=w.fourth.fourth_moment(I(l),bb,x)
        H=(y/x).log()+B(".002")
        assert (y*I(l)).lo>Decimal("9.7")
        mult=3*sw.volume(13)*F*sw.root(H)/(2*sw.volume(c))
        parts.append((y,mult))
    return z,g,ramp,collision,parts

def price(l,r,c,m,t,Z=None,tiles=None,boxes=None):
    z,g,kq,coll,parts=geom(l,r,c,Z)
    assert m<=c<=t and B(t).log().hi<I(Q(158,1000)*l).lo
    if boxes:
        u,cuts,c6=boxes
        A=sw.density(m,u,t,cuts)[0]
        marks=[sw.marked(m,u,t,cuts,s,Q(9,2)/l) for s in ("flat","decaying")]
        if c6:
            root=sw.coeff(13,c6,6,"principal",0)
            A+=root[6]-root[5]
            for j,mode in enumerate(("flat","decaying")):
                e=sw.coeff(13,c6,6,mode,Q(9,2)/l)
                head=B(1)
                for p in (3,5,7,11,13):
                    a=sw.power(p,I(Q(9,2)/l))
                    if j:a*=sw.root(I(Q(2*p-3,p*(p-2))))
                    head*=1+a
                marks[j]+=head*(e[5]+e[6])
        G,Gh=marks
    else:
        A=family.sieve.main_coefficient(m,t,True)
        G,Gh=[family.sieve.positive_coefficient(m,t,Q(9,2)/l,s) for s in ("flat","decaying")]
    result=[]
    for L in (tiles or (l,r)):
        L=Q(L)
        sharp=w.radial.radial(L,b,z,g)
        pc=sw.shifted(c,t)[2]*coll+(sharp+kq)*sw.volume(13)/sw.volume(c)*A
        v=I(L)
        spec=v*sum((k*(G*(-v/2).exp()+Gh/sw.root(2)*(-(1-y)*v/2).exp()) for y,k in parts),B(0))
        result.append((ceil(pc+spec),ceil(pc),ceil(spec)))
    return result

def run():
    full=list(map(Q,("42.83",52,60,68,73,80)))
    with ExitStack() as st:
        family.prepare(st,(),(5500,8000,12000,16000,22000,30000))
        if "--old" not in sys.argv and "--certificate" not in sys.argv:
            table=dict(sw.paper)
            for cap in ((211,239) if "--expand" in sys.argv or "--earlier" in sys.argv else (769,)):
                ps=[p for p in range(180,cap+1) if all(p%j for j in range(2,isqrt(p)+1))]
                mass=sum((Q(1,p) for p in ps),Q(0))*10**8
                table[cap]=(len(ps),mass.numerator//mass.denominator)
            st.enter_context(patch.object(sw,"paper",dict(sorted(table.items()))))
        st.enter_context(patch.object(w.radial,"rational",bound))
        if "--certificate" in sys.argv:
            l,r=Q(68),Q(80)
            assert (1/(1+(-I(Q(26,7)*6/l)).exp())).hi < I(Q(7,12)).lo
            assert (B(74)/sw.root(B(68*80))).hi<Decimal("1.004")
            best=[]
            alternative=[]
            polynomial=[]
            schoenfeld_polynomial=[]
            short_polynomial=[]
            short_schoenfeld=[]
            assert (1-(-I(Q(2,3))).exp()).lo>I(Q(17,35)).hi
            for m,t,direction in ((97,5500,0),(179,12000,1)):
                ans=price(l,r,661,m,t)
                pl,pr=map(B,(ans[0][1],ans[1][1]))
                sl,sr=map(B,(ans[0][2],ans[1][2]))
                midpoint=ceil((5*pl+7*pr)/12+B("1.004")*sw.root(sl*sr))
                end=ans[direction][1]+ans[direction][2]
                best.extend([midpoint,end])
                z,g,_,_,_=geom(l,r,661,None)
                longcut=I(b*l)-B(".1")
                short=I((1-2*b)*l)+B(".2")
                mass=((I((1-2*b)*r)+B(".2"))/z).log()+sw.rho(short)-g
                J=((I(r)-z-longcut)/longcut).log()+2*sw.rho(longcut)
                delta=I(3*r/2)*I(Q(8,27))*J*(import_module("section4-schoenfeld-handoff").err(longcut)-B("2.4")*(-longcut/2).exp()/longcut)
                addition=ceil(delta*(mass*sw.volume(13)*family.sieve.main_coefficient(m,t,True)+sw.shifted(661,t)[2])/sw.volume(661))
                alternative.extend([midpoint+addition,end+addition])
                k=7+direction
                assert (I(Q(17,12))*(sl*80/(sr*68)).log()-I(Q(17,68))).lo>(I(Q(15,2)).hi if direction==0 else 8)
                a=I(Q(7,10));z0=(-I(Q(12,17))).exp()
                factor=(1+a)/2 if direction==0 else 1
                cost=ceil(pl+(pr-pl)*(1-a)/(1-z0)+sl*sw.power(a,B(k))*factor)
                edge=ceil(pl+sl) if direction==0 else ceil(pr+sl*sw.power(z0,B(k)))
                polynomial.extend((cost,edge))
                schoenfeld_polynomial.extend((cost+addition,edge+addition))
                exponent=I(Q(18,12))*(sl*80/(sr*68)).log()-I(Q(18,68))
                assert exponent.lo>(8 if direction==0 else I(Q(17,2)).hi)
                ys=(I(0),I(Q(10,17))) if direction==0 else (I(Q(10,17)),I(1))
                short_cost=[]
                for y in ys:
                    zhat=1-I(Q(17,35))*y
                    power=sw.power(zhat,B(8))
                    if direction==1:power*=(1+zhat)/2
                    short_cost.append(ceil(pl+(pr-pl)*y+sl*power))
                short_polynomial.extend(short_cost)
                short_schoenfeld.extend([v+addition for v in short_cost])
                print("common 68-80",m,t,ans,"interpolated",midpoint,"retained end",end,"switch extra",addition,"polynomial",cost,edge,flush=True)
                print("s=10/17",direction,"exponent lower",exponent.lo,short_cost,"Schoenfeld",[v+addition for v in short_cost],flush=True)
            assert max(best)<Decimal(".170")
            print("net floor",Decimal(".1710212056")-max(best),flush=True)
            print("alternative net",Decimal(".171005521408")-max(alternative),"polynomial nets",Decimal(".1710212056")-max(polynomial),Decimal(".171005521408")-max(schoenfeld_polynomial),flush=True)
            n0=Decimal(".1710212056")-max(short_polynomial)
            n1=Decimal(".171005521408")-max(short_schoenfeld)
            print("s=10/17 net",n0,n1,flush=True)
            assert n0>Decimal(".0009") and n1>Decimal(".00040052")
        elif "--old" in sys.argv:
            upper=[(".1794123391",".1891555328"),(".1652801448",".1807040846"),
                   (".1729471858",".1731508663"),(".1601431314",".1720823269"),(".1589333560",".1740974484")]
            rational_limits=list(map(Decimal,(".428",".337",".296",".221",".233")))
            for j,(l,r) in enumerate(pairwise(full)):
                m,t=[(13,179),(22,661),(45,2213),(83,2971),(118,8000)][j]
                z,c=sw.rows[j][2],sw.rows[j][4]
                ends=price(l,r,c,m,t,Z=z)
                p,s=ends[1][1]-ends[0][1],ends[0][2]-ends[1][2]
                a,h=I(Q(26,7)*(r-l)/l),I(Q(8,25)*(r-l))
                needed=(1-a/(a.exp()-1))/(1-h/(h.exp()-1))
                relaxed=(3*a/(6+a))/(1-1/(1+h/2+h*h/6+h*h*h/24+h*h*h*h/120))
                assert s/p>rational_limits[j] and relaxed.hi<rational_limits[j]
                assert all(v[1]+v[2]<=Decimal(up) for v,up in zip(ends,upper[j]))
                assert s/p>needed.hi
                assert b*(b-Q(8,25))*l>2*b-Q(8,25)
                print("old",l,ends,"ratio",s/p,"threshold",ceil(needed),"rational",ceil(relaxed),flush=True)
        elif "--earlier" in sys.argv:
            from math import exp,log
            for c in (211,239):
                print("cap",c,flush=True)
                fees=[]
                ws=((22,661),(25,941),(31,941),(37,1500),(45,2213),(53,2213),(61,2971),(79,2971),(89,2971))
                for m,t in ws:
                    if t==1500:t=941
                    ends=price(Q(52),Q(68),c,m,t)
                    (pl,sl),(pr,sr)=[tuple(map(float,y[1:])) for y in ends]
                    fees.append((pl,pr,sl,sr))
                for L in range(52,69):
                    u=(L-52)/16
                    param=(1-exp(-16*u/14))/(1-exp(-16/14))
                    priced=[(pl+(pr-pl)*param+L*((sl/52)**(1-u))*((sr/68)**u),j)
                            for j,(pl,pr,sl,sr) in enumerate(fees)]
                    y,j=min(priced)
                    print(L,ws[j],round(y,7),flush=True)
        elif "--expand" in sys.argv:
            for l,r,Tlist,Cs in [(52,68,((22,661),(29,941),(45,2213),(71,2971)),(179,211,239)),
                        (60,73,((45,2213),(61,2971),(97,5500),(118,8000)),(359,383))]:
                for c in Cs:
                    for m,t in Tlist:
                        e=price(Q(l),Q(r),c,m,t,tiles=(l,Q(l+r,2),r))
                        print("expand",l,r,c,m,t,*[v[0] for v in e],flush=True)
        elif "--blend" in sys.argv:
            for c in (661,769):
                for m,t in [(83,2971),(97,5500),(118,8000),(179,12000),(179,16000),(179,22000)]:
                    v=price(Q(68),Q(80),c,m,t,tiles=(68,70,72,74,76,80))
                    print("blend",c,m,t,*[q[0] for q in v],"ps",v[0][1:],v[-1][1:],flush=True)
        elif "--sparse" in sys.argv:
            for c in (661,769):
                for m,u,t,cut in [(179,2213,16000,(179,83,29)),(179,2971,22000,(179,61,23)),
                     (179,2213,22000,(179,83,37)),(359,2213,16000,(179,83,29)),
                     (359,2213,22000,(179,61,23)),(359,2971,22000,(179,61,23))]:
                    v=price(Q(68),Q(80),c,m,t,tiles=(68,74,80),boxes=(u,cut,179))
                    print("sparse",c,m,u,t,cut,*[q[0] for q in v],flush=True)
        else:
            for c in (641,661,769,941):
                for m,t in ((83,2971),(97,5500),(118,8000)):
                    ends=price(Q(68),Q(80),c,m,t)
                    print("whole",c,m,t,ends,flush=True)

if __name__=="__main__":run()
