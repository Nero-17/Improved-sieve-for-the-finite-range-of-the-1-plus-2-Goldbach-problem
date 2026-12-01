"""Directed half-hyperbola bound for the switched outer conductors."""
from fractions import Fraction as Q
from importlib import import_module
from functools import cache
import argparse

outer = import_module('r006-large')
q, rt, eu, lu, disp = outer.q, outer.rt, outer.eu, outer.lu, outer.disp
log, exp, up, lower = outer.p.log, outer.p.exp, outer.p.up, outer.p.shared.dn


@cache
def conductors(L, level):
    scale, label, volume = next((q(k),q(v),q(z)) for lo,k,v,z in [
        (170,'.99977814','.74099983','.74096372'),
        (160,'.99977784','.74099961','.74093879'),
        (150,'.99977713','.74099909','.74089631'),
        (140,'.99977546','.74099785','.74082359'),
        (120,'.99976182','.74098774','.74048097')] if L>=lo)
    theta = level/scale
    _,coeff,_,_ = outer.caps(L,theta,scale,moving=True,full_g=True,
                              balanced=True,smooth=True,label_product=label)
    return theta,volume,coeff


def density_change(L,high):
    """Safe common multiplier for lowering the R006 outer cutoff exponent."""
    smooth=import_module('r006-smooth').density
    worst=Q(1)
    for low,R,wheel,C,even in [(11,251,Q(16,77),8,True),
            (251,5000,Q(16,77)*Q(12,13)*Q(16,17)*Q(18,19),64,True),
            (7,1,Q(48,210),8,False)]:
        def bound_at(alpha):
            ell=alpha*L+lower(log(q('.72')))-lu(R)-lu(105)/2
            U=q('.158')*L
            delta=wheel
            if even:
                delta=(wheel+q('.00136')+14*(1+(ell-U)/2)*eu((U-ell)/2))/2
            first=min(wheel+C*eu(-ell),
                      delta*U/ell+2*C*q('1.01624')*eu(U-ell)/ell)
            return min(first,smooth(L,200,low,wheel,C,even,ell))
        worst=max(worst,bound_at(high)/bound_at(q('.3475')))
    return rt(worst)


def log_measure(l,u,alpha):
    """Upper integral of log((2x-1)(x-alpha)/(alpha(1-x)))/x."""
    # The logarithm is nonnegative on the whole integration interval.
    def primitive(x):
        return x*(log(x)-1)
    def scaled_linear(c,d):
        return (primitive(c*u+d)-primitive(c*l+d))*Q(1,c)
    return up(scaled_linear(2,-1)+scaled_linear(1,-alpha)
              -(u-l)*log(alpha)-scaled_linear(-1,1))/l


def half_triangle(L,a,b,theta,volume,coeff):
    eta=q('.0125')
    alpha,beta=a-eta/L,b-eta/L
    assert a>=q('.0925') and b>q('1/3') and 1-2*beta<beta
    assert alpha<=1-2*beta
    err_q=q('.24')*L*alpha*eu(-L*alpha/2)
    err_r=q('.24')*L*beta*eu(-L*beta/2)
    first,last=(1+alpha)/2,1-beta
    assert 1-first<=max(coeff)
    points=sorted({first,last}|{1-h for h in coeff if first<1-h<last})
    result=Q(0)
    geom=Q(0)
    for l,u in zip(points,points[1:]):
        area=log_measure(l,u,alpha)
        single_log=lu((1-l)/(1-u))
        cap=next(val for h,val in sorted(coeff.items()) if h>=1-l)
        def pair(j):
            return ((area+err_q*single_log)/(j*L-1/beta)
                    +err_r*(lu((2*u-1)/alpha)+err_q)*(u-l))
        def one(k):
            rate=k*L-1/beta
            lower_end=lower(exp(-rate*(1-u-beta)))
            upper_end=eu(-rate*(1-l-beta))
            credit=max(Q(0),lower_end-upper_end)/(rate*(1-l))
            return (single_log-credit)/rate+err_r*(u-l)
        weight=L*(rt(pair(3)*one(5))+rt(pair(5)*one(3)))/4
        geom+=weight
        result+=cap*weight
    norm=6*a/volume*q('2.5')*L**2*eu((theta-Q(1,2))*L)*(1+Q(1,L))
    return geom,result*norm,len(points)-1


def mellin(L,a,b,level,high):
    small=import_module('r006-small')
    four=import_module('r006-four')
    eta=q('.0125')
    j=(1-a)/2
    lo=j/2
    windows=[(a,1-2*b+2*eta/L),(b,j+eta/(2*L)),
             (j+3*eta/(2*L),1-a-b+2*eta/L)]
    cols=[small.column(x,y,L,eta,7) for x,y in windows]
    moment=list(map(q,('.255','.511','1.15','5.54')))
    def price(ell):
        total=Q(0)
        for weight,indices in [(Q(1,4),(0,1,1)),(Q(1,2),(0,1,2))]:
            poly=[1]
            for i in indices:
                c,d=cols[i]
                poly=[u*(c+d*ell)+v*d for u,v in zip(poly+[0],[0]+poly)]
            total+=weight*sum(v*m for v,m in zip(poly,moment))
        return total
    norm=6*a/(q('.74')*(1-up(small.old.rho(a*L))))*q('2.5')*L**2
    F=q('.8')*lower(exp(lo*L))
    labels=(small.old.blk-2)*(Q(16,77)+8*5000/F)+Q(48,210)+9/F
    phi=lu(105*5000)
    low=norm*labels*q('.065')*L*q('.8')*eu((lo-Q(1,2))*L)*price(lo*L+phi)
    def harmonic(i):
        x,y=windows[i]
        A=x*L-eta
        B=y*L+eta
        return lu(B/A)+up(small.old.rho(A))+up(small.old.rho(B))
    hj=rt(harmonic(0)*harmonic(1))
    def one(i):
        c,d=cols[i]
        return q('.255')*(c+d*(high*L+phi))+q('.511')*d
    mi=up(small.old.exp_times(2*norm*four.mass(L,level,high)*hj*(one(1)/4+one(2)/2),-Q(L,2)))
    return low,mi


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('L',type=int)
    parser.add_argument('--level',nargs='+',default=['.46','.45','.44'])
    parser.add_argument('--a',default='.0925')
    parser.add_argument('--b',nargs='+',default=['.35'])
    parser.add_argument('--joint', action='store_true')
    args=parser.parse_args()
    for level in args.level:
        theta,volume,coeff=conductors(args.L,q(level))
        for b in args.b:
            geom,fee,num=half_triangle(args.L,q(args.a),q(b),theta,volume,coeff)
            if args.joint:
                high=(1-q(b))/2
                factor=density_change(args.L,high)
                low,mi=mellin(args.L,q(args.a),q(b),q(level),high)
                print(args.L,level,args.a,b,disp(factor),disp(low),disp(mi),
                      disp(fee*factor),disp(low+mi+fee*factor),flush=True)
            else:
                print(args.L,level,args.a,b,num,disp(geom),disp(fee),flush=True)
