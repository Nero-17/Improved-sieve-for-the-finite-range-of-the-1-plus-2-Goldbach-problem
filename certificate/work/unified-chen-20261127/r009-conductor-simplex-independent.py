"""Review the one-half harmonic simplex and price it from the physical formulas."""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from functools import cache
from importlib import import_module, util
from pathlib import Path


location=Path(__file__).parent/"r009-one-kernel-review"/"independent_prices.py"
spec=util.spec_from_file_location("ind_conductors",location)
cond=util.module_from_spec(spec)
spec.loader.exec_module(cond)
mellin=import_module("r011-shared-mellin-review")
B=cond.B
legacy_frequency=cond.freq


@cache
def frequency(s):
    def B(x):
        if isinstance(x,F):
            return mellin.I(x.numerator)/x.denominator
        if hasattr(x,"lo"): return mellin.I(x.lo,x.hi)
        return mellin.I(x)
    _,_,beta,ell0,high_ell0=legacy_frequency(s)
    ell,high_ell=B(ell0),B(high_ell0)
    a,c,b=B(F(3,32)),B(F(31,96)),B(F(65,192))
    tiny=B(F(1,80));m=(1-a)/2
    long=(1-a-c)*s; span=(b-c)*s
    long_price=[]
    for lower,flat,width,other,rise,fall,v,off in [
        (c*s,b*s,long,tiny,span,span,'.7','7.322'),
        (m*s,m*s,long,tiny,B('.2'),span,'1','1.326')]:
        col=mellin.column(lower,flat,width,other,rise,fall,s)
        intercept,slope=mellin.pointwise(col,B(v),B(off))
        long_price.append((intercept,slope))
    h,q=long_price[0]
    A0=h+q*(ell+B('4.72').log())
    cf,cs,cd,err=mellin.column(a*s-tiny,a*s,(1-2*c)*s,0,tiny,1,s)
    J=cs*(2+(cf*cd/(cs*cs)).log())/B('3.14159')
    Q0=err+J*(ell+B('.2')+(4+cd/cs).log())+cs/B('3.14159')
    tilt=B(F(9,2*s))
    low=B('.25457')*A0*A0/(4*(1-tilt))*(Q0+J*tilt/(1-tilt))
    def harmonic(left,right,extra):
        return (right/left).log()+(1+extra)*mellin.rho(left)+mellin.rho(right)
    hr=harmonic(c*s,m*s+tiny/2+B('.2'),2)-2*(b-c)/(3*b)
    mr=harmonic(a*s-tiny,(1-2*c)*s,0)
    high=B('.25457')*mellin.sqrt(hr*mr)/4*sum(
        (z+k*(high_ell+B('9.44').log()) for z,k in long_price),B(0))
    return type(beta)(high.lo,high.hi),type(beta)(low.lo,low.hi),beta,ell0,high_ell0


def rnd(v,up,n):
    return (v.hi if up else v.lo).quantize(Decimal(10)**-n,rounding=ROUND_CEILING if up else ROUND_FLOOR)


central=[(90,94,'.2105609512','.2089119988'),(94,F('98.5'),'.2085018985','.2061745969'),
         (F('98.5'),102,'.2063233935','.2055541351'),(102,105,'.2051129589','.2042276022'),
         (105,108,'.2033923962','.2020750298')]
upper=[(108,120,'.20123515','.20055646'),(120,140,'.20073201','.20035413'),
       (140,155,'.20215111','.20225226'),(155,4600,'.19971352','.19971352')]


def verify():
    delta=F(8,35); h=delta*F('2.547'); y=delta*F('17.375')
    assert h+2*F(53,35)/11 < 1
    ratio=(1+3*y+3*y*y/2+y**3/6)/(y+h)**3
    assert max(3*h-3,3*h-6,h/2-F(3,2))<0 and ratio<F(1,2)
    print("simplex at first endpoint",float(ratio))
    cond.freq=frequency
    for places in (9,12,15):
        fees={}
        for s,xx in [(90,(90,105)),(105,(105,108,120,140,155))]:
            frozen=cond.costs(s,s,F(1,2))
            vals=[rnd(x,i<3,places if i<3 else (10 if places<15 else 15)) for i,x in enumerate(frozen)]
            if places==12:print(s,"new frozen six numbers",*map(str,vals))
            low,high,q,d0,d1,nu=map(B,vals)
            for L in xx:
                t=L-s
                principal=B(cond.principal_ceil[s,L])
                direct_high=cond.costs(s,L,F(1,2))
                price=principal+low*(-d0*t).exp()+high*(-d1*t).exp()*cond.root(q+(1-q)*(-nu*t).exp())
                assert price.lo>(principal+direct_high[0]+direct_high[1]).hi
                fees[s,L]=F(rnd(price,True,12))
                if places==12:print("endpoint",s,L,rnd(price,True,12))
        gaps=[]
        for left,right,ol,orr in central:
            s,z=(90,105) if left<105 else (105,108)
            for v,o in [(left,ol),(right,orr)]:
                chord=fees[s,s]+(fees[s,z]-fees[s,s])*F(v-s,z-s)
                gaps.append((F(o)-chord,v))
        for left,right,ol,orr in upper:
            gaps+= [(F(ol)-fees[105,left],left),(F(orr)-fees[105,min(right,155)],right)]
        print("gaps",places,"central",float(min(gaps)[0]),"at",min(gaps)[1],
              "at108",float(F('.20123515')-fees[105,108]))
        if places==12:
            print("central",float(min(gaps)[0]))
            assert min(gaps)[0]>F(".0001027719") and F('.20123515')-fees[105,108]>F(".00011519")


if __name__=='__main__':
    verify()
