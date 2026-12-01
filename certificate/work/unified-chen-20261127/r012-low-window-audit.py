"""Two hats on each finite low switched row. Recompute the principal, collision and continuous net."""
from contextlib import ExitStack
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction as Q
from importlib import import_module
from itertools import pairwise
from unittest.mock import patch
import sys

radial=import_module("r011-low-radial-tangent-audit")
fourth,ordinary=radial.fourth,radial.ordinary
sw,B,I=radial.switch,radial.B,radial.rational
sieve=radial.rows
old=import_module("r011-finite-boolean-audit")
ordinary_bounds=((".1840577563",".1924713643"),(".1732238410",".1846012784"),(".1699830086",".1698769342"),
                 (".1619621637",".1659031562"),(".1821899086",".1824216942"),(".1938082610",".2008408793"),
                 (".2016409920",".2014088406"))


def spectrum(l,r,z,b,cap,marks,modes,gate,windows):
    left,right,low,beta=map(I,(l,r,z/r,b))
    upper=1-2*beta
    mids=[low] + ([low+I(gate)*(upper-low)] if windows==2 else [])+[upper]
    outputs={mode:[B(0),B(0)] for mode in modes}
    cutoff=8*B(10).log()
    rho_at_cut=sw.rho(cutoff)
    assert rho_at_cut.hi<B(".000222").lo
    for xi,eta in pairwise(mids):
        assert (eta*left).lo>B(9).hi and (left*eta).lo>(left*xi).hi
        if xi is low:
            assert (xi*right).hi<=I(z).hi+Decimal("1e-34")
        F=fourth.fourth_moment(left,beta,xi)
        for mode in modes:
            if mode=="new": error=sw.arithmetic.larger(2*(-eta*left/2).exp()/(eta*left),rho_at_cut)+rho_at_cut
            elif mode=="flat":
                needed=sw.arithmetic.larger(2*(-eta*left/2).exp()/(eta*left),rho_at_cut)+rho_at_cut
                assert needed.hi<B(".002").lo
                error=B(".002")
            elif mode=="easy": error=sw.rho(eta*left)+B(".000222")
            elif mode=="edge": error=sw.rho(eta*left)+(B(0) if xi is low else sw.rho(xi*left))
            else: error=sw.rho(eta*left)+sw.rho(xi*left)
            H=(eta/xi).log()+error
            for k,L in enumerate((left,right)):
                main=marks[0]*(-L/2).exp()
                other=marks[1]*(-(1-eta)*L/2).exp()/sw.root(2)
                outputs[mode][k]+=3*sw.volume(13)*F*L*sw.root(H)*(main+other)/(2*sw.volume(cap))
    return outputs


def chord(lo,hi,sl,sr,l,r,sq):
    # Interpolate O affinely in L and S affinely in exp(-L/8).
    ol,orr=map(B,(lo,hi))
    h=I((r-l)/8)
    w=1-(-h).exp()
    ds=sr-sl
    do=orr-ol
    v=[(ol-sl).lo,(orr-sr).lo]
    where="end"
    if do.lo>0 and ds.lo>0:
        z=h*ds/(do*w)
        if z.lo>1 and z.hi<h.exp().lo:
            t=z.log()/h
            v.append((ol-sl+do*t-ds*(1-1/z)/w).lo)
            where=f"{float(t.lo):.5f}"
        else:
            assert z.hi<1 or z.lo>h.exp().hi
    elif ds.hi<0:
        # A concave difference attains its minimum at an endpoint.
        pass
    else:
        assert do.hi<0 and ds.lo>0
    return min(v)-Decimal(sq)-Decimal("1e-12"),where


def run(windows=2,gate=Q(2,3)):
    modes=("new","flat","easy","edge","old")
    data=radial.data
    caplist=[179,661,2213,2971,8000,32768,65536]
    innercount=[13,22,45,83,118,179,359]
    endpoints=list(map(Q,("42.83",52,60,68,73,80,85,90)))
    allcost={name:[] for name in modes}
    with ExitStack() as stack:
        stack.enter_context(patch.object(sw,"paper",data.table))
        stack.enter_context(patch.object(sw,"block",data.switch_block))
        stack.enter_context(patch.object(sw,"volume",data.switch_volume))
        for j,(l,r) in enumerate(pairwise(endpoints)):
            info=sw.rows[min(j,5)]
            z,b=map(Q,info[2:4]);cap=info[4]
            inner,last=innercount[j],caplist[j]
            assert inner<=cap<=last and B(last).log().hi<(B(".158")*I(l)).lo
            gap=Q((sw.harmonic(cap)-I(z).log()-B(".26157")).lo)
            if j>=5:
                sw.last_radial.gap=gap
                sw.last_radial.monotone_ramp.cache_clear()
                ramp,unit_ramp=sw.last_radial.monotone_ramp()
            else:
                ramp=sw.radial.kernel["pair_error"](l,r,b*l,b*r,z,gap)
                short_mass=sw.radial.log(((1-2*b)*r+Q(1,5))/z)+sw.radial.kernel["rho"]((1-2*b)*l+Q(1,5))-gap
                unit_ramp=ramp/short_mass
            ratio=sieve.main_coefficient(inner,last,True)*sw.volume(13)/sw.volume(cap)
            main=[ratio*radial.radial(x,b,z,gap) for x in (l,r)]
            extra=ratio*sw.enclosed(ramp)
            x=(1-2*b-z/r)/b
            collision=sw.shifted(cap,last)[2]*sw.enclosed(sw.radial.log(1+x)/(1+x/2)/(4*b)+unit_ramp)/sw.volume(cap)
            form=(max(v.hi for v in main)+extra.hi)*I(r/(z*(cap-1))).exp().hi
            assert form<Decimal(".5")
            marks=[sieve.positive_coefficient(inner,last,Q(9,2)/l,mode) for mode in ("flat","decaying")]
            spec=spectrum(l,r,z,b,cap,marks,modes,gate,windows)
            assert l/8>=2+Q(7,2)*(1-2*b)/b and b*(b-Q(1,8))*l>2*b-Q(1,8)
            print("components",l,"unramped principal",*[float(x.hi) for x in main],
                  "ramp",float(extra.hi),"collision",float(collision.hi),
                  "spectral",*[float(x.hi) for x in spec["new"]])
            for k in modes:
                end=[B((main[n]+extra+collision+spec[k][n]).hi.quantize(Decimal("1e-10"),rounding=ROUND_CEILING)) for n in (0,1)]
                net,w=chord(*ordinary_bounds[j],*end,l,r,info[7])
                print(k,l,*[e.hi for e in end],net,w)
                allcost[k].append(net)
        print("full minimum",[(k,min(v)) for k,v in allcost.items()])
    return allcost

if __name__=="__main__":
    modes=run(1 if "--one" in sys.argv else 2)
    if "--one" not in sys.argv:
        assert min(modes["new"])>Decimal(".00020958")
