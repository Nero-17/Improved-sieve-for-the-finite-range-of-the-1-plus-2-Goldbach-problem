"""Combined low prices from Poisson ordinary coefficients, beta=.35 and two hats."""
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import gcd
from unittest.mock import patch

spectral=import_module("r012-low-window-audit")
base=spectral.old
B,I=base.B,base.I
raw=base.raw
tiny=raw.small
table=raw.table


def fn(z,kind):
    if kind=="atom":
        return z/(1-z)
    if kind=="correction":
        return z*z/(1-z)
    return ((1-z)/(1-2*z)).log()


@cache
def aggregate(x,y,kind):
    if y>2971:
        assert x<=2971 and kind in ("atom","hazard")
        tail=base.high_mass(y)
        if kind=="hazard":
            tail=B(tail.lo,(tail*(1+I(Q(1,5940)))).hi)
        return aggregate(x,2971,kind)+tail
    value=sum((fn(I(Q(1,p)),kind) for p in tiny if x<p<=y),B(0))
    if x>=y or y<=179:
        return value
    stops=sorted({max(x,179),y,*[c for c in table if max(x,179)<c<y]})
    for l,r in pairwise(stops):
        n=table[r][0]-table[l][0]
        mass=I(raw.raw(r,1)-raw.raw(l,1))
        lo,hi=1/B(r),1/B(l+1)
        low=n*fn(B(mass.lo)/n,kind)
        upper=n*fn(lo,kind)+(B(mass.hi)-n*lo)*(fn(hi,kind)-fn(lo,kind))/(hi-lo)
        value+=B(low.lo,upper.hi)
    return value


def survival(x):
    exact=B(1)
    for p in tiny:
        if p<=x:
            exact*=1-I(Q(1,p-1))
    return exact if x<=179 else exact*(-aggregate(179,x,"hazard")).exp()


def polynomial(x,y,degree,side=None):
    terms=[B(1)]+[B(0) for j in range(degree)]
    for p in tiny:
        if x<p<=y:
            for j in range(degree,0,-1):
                terms[j]+=terms[j-1]*I(Q(1,p-1))
    if y>max(x,179):
        mean=aggregate(max(179,x),y,"hazard")
        if side:
            mean=B(mean.lo if side=="low" else mean.hi)
        pp=[B(1)]
        for j in range(1,degree+1):
            pp.append(pp[-1]*mean/j)
        terms=[sum((terms[j-k]*pp[k] for k in range(j+1)),B(0)) for j in range(degree+1)]
    return terms


@cache
def principal(h,i,z,ds):
    inside=polynomial(h,i,max(ds),"high" if len(ds)==1 else None)
    mul=[(-1)**k*sum(((-1)**j*inside[j] for j in range(d+1)),B(0)) for k,d in enumerate(ds)]
    if len(ds)==1:
        return survival(h)*mul[0]
    assert mul[2].lo>=0
    candidates=[]
    for which in ("low","high"):
        outside=polynomial(i,z,len(ds)-1,which)
        candidates.append(sum((p*q for p,q in zip(mul,outside)),B(0)))
    return survival(h)*B(max(c.hi for c in candidates))


def ordinary_rows(physical):
    # Signed principal and positive spectral paths use their physical cap and actual marks.
    paid=[]
    low=base.low
    for j,(idx,l,r,head) in enumerate([(i,Q(physical[i][0]),Q(physical[i][1]),h)
                         for i,h in enumerate([7,7,7,17,23])]+[(5,Q(80),Q(85),13),(5,Q(85),Q(90),23)]):
        entry=physical[idx]
        left,right,z,b=map(Q,entry[:4]); cap=entry[4]
        rows,rt,star=base.coefficients(cap,low.menus[idx],head)
        heads=[p for p in tiny if p<=head]
        omega=len(heads)+5
        log_mod=sum((B(p).log() for p in heads),B(0))+5*B(cap).log()
        rank=lambda n:sum(p<=n for p in tiny)+(table[n][0] if n>179 else 0)
        for k in low.menus[idx]:
            h,i,t,orders=low.shape(k,cap)
            headlog=sum((B(p).log() for p in tiny if p<=h),B(0))
            for outer,d in enumerate(orders):
                if outer>rank(t)-rank(i):
                    continue
                degree=min(d,rank(i)-rank(h))
                omega=max(omega,rank(h)+degree+outer+1)
                upper=headlog+degree*B(i).log()+outer*B(t).log()+I(b*right)
                log_mod=B(max(upper.hi,log_mod.hi))
        assert omega<=13 and log_mod.hi<79
        micro=I(Q("18.42"))
        e=2*(-I(b*left)/2).exp()/I(b*left)
        if b*right>Q("18.42"):
            e=B(max(e.hi,base.audit.rho(micro).hi))
        if idx==5:
            e=base.audit.rho(I(b*left))
        front=B(".002584")-aggregate(71,cap,"correction")
        gap=front-(B(".5")+aggregate(2,cap,"atom")-aggregate(2,cap,"correction")-B(cap).log().log()-B(".261497213"))
        theta=sum((B(p).log() for p in tiny if p<=cap),B(0))
        stops=[179,661,cap] if cap==2971 else [179,cap] if cap>179 else []
        for x,y in pairwise(stops):
            n=table[y][0]-table[x][0]
            theta+=n*(B(n)/I(raw.raw(y,1)-raw.raw(x,1))).log()
        theta=B(2).log()+B(min(theta.lo,2*star.lo))
        V=survival(cap)
        count=I(raw.raw(cap,0))+1
        vals=[]
        for x in (l,r):
            result,cuts,res=base.audit.direct(x,left,right,b,cap,rows,theta,count,star,rt,B(gap.hi)+e,e)
            vals.append(base.audit.floor10(result/V-12*(-I(x)/2).exp()))
        # The pole and cost absorption from the printed proof still hold.
        pole=B(".6")*(1+I(rows[-1][0])*((I(b*right)/B(cap).log()).log()+B(gap.hi)+e)/(2*V))
        assert pole.hi<2
        print("Poisson ordinary",l,r,*vals,"pole",float(pole.hi),"modulus",omega,float(log_mod.hi),flush=True)
        paid.append(tuple(map(str,vals)))
    return paid


def central_rows():
    f=import_module("r011-finite-boolean-four-audit")
    from decimal import Decimal
    switched=((".2075923396",".2052702495"),(".2052702495",".2037621721"),
              (".2037621721",".2027218061"),(".2014919557",".2011164466"))
    rates=list(map(Q,(90,"95.5","100.5",105,108)))
    a,b=I(Q(3,32)),I(Q(65,192))
    for j,(l,r) in enumerate(pairwise(rates)):
        cap=(5822,9547,14938,21382)[j]
        inds=[k for k in range((26,27,28,28)[j],(7,7,8,8)[j]-1,-1) if k not in (22,24)]
        head=(23,23,29,29)[j]
        rows,rt,star=base.coefficients(cap,inds,head)
        f.assumptions(I(l),I(r),cap,inds,head,rows)
        outs=[]
        nets=[]
        for i,x in enumerate((l,r)):
            L=I(x)
            with patch.object(base.audit,"floor10",lambda z:z):
                full=base.central_average(x,l,r,cap,rows,rt,star)
            gain=I(Q(3,7))*I(Q(300,193))*((b-B(".5"))*L).exp()*(I(rows[-1][1])+I(rows[-1][2])*(1+B("1.5")/(b*L))/(b*L))
            out=base.audit.floor10(full+a*L*gain/B("1.484"))
            fee=Decimal(switched[j][i])
            outs.append(out)
            nets.append(out-fee)
        print("Poisson central",l,r,*outs,"minimum",min(nets),flush=True)
        assert min(nets)>Decimal(".00022441")


def exact_359():
    s=spectral.sieve
    # Rational coefficients of the two finite products, in increasing degree.
    def product(xs):
        e=[Q(1)]+[Q(0)]*6
        for n in xs:
            for j in range(6,0,-1):
                e[j]+=e[j-1]/(n-1)
        return e
    wheel=[n for n in range(180,360) if gcd(n,30030)==1]
    assert len(wheel)==33
    tail=product(wheel)
    for composite in (17*17,17*19):
        for j in range(1,7):
            tail[j]-=tail[j-1]/(composite-1)
    e=product(p for p in tiny if p>13)
    exact=[sum((tail[k]*e[j-k] for k in range(j+1)),Q(0)) for j in range(7)]
    with ExitStack() as stack:
        sw=spectral.sw
        stack.enter_context(patch.object(sw,"paper",spectral.radial.data.table))
        stack.enter_context(patch.object(sw,"block",spectral.radial.data.switch_block))
        stack.enter_context(patch.object(sw,"volume",spectral.radial.data.switch_volume))
        approx=s.root_coefficients(359,True)
        for x,r in zip(exact,approx):
            assert Q(r.lo)<=x<=Q(r.hi)
        original=(s.main_coefficient(359,65536,True)*sw.volume(13)/sw.volume(2971)).hi
        with patch.object(s,"root_coefficients",lambda m,use: list(map(I,exact))):
            fresh=(s.main_coefficient(359,65536,True)*sw.volume(13)/sw.volume(2971)).hi
        assert fresh<original
        print("exact 359 principal old,new,difference",original,fresh,original-fresh)


def run():
    physical=[tuple(list(row[:3])+([Q(7,20)] if j<5 else [Q(65,192)])+list(row[4:])) for j,row in enumerate(spectral.sw.rows)]
    with ExitStack() as stack:
        stack.enter_context(base.source.source())
        exact_359()
        stack.enter_context(patch.object(base,"atoms",lambda x,y:aggregate(x,y,"atom")))
        # This path supplies only M to physical(). Its A,C are built independently in base.block().
        stack.enter_context(patch.object(raw.ordinary.d.both,"abc",lambda h,i,z,ds:(principal(h,i,z,tuple(ds)),0,0)))
        stack.enter_context(patch.object(raw.ordinary,"physical_mean",lambda h,i,z,ds,*args:principal(h,i,z,tuple(ds))))
        stack.enter_context(patch.object(spectral.sw,"rows",physical))
        rows=ordinary_rows(physical)
        stack.enter_context(patch.object(spectral,"ordinary_bounds",rows))
        central_rows()
        return spectral.run()

if __name__=="__main__":
    run()
