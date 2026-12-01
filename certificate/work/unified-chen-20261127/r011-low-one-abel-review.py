"""Independent positive chord weights and endpoint replay for the six-row Abel bound."""
from fractions import Fraction as Q
from importlib import import_module
from unittest.mock import patch
from math import isqrt
import sys

common=import_module('r011-low-common-product')
d,m=common.d,common.m
from bounds import I, exp, exp_times, log, log_interval, as_text

def minbox(a,b):return type(a)(min(a.lo,b.lo),min(a.hi,b.hi))
def maxbox(a,b):return type(a)(max(a.lo,b.lo),max(a.hi,b.hi))
def exponential(u):return type(u)(exp(m.lower(u)).lo,exp(m.upper(u)).hi)
def times_exp(u,x):
    u=I(u)
    assert u.lo>=0
    return type(u)(exp_times(m.lower(u),x).lo,exp_times(m.upper(u),x).hi)

new=(('.1921461775','.1920855822'),('.1801063351','.1840275069'),
     ('.1734553600','.1732948584'),('.1680449592','.1717752410'),
     ('.1821369632','.1802415010'),('.1972289704','.2036558665'))
older=(('.191732483504','.191999205190'),('.179718259411','.183891500060'),
       ('.172987595688','.173121092385'),('.167617552603','.171504427487'),
       ('.181700349013','.179962018230'),('.196780341578','.203471200423'))

def independent_shapes(cap):
    primes=tuple(d.local.paper.small)
    permitted=sorted({x for x in (*primes,*common.windows.prefixes,5500,cap) if x<=cap})
    def nearest(x,values):
        return min(values,key=lambda v:(abs(x-v),v))
    def nearest_surd(q,shift,scale,choices):
        q=Q(q)
        unit=2**70
        a=isqrt(q.numerator*unit*unit//q.denominator)
        lo=shift+scale*Q(a,unit)
        if a*a*q.denominator==q.numerator*unit*unit:
            return nearest(lo,choices)
        hi=lo+scale/Q(unit)
        assert nearest(lo,choices)==nearest(hi,choices)
        return nearest(lo,choices)
    rows=[]
    for j in range(29):
        u=8*Q(3,2)**j
        top=nearest(min(u,cap),permitted)
        deep=j>=10
        inner=min(top,nearest_surd(u,0 if deep else 5,1,permitted))
        head=min(inner,nearest_surd(inner,0 if deep else Q(1,2),Q(19,20) if deep else 2,primes))
        shape=head,inner,top,632 if deep else 430
        if shape not in rows:rows.append(shape)
    return tuple(rows)

def run(ix,central_five=False):
    short,u_ramp=Q(3,32),Q(31,96)
    central=ix>=6
    if central_five:
        ends=tuple(map(Q,("90","94","98.5","102","105","108")))
        l,r=ends[ix-6:ix-4]
        b=Q(65,192)
        cutoff=exp(short*(l+Q(5,12)*(r-l)))
        cap=m.lower(cutoff).__floor__()
        assert cap==m.upper(cutoff).__floor__()
        head=23 if ix<=7 else 29
    elif central:
        l=Q(90+3*(ix-6));r=l+3;b=Q(65,192)
        cap=m.lower(exp(short*(l+Q(6,5)))).__floor__();head=23 if ix==6 else 29
    else:
        row=d.grid.parameters[ix]
        l,r,z,b=map(Q,row[:4]);cap,head=row[4:]
    def price(h,i,t,degs):
        if t<=2971:return d.both.abc(h,i,t,degs)
        return (common.physical_mean(h,i,t,degs,common.review.central.s.large_mass(t)),
                *spectrum(h,i,t,degs))
    spectrum=common.physical_spectrum(m.marked,'1')
    menu=(independent_shapes(cap) if central_five
          else common.windows.lower.shapes(cap) if ix<5 else common.windows.numeric(common.review.three_families(),cap))
    if central_five:
        assert menu==import_module('r011-low-single-family').shared_shapes(cap)
    prices=[]
    for h,i,t,code in menu:
        deg=tuple(map(int,str(code)))
        principal,abs_sum,conductor=price(h,i,t,deg)
        costs=tuple(map(d.both.rounded,(m.upper(principal),abs_sum,conductor)))
        prices.append((costs,h,i,t,deg))
    prices.sort()
    if ix==5:prices.pop(0)
    if central and not central_five:prices.pop()
    omega=m.rank(head)+5;logmax=d.grid.b_log_head(head)+5*log(cap)
    for _,h,i,t,ds in prices:
        for j,dd in enumerate(ds):
            if t<=2971 and j>m.rank(t)-m.rank(i):continue
            k=min(dd,m.rank(i)-m.rank(h))
            omega=max(omega,1+m.rank(h)+j+k)
            logmax=maxbox(logmax,d.grid.b_log_head(h)+k*log(i)+j*log(t)+b*r)
    assert omega<=(11 if l<60 else 14 if ix<5 else 16)
    assert logmax.hi<I(100 if central_five else 51 if l<60 else 85 if ix<5 else 128).lo
    coeff=[v[0] for v in prices]
    if central_five:
        # Work directly in the positive z-coordinate. A line is usable iff
        # the intersection of its pairwise lower half-planes meets the range.
        zlo=Q(300,193)*exp(-l/2)*cap
        zhi=Q(300,193)*exp((b-Q(1,2))*r)
        active=[]
        for p,a,c in sorted(set(coeff)):
            slope=(l+r)*a/8+c
            less,more=[Q(0)],[]
            dominated=False
            for pp,aa,cc in coeff:
                s=(l+r)*aa/8+cc
                if s==slope:
                    dominated |= pp<p
                elif s>slope:
                    less.append((p-pp)/(s-slope))
                else:
                    more.append((pp-p)/(slope-s))
            left=max(less)
            right=min(more) if more else None
            if dominated or (right is not None and (right<=left or right<=m.lower(zlo))) or left>=m.upper(zhi):
                continue
            assert left<m.lower(zhi) and (right is None or right>m.upper(zlo))
            active.append((p,a,c))
        coeff=sorted(active)
    p0,a0,c0=coeff[0];pm,am,cm=coeff[-1]
    assert all(p0<=p<=pm and a>=am and c>=cm for p,a,c in coeff)
    v0=log(cap);v1=I(b*r-(r-l)/2)
    scale=Q(300,193)
    assert v0.hi<v1.lo<=v1.hi<I(l/2).lo and v0.lo>I(2).hi
    J=lambda t:I(1)/t+v0/(v0-2)/(t*t)
    shift=I(l/2)-log(Q(300,193))
    slopes=[(l+r)*a/8+c for p,a,c in coeff]
    cells=[]
    for j,(p,a,c) in enumerate(coeff):
        low=max([Q(0)]+[(p-z)/(s-slopes[j]) for (z,_,_),s in zip(coeff,slopes) if s>slopes[j]])
        high=[(z-p)/(slopes[j]-s) for (z,_,_),s in zip(coeff,slopes) if s<slopes[j]]
        if high and min(high)<=low:continue
        u=maxbox(v0,log(low)+shift) if low else v0
        w=minbox(v1,log(min(high))+shift) if high else v1
        if w.hi<=u.lo:continue
        assert w.lo>u.hi
        cells.append((u,w,p,a,c))
    cells.sort(key=lambda item:item[0].lo)
    assert cells[0][0]==v0 and cells[-1][1]==v1
    assert all(x[1]==y[0] for x,y in zip(cells,cells[1:]))
    if central:
        correction=I('1.52')/(cap*v0)
    else:
        s=m.scalar(2,cap)
        correction=Q('.002584')-m.scalar(71,cap)[4]-m.lower(Q(1,2)+s[0]-s[5]-log_interval(v0)-Q('.261497213'))
    ey=2*exp(-b*l/2)/(b*l)
    if b*r>Q('18.42'):ey=maxbox(ey,I('.12')*Q('18.42')*exp(Q('-9.21')))
    if ix>=5:ey=Q('.12')*b*l*exp(-b*l/2)
    root,_,star=price(head,cap,cap,(5,))
    theta=(I(cap)-Q('1.95')*exponential(v0/2) if central else
           log(2)+2*d.local.capped_refund(head,cap,Q(1),Q(0)))
    residual=maxbox(I(0),2*I(star)-a0*theta-c0*(theta/v0+I(cap)/(v0*(v0-2))))
    V=I('.742')/v0 if central else d.local.paper.volume(cap)
    if central:
        start=u_ramp*r-(r-l)/2
        assert v0.hi<I(start).lo
        marked=min([pm]+[p for _,w,p,_,_ in cells if w.hi>=I(start).lo])
        rho=lambda k:Q('.12')*k*exp(-k/2)
        refund=marked*(1-u_ramp*log(b/u_ramp)/(b-u_ramp))-p0*(rho(b*l)+rho(u_ramp*l))
        kap=2*I(1)/(exponential(v0/2)*v0)
        real_volume_lower=I('.74100596')*exponential(-kap)/v0
        assert (real_volume_lower*(short*l)/Q('1.484')).lo>I('.47' if central_five else '.48').hi
        if central_five:
            width=(b-u_ramp)*l
            spectral_refund=times_exp(scale*(I(am)+I(cm)/(b*r))
                                     *(1-(1-exp(-width))/width),(b-Q(1,2))*r)
            assert spectral_refund.lo>0
            refund+=spectral_refund
            pole=Q('0.6')*(1+(pm*(log_interval(I(b*r)/v0)+correction+ey)
                 +p0*(maxbox(I(0),log_interval(I(short*r)/v0))+kap+correction))/(2*real_volume_lower))
            square=(Q(9,64)*correction+12*exp(Q('-.3')*l)+Q('.22')*exp(Q('-.2')*l)
                   +I(3*l)/(4*(exp(u_ramp*l)-1)))/real_volume_lower+Q("1e-8")
            assert pole.hi<I(2).lo and square.hi<I('.00007').lo
    for idx,t in enumerate((l,r)):
        delta=(t-l)/2
        price=p0*(log_interval(I(b*t)/v0)+correction+ey)
        for u,w,p,a,c in cells:
            width=w-u;U,W=exponential(u),exponential(w)
            left=(W-(width+1)*U)/width;right=((width-1)*W+U)/width
            assert min(left.lo,right.lo)>0
            price+=I(p-p0)/(1-I(1)/U)*log_interval((w+delta)/(u+delta))
            price+=times_exp(scale*((a-am)*(W-U)+(c-cm)*(left/(u+delta)+right/(w+delta))),-l/2)
        price+=times_exp(scale*cap*(a0-am+(c0-cm)*J(v0+delta)),-l/2)
        price+=times_exp(scale*(am+cm*J(I(b*t))),(b-Q(1,2))*t)
        price+=I(pm-p0)/(1-exponential(-v1))*log_interval(I(b*t)/(v1+delta))+times_exp(scale*residual,-t/2)
        num=root-price/2
        assert num.lo>0
        out=num/V-12*exp(-t/2)
        if central:
            extra=p0*(maxbox(I(0),log_interval(I(short*t)/v0))+kap+correction)
            extra+=times_exp(scale*(a0+c0*(1/(short*t)+Q(3,2)/(short*t)**2)),(short-Q(1,2))*t)
            out=((out-Q('.000070000001'))*V+(refund-extra)/2)*short*t/Q('.742')
            frozen=tuple(map(Q,('.2089453831','.2039548907') if l<105 else ('.2014851661','.2010825331')))
            sw=frozen[0]+(frozen[1]-frozen[0])*(t-(90 if l<105 else 105))/(15 if l<105 else 3)
            print('central',l,t,as_text(out,False,12),'net',as_text(out-sw,False,12),'cells',len(cells))
            if central_five:
                rounded=(('.2108086504','.2091885865'),('.2087657605','.2064702059'),
                         ('.2066031554','.2058593225'),('.2054073101','.2045424340'),
                         ('.2036984105','.2024024123'))[ix-6][idx]
                assert out.lo>I(rounded).hi
                assert (I(rounded)-sw).lo>I('.00035276').hi
            else:
                assert (out-sw).lo>I('.00012120').hi
            continue
        assert out.lo>I(new[ix][idx]).hi and Q(new[ix][idx])>Q(older[ix][idx])
        print(l,t,as_text(out,False,12),'cells',len(cells),'support',omega,as_text(logmax,True,4))

if __name__=='__main__':
    with common.pricing(kind='compact',marks='tanall'),patch.object(
            common.review.central.s,'rank_bounds',lambda x:common.review.alternative_rank(x,'dusart','prefix')):
        if sys.argv[1:]==['--five']:
            for ix in range(6,11):run(ix,central_five=True)
        else:
            for ix in range(12):run(ix)
