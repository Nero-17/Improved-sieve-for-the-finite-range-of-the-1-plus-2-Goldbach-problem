"""Finite-parameter comparison of the ordinary alternatives at L=120."""
from fractions import Fraction as Q
from importlib import import_module

base = import_module('r007-center')
B = base.Bound
L, a, b = 120, Q(3,32), Q(65,192)
cuts = [a*v for v in [1,2,Q(11,5),Q(12,5),Q(13,5),Q(14,5),3,Q(16,5),Q(17,5),b/a]]
eg = B('1.78107','1.78108')


def point(v):
    return B(v.numerator)/v.denominator if isinstance(v,Q) else B(v)


def integral_I(v):
    if v<=0:
        return B(0)
    w=point(v/(2+v))
    terms = [point(Q(2,k)*sum((Q(1,j) for j in range(1,k,2)),Q(0))) for k in range(2,21)]
    value=B(0)
    for coef in reversed(terms):
        value=coef+w*value
    return value*w*w+B(0,(base.power(w,21)/(1-w)).hi)


def root(t):
    s=t/a; n=24; limit=s-4
    value=(point(s)-1).log()
    for i in range(n):
        l,r=limit*i/n,limit*(i+1)/n
        w=point((3+r)/(3+l)).log()
        avg=point(r-l)/w-3
        linear=integral_I(l)+(integral_I(r)-integral_I(l))*(avg-point(l))/point(r-l)
        dev=point((r-l)**2/16)
        value+=w*(linear+B(-dev.hi,dev.hi))
    return 2*eg/point(s)*value


def price(l,h,t,linear=True):
    n=32 if linear and (t-l)/a>3 else 1
    out=B(0)
    for i in range(n):
        v=l+(h-l)*i/n; w=l+(h-l)*(i+1)/n
        W=point(w*(t-v)/(v*(t-w))).log()/point(t)
        mass=eg*point(a)*W
        remainder=B(0)
        if linear and (t-v)/a>3:
            avg=point((t-v)/(t-w)).log()/W
            lval=integral_I((t-v)/a-3); rval=integral_I((t-w)/a-3)
            dev=point(((w-v)/a)**2/16)
            remainder=lval+(rval-lval)*(avg-point(v))/point(w-v)+B(-dev.hi,dev.hi)
        out+=mass*(1+remainder)
    # F((t-x)/a) is increasing in x and each superlevel set is an interval.
    P,N=base.positive_negative(point(l*L))
    series=1/(point(l*L).exp()-1)
    maximum=eg*point(a/(t-h))*(1+integral_I((t-h)/a-3))
    return out,maximum*(P+N+series)


def square_rate(x,right):
    v=(B('1.42').log()+(B('.25')-point(x)/2)*L-B(L).log()/2)
    Z=point(a*L)
    v1=(B('1.42').log()+(B('.25')-point(x)/2)*right-B(right).log()/2)
    e=v-Z; e1=v1-point(a*right)
    assert max(0,e.hi,e1.hi)<B(7).log().lo
    K=B('1.63') if L<=120 else B('1.68')
    assert (B(right).log()/2-B('1.42').log()-B('.5')).hi<K.lo
    d0=B('1.45')
    val=d0-2-K+(d0+K+2)*(-d0).exp()
    deriv=1-(d0+K+1)*(-d0).exp()
    minwall=B('1.01') if L<=120 else B('1.08')
    if L<=120:
        d0=B('1.4')
        val=d0-2-K+(d0+K+2)*(-d0).exp()
        deriv=1-(d0+K+1)*(-d0).exp()
    assert deriv.lo>0 and (val-d0*deriv).lo>-minwall.lo
    slope=B('.28337')/2
    constant=B('.28337')*(B('1.42').log()+B('2.1300'))-B(4)/15
    if L>=120:
        assert (slope*B(L).log()-constant-slope-minwall/Z).lo>B('.0105').hi
    else:
        assert 95<=L<=right<=120
        knots=[Q(L)]+[u for u in [Q(100),Q(105),Q(225,2)] if L<u<right]+[Q(right)]
        for l,h in zip(knots,knots[1:]):
            k=point(h).log()/2-B('1.42').log()-B('.5')
            dmax=B('1.42').log()+point(h)/40-point(h).log()/2
            assert dmax.lo>0 and (1-(dmax+k+1)*(-dmax).exp()).hi<0
            wall=dmax-2-k+(dmax+k+2)*(-dmax).exp()
            assert (slope*point(l).log()-constant-slope+wall/point(a*l)).lo>0
    d=B(max(0,e.lo),max(0,e.hi))
    loss=(d-1+(-d).exp())/Z+2*(-Z/2).exp()/Z+1/(Z.exp()-2)
    denominator=B('.28337')*(v+B('2.13'))-B(4)/15-14/ v.exp()-loss
    assert d.hi<B(7).log().lo
    local_volume=B('.740') if L>=120 else B('.741')*(1-2*(-Z/2).exp()/Z)
    return point(x)+2*B('1.78107')*local_volume*denominator/(B('.375')*L)


fees={
    '.476': '.000184538 .002082753 .000752303 .000871512 .000935151 .001039849 .001198112 .001428980 .001645365 .002131163 .000282070',
    '.481': '.000295892 .003469586 .001253360 .001549673 .001652323 .001825265 .002089960 .002500225 .002905836 .003637679 .000483106',
    '.485': '.000431944 .005226311 .001891540 .002449688 .002596678 .002858936 .003231523 .003906680 .004522310 .005624832 .000751646',
}


def compare(rates,sqstart,right=120,override=None):
    # One distinct manual choice may be used for the root and each ordinary block.
    root_rate,*rest=rates
    left=root(Q(root_rate))
    ordinary=left
    prime_errors=B(0)
    rows=fees if override is None else override
    raw_fees=B(rows[root_rate].split()[0])
    for j,(l,h) in enumerate(zip(cuts,cuts[1:])):
        if l>=sqstart:
            break
        fee,err=price(l,h,Q(rest[j]))
        ordinary-=fee
        prime_errors+=err
        raw_fees+=B(rows[rest[j]].split()[j+1])
    if len(set(rest))==1 and point(a*right).hi<(8*B(10).log()).lo:
        # Abel summation on this entire Rosser interval uses D(aL)>0.
        t=Q(rest[0])
        max_cost=eg*point(a/(t-sqstart))*(1+integral_I((t-sqstart)/a-3))
        end_pos,_=base.positive_negative(point(sqstart*L))
        _,neg=base.positive_negative(point(a*L))
        prime_errors=max_cost*(end_pos+1/(point(a*L).exp()-1))+(max_cost-B('.5'))*neg
    knots=[Q('.2625'),Q('.272'),Q('.28125'),b]
    table={x:Q(int(square_rate(x,right).lo*100000),100000) for x in knots}
    for l,h in zip(knots,knots[1:]):
        if h<=sqstart:
            continue
        m=(table[h]-table[l])/(h-l)
        v=table[l]-m*l
        assert v>0 and m<1
        fee=eg*point(a/v)*point(h*(table[l]-l)/(l*(table[h]-h))).log()
        P,N=base.positive_negative(point(l*L))
        err=eg*point(a/(table[h]-h))*(P+N+1/(point(l*L).exp()-1))
        ordinary-=fee
        prime_errors+=err
    # Uninspected end rows for all pieces have the common maximum capacity.
    # Injectivity follows because the sole factor above z, if present, identifies q.
    raw_fees+=B(rows[max(rates,key=Q)].split()[-1])+B('1e-18')
    z=point(a*L).exp()
    endpoints=(B('1.5')/(B('.70')*(z-1))+B('2.25')*point(a*L)/(B('.70')*B('.2'))*B(-L/5).exp()
               +6*point(a*L)*(L+1)/B('.70')*B(-3*L/10).exp()+B('1e-8'))
    net=ordinary-prime_errors-raw_fees-endpoints
    print(rates,sqstart,'main',ordinary.lo,'harmonic',prime_errors.hi,'spectral',raw_fees.hi,
          'square etc',endpoints.hi,'net',net.lo)
    return ordinary-prime_errors-endpoints,raw_fees


if __name__=='__main__':
    print('120 to 125')
    compare(['.481']*6,Q('.2625'),125,{'.481':'.000320235 .003672948 .001321921 .001620650 .001728943 .001906766 .002178443 .002606653 .003031466 .003788901 .000483106'})
    print('120 to 140')
    compare(['.481']*6,Q('.2625'),140,{'.481':'.000385183 .004163180 .001483929 .001792480 .001907905 .002103028 .002394326 .002854897 .003317325 .004205700 .000483106'})
    print('point 120')
    for r in fees:
        compare([r]*6,Q('.2625'))
        compare([r]*7,Q('.28125'))
    compare(['.481','.481','.485','.485','.481','.481'],Q('.2625'))
    print('140 to 155')
    L=140
    compare(['.481']*6,Q('.2625'),155,{'.481':'.000230535 .002822519 .001040796 .001234000 .001275202 .001371456 .001523762 .001751982 .002091329 .002769135 .000320638'})
    for L,row in [(105,'.000566032 .005581959 .001966185 .002403492 .002607383 .003029904 .001898765'),
                  (100,'.000732614 .006736998 .002337765 .002842446 .003112850 .003557664 .003820177')]:
        print(L,'to 120')
        compare(['.481']*6,Q('.2625'),120,{'.481':row})
