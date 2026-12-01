"""Directed positive generating-function bound for the ordinary sieve."""
from fractions import Fraction as Q
from importlib import import_module
from math import isqrt

ordinary = import_module("r008-middle-ordinary")
B, point = ordinary.B, ordinary.ordinary.point
primes = [p for p in range(2,252) if all(p%d for d in range(2,isqrt(p)+1))]
groups = (11,13,17,19,23,31,43,67,107,167,251)
rounded_groups=(
    ("584.42","7.901","1.26709"),("488.68","8.619","1.34402"),
    ("367.93","9.194","1.40284"),("279.49","9.734","1.45547"),
    ("210.49","10.198","1.49895"),("299.94","10.940","1.53343"),
    ("278.46","11.823","1.59272"),("246.23","12.947","1.66164"),
    ("193.09","14.378","1.74286"),("96.15","15.588","1.84094"),
    ("58.16","16.760","1.91740"))
a, cut = B(3)/32, B(21)/80


def minimum(x,y):
    return B(min(x.hi,y.hi))


def cosh(s):
    return (s.exp()+(-s).exp())/2


def sinh(s):
    return (s.exp()-(-s).exp())/2


def uniform_large_r():
    """Price the odd support above 251 at two cuts already in the ordinary table."""
    def abel_tail(x,theta_floor):
        v=B(x).log(); C=B("1.2762"); r=v/(v+2)
        test=(1+C/v)/(x*x*v*v)-4/(x*x*x*v)
        integral=((1+r*r)/2+C/v*(1+r*r*r)/2)/(x*v*v)-4/(2*x*x*(v+B(".5")))
        return B(".171025")*(B("1.002")*integral+test*(B("1.002")*x-theta_floor))
    def e(v):
        return (B(".00136")+14*(1+v/2)*(-v/2).exp()+64*(-v).exp())/(2*B(".171"))
    def odd(u):
        d=B(251).log()
        lower=B(".5")-e(u-d);assert lower.lo>0
        pair=minimum(B(".5")+e(u-2*d),1+64*(-(u-2*d)).exp()/B(".171"))
        return B(".5")+e(u)-B(".528")*lower+B(".529")*B(".529")*pair/2
    table=[p for p in range(2,942) if all(p%d for d in range(2,isqrt(p)+1))]
    for x,floor in ((251,232),(941,901)):
        assert sum((B(p).log() for p in table if p<=x),B(0)).lo>floor
    total,far=abel_tail(251,232),abel_tail(941,901)
    assert total.hi<B(".000022").lo and far.hi<B(".000004").lo
    for left,rate in ((108,B(".475")),(155,B(".477"))):
        near_price=odd(rate*left-3*B(941).log())
        far_price=odd((rate-3*a)*left)
        if left==108:
            gap=(rate-cut)*left-3*B(941).log()
            assert gap.lo>2
            near_price-=(B(1)/75-B("1.256")*(-gap).exp()/(cut*left))/B(".171025")
            assert near_price.hi<B(".27").lo and far_price.hi<B(".49").lo
        else:
            assert far_price.hi<B(".318").lo
        assert far_price.lo>near_price.hi and near_price.lo>0
        bill=near_price*total+(far_price-near_price)*far
        print("uniform tail",left,"majorants for mass",total.hi,far.hi,
              "densities",near_price.hi,far_price.hi,"cost",bill.hi)
        assert bill.hi<B(".000007").lo


def prime_ratio(u):
    return (1+B("1.2762")/u)/u


def upper_exp_harmonic(w,b,degree,error):
    if degree==0:
        return (b/w).log()+error
    degree=B(degree)
    length=b-w
    e=(-degree*length).exp()
    # Chord for 1/u on [w,b], integrated against exp(-degree*(u-w)).
    return ((1-e)/degree/w
            -(1-(1+degree*length)*e)/(degree*degree*w*b)+error)


def masses():
    factors = B(1); seen=Q(0); harmonic=Q(0)
    rows = []
    # The same relaxed label is available at all three finite rows and from 155.
    label=B(".7397")/B(".9987")
    tmp=[]; endpoints=iter(groups); end=next(endpoints)
    for rank,p in enumerate(primes,1):
        harmonic+=Q(1,p)
        if p>=11:
            g=Q(1,p-1); A=3*label/factors
            M=point(rank-4-2*min(1,seen))
            v=point(g)*A
            mass=M*(-A).exp()*(1-(-v).exp())/v
            tmp.append((mass,A/(1-point(g)),harmonic))
            seen+=g
            if p==end:
                rows.append((sum((v[0] for v in tmp),B(0)),
                             B(max(v[1].hi for v in tmp)), point(tmp[0][2])))
                tmp=[]
                end=next(endpoints,None)
        if p>2:
            factors*=point(Q(p-2,p-1))
    rounded=[]
    for (m,d,h),(weight,loss,harm) in zip(rows,rounded_groups):
        weight,loss,harm=B(weight)/1000000,B(loss),B(harm)
        assert m.hi<weight.lo and d.hi<loss.lo and h.lo>harm.hi
        rounded.append((weight,loss,harm))
    return rounded


def estimate(left,right,level,high=False):
    if high:
        k,Y=B(".9987"),B(".7397")
    else:
        k,Y=map(point,ordinary.publication.published(left,right,Q(3,32)))
        assert (Y/k-B(".7397")/B(".9987")).lo>0
    t=B(level)/k
    ordinary.high.check_log_saving(k)
    w=(t-cut)*left/3; b=a*left
    assert w.lo>7 and (b-w).lo>0
    err=2*(-w/2).exp()/w
    if high:
        assert err.lo>B(".000445").hi
        delta=B(".000222")
    else:
        assert (a*right).hi<(8*B(10).log()).lo
        delta=2*(-a*right/2).exp()/(a*right)
    small=prime_ratio(w)
    h0,hhalf,h2=(upper_exp_harmonic(w,b,j,err) for j in (0,".5",2))
    parts=[B(0) for _ in range(4)]
    high_derivs=[B(0) for _ in range(5)]
    for mass,D,hr in masses():
        U=t*left-D
        qlow=U-2*b-4
        assert (qlow-b).lo>0 and b.lo>10
        S=(a*right).log()+B(".261498")+delta-hr
        assert S.lo>0
        C=cosh(S)-1-S*S/2
        root_and_tag= (B("1.002")/U*(1+1/(U-4))+1/(2*b))
        priority= (D-w).exp()
        three=priority*(small*small/2+small*h2)+minimum(h0*h0,priority*hhalf*hhalf)/2
        three=three if high else minimum(S*S/2,three)
        single=((cut-t)*left+D).exp()*prime_ratio(cut*left)
        pb=prime_ratio(b)
        root3=((3*a-t)*left+D).exp()*pb*pb*pb/6
        smallq=B(-4).exp()*prime_ratio(qlow)*pb*pb/4
        low_n=(-U/2).exp()
        parts[0]+=mass*(single+root3+smallq+low_n)
        parts[1]+=mass*root_and_tag*C
        parts[2]+=mass*three/(2*qlow)
        if high:
            derivatives=(C,sinh(S)-S,cosh(S)-1,sinh(S),cosh(S))
            for j,c in enumerate(derivatives):
                high_derivs[j]+=mass*root_and_tag*c
    parts[3]=B(".000009") if high else B(".000007")
    support=sum(parts,B(0))
    prefactor=15*a*left/Y
    common=B(".600001")+B(50)/193*(t*left+B(105).log()/2)
    scale=prefactor*(common-B(200)/193)*((t-B(".5"))*left).exp()
    other=prefactor*common*(64*((2*a-B(".5"))*left).exp()+(-B(left)/2).exp()+((cut-B(".5"))*left).exp())
    other+=48*a*left/Y*((3*left*left+30*left+50)*((t-1)*left).exp()
                       +B(left)/4*((t+B(65)/192-1)*left).exp())
    other+=40*a*left*left/Y*B(-left).exp()
    print("support components per million",left,*(round(float(v.hi*10**6),7) for v in parts))
    print("support, full price",left,support.hi,(scale*support+other).hi)
    if high:
        demanded=[((high_derivs[j]/high_derivs[0]).log()/B(j)).exp() for j in range(1,5)]
        print("Taylor coefficient exponents",*(float(v.hi) for v in demanded))
        return t,parts,scale,high_derivs,other
    return support,scale*support+other,B(".5")-t-2/B(left)


def middle_bands():
    cases=(
        (108,120,".475",".17328540119037",".02606551210922",
         ".01397987916605",".01250427047666",".201076359",".199797429"),
        (120,140,".477",".17733554518",".02584687969",
         ".01213887976",".01026061190",".199797429",".199797429"),
        (140,155,".477",".17867579733",".02563508983",
         ".01031675127",".00919291726",".199797429",".199797429"))
    for left,right,level,main,ramp,wall0,wall1,sw0,sw1 in cases:
        support,fee,beta=estimate(left,right,level)
        fees=(fee,fee*(-beta*(right-left)).exp())
        lower=[B(main)+B(ramp)+B(wall)-f-B("1e-11")
               for f,wall in zip(fees,(wall0,wall1))]
        print("ordinary endpoints",*(v.lo for v in lower))
        print("net endpoints",*((v-B(c)).lo for v,c in zip(lower,(sw0,sw1))))
        assert all((v-B(c)).lo>B(".00015").hi for v,c in zip(lower,(sw0,sw1)))


def high_band():
    t,parts,scale,derivatives,secondary=estimate(155,155,".477",high=True)
    reserve=B(".00000001541")
    assert (secondary+B("1e-13")+B("1e-18")).hi<reserve.lo
    for j in range(1,5):
        assert (derivatives[j]/derivatives[0]).hi<point(Q(11,4)**j).lo
    p=B(11)/4; L=B(155); decay=B(".5")-t
    high=scale*parts[1]
    rest=scale*(parts[0]+parts[2]+parts[3])
    peak_degree=p+2
    peak=(peak_degree*(peak_degree/(L*decay)).log()-peak_degree+L*decay).exp()
    assert (L*decay).lo>3
    wall=B("1.35628518758")
    positive=155*(high*peak+rest)-wall
    assert positive.lo>0
    stop=320
    costs=[positive/x+B(".0000000067607090")*x*x for x in (155,stop)]
    ratio=B(stop)/L
    costs.append((high*((p+1)*ratio.log()).exp()+rest*ratio*ratio)*(-decay*(stop-155)).exp())
    assert (B(stop)*decay).lo>(p+1).hi
    costs=[c+reserve for c in costs]
    base=B(".1784366551621")+B(".02552364")-B("1e-17")
    net=base-B(max(c.hi for c in costs))
    print("three subtracted costs",*(v.hi for v in costs))
    print("155--4600 ordinary lower",net.lo,"minus 120 switch",(net-B(".199797429")).lo)
    assert net.lo>B(".2011467499").hi


if __name__=="__main__":
    uniform_large_r()
    middle_bands()
    high_band()
