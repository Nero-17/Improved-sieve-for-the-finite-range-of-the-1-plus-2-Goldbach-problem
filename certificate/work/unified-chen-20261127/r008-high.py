"""Ordinary GRH charge from four prime-divisor thresholds; no smooth-number grid."""
from importlib import import_module
from math import isqrt
from fractions import Fraction as Q

B=import_module('r007-center').Bound
a,b,level,k=B('.0925'),B('.305'),B('.481'),B('.99889')
t=level/k


def threshold_density(L,loss,order=5,physical_rate=t):
    ell=physical_rate*L-loss
    assert ell.lo>35
    harmonic=B(0)
    for j in range(1,order):
        limit=(a if 2*j<order else b)*L/ell
        limit=B(max(limit.hi,(B(j)/order).hi))
        ratio=(1-B(23)/ell)/limit
        if ratio.lo>1:
            harmonic+=ratio.log()
    # Both harmonic endpoints are >= exp(aL); empty intervals contribute zero.
    eta=B('.24')*a*L*(-a*L/2).exp()
    return B('.5041')-B('.4905')*(harmonic/(order-1)-eta)+B('.000001')


def finite_mass(cap,label=k):
    ps=[p for p in range(2,cap+1) if all(p%v for v in range(2,isqrt(p)+1))]
    volume=B(1)
    wheel=B(1)
    mass=B(0)
    seen=B(0)
    maxloss=B(0)
    for idx,p in enumerate(ps):
        if p<=19:
            wheel*=1-B(1)/p
        if p>=11:
            g=B(1)/(p-1)
            m=idx-3-2*B(min(1,seen.lo))
            loss=3*B('.7397')/(label*volume)
            avg=(1-(-g*loss).exp())/(g*loss)
            mass+=wheel*m*(-loss).exp()*avg
            maxloss=B(max(maxloss.hi,(loss/(1-g)).hi))
            seen+=g
        if p!=2:
            volume*=1-B(1)/(p-1)
    return mass,maxloss


def tail(r):
    s=B(r).log()
    ratio=s/(s+2)
    d=(1-B(-2).exp())/2
    moment2=1-(1-ratio*ratio)*d
    moment3=1-(1-ratio*ratio*ratio)*d
    # Partial summation of 1/(p² log p), then the chord on [0,2].
    if r<=251:
        number=sum(all(p%j for j in range(2,isqrt(p)+1)) for p in range(2,r+1))
        endpoint=number*s/r
    else:
        endpoint=B(1)
    coeff=B('1.256')*(B('1.256')*(2*moment2+moment3/s)-endpoint)
    return B('.171025')*coeff/(r*s*s)


def audit(lo,cap,order=5,outer=1009):
    L=B(lo)
    small,shift=finite_mass(cap)
    assert shift.hi<15 if cap<=59 else shift.hi<24
    first=threshold_density(L,shift,order)
    second=threshold_density(L,3*B(outer).log(),order)
    support=small*first+tail(cap)*second+tail(outer)
    pref=6*a*L*B('2.5')/B('.7397')*(B('.600001')+B(50)/193*(t*L+B(105).log()/2))
    ordinary=pref*(support*((t-B('.5'))*L).exp()+64*((2*a-B('.5'))*L).exp()
                   +(-L/2).exp()+((b-B('.5'))*L).exp())+B('1e-13')
    switched=B('.004824261')*(L/250)*(L/250)*(-(B('.5')-B('.460')/k)*(L-250)).exp()
    budget=B('.00837728')+B('.93634')/L-B('.00004675')-B('.000336286')-B('.000004')-switched
    print(lo,cap,order,'small cap mass',small.hi,'label loss',shift.hi,
          'density',first.hi,second.hi,'weighted support',support.hi,
          'ordinary',ordinary.hi,'budget',budget.lo,'left margin',(budget-ordinary).lo)


def pos(x):
    return B(max(0,x.hi))


def parity_polygon(w):
    return B('.52')+B('.07')*pos(20-w)+B('.16')*pos(6-w)+B('1.05')*pos(3-w)


def check_parity_polygon():
    delta=B('.171')
    root_product=B(1)
    for p in (2,3,5,7,11,13,17,19):
        root_product/=1-(-B(p).log()/2).exp()
    for name,values in [('odd',(0,2)),('thirty',(2,3,5)),('twohundredten',(5,6,8)),
                        ('full',(8,13)),('mobius',(13,20))]:
        for v in values:
            u=B(v)
            if name=='odd':
                bound=(1+(-u).exp())/(2*delta)
            elif name=='thirty':
                bound=(B(8)/30+2*(-u).exp())/delta
            elif name=='twohundredten':
                bound=(B(48)/210+4*(-u).exp())/delta
            elif name=='full':
                bound=1+64*(-u).exp()/delta
            else:
                bound=(1+64*(-u).exp()/delta+1/(4345*delta*delta)
                       +root_product/delta*(-u/2).exp())/2
            assert bound.hi<parity_polygon(u).lo


def moment_envelope(lo,hi,x0,x1,loss,removed,global_scale,rate=level,label=k,chord=False):
    t=rate/label
    def width(x):
        if x.hi==0:
            return a
        return B(min(a.lo,((rate-x)/(3*label)).lo),min(a.hi,((rate-x)/(3*label)).hi))
    widths=[width(x0),width(x1)]
    Bmin=widths[1]*lo
    e0=B('.12')*Bmin*Bmin*(-Bmin/2).exp()
    ehalf=B('.12')*(Bmin/2)*(Bmin/2)*(-Bmin/4).exp()
    assert (1-removed+e0).hi<0
    mass=B(1) if global_scale else 1+(1-removed+e0)/(widths[0]*hi)
    first=B('1.002')+2/(Bmin*Bmin)
    hinge=B('.25')+(ehalf+e0)/Bmin+2*(-Bmin/2).exp()/(Bmin*Bmin)
    weights=(pos(mass-first+hinge),pos(first-2*hinge),hinge)
    points=list(zip([x0,x1],widths))
    declining_width=widths[0].lo>widths[1].hi
    def ratio_at(points):
        return B(min(((t-x-loss/lo)/w).lo for x,w in points))
    max_order=ratio_at(points)
    residual= (-Bmin).exp()/(B('.171')*Bmin)
    def per_order(selected):
        ratio=ratio_at(selected)
        def log_cofactor(n):
            test=points if declining_width and n>=6 else selected
            return B(min(((t-x-n*w/2)*length-loss).lo for x,w in test
                         for length in ([lo] if global_scale else [lo,hi])))
        row=[B(1)]
        payment=B(0)
        estimates=[parity_polygon(log_cofactor(0))]
        for j in range(1,6):
            if max_order.lo<=j-1:
                break
            nxt=[B(0) for _ in range(2*j+1)]
            for i,count in enumerate(row):
                factor=count/(ratio-B(i)/2)
                payment+=factor*residual
                for shift,c in enumerate(weights):
                    nxt[i+shift]+=factor*c
            row=nxt
            estimates.append(payment+sum(w*parity_polygon(log_cofactor(i)) for i,w in enumerate(row)))
        return estimates
    if not chord:
        return B(min(v.hi for v in per_order(points)))
    assert x0.lo>0 and (loss/lo-rate*(1/label-1)).lo>0
    # For fixed atom masses and fixed order, the upper function is convex and nondecreasing.
    widths_log=(x1/x0).log()/(x1-x0)
    left_mass=(x1*widths_log-1)/2
    right_mass=(1-x0*widths_log)/2+B('.12')*x0*lo*(-x0*lo/2).exp()
    return B(min((left_mass*left+right_mass*right).hi
                 for left,right in zip(per_order(points[:1]),per_order(points[1:]))))


def moment_audit(lo,hi,cap=127,subdivisions=2,global_scale=False,rate=level,label=k,log_saving=0,odd_tail=False,chord=False,report=False):
    check_parity_polygon()
    ll,rr=B(lo),B(hi)
    t=rate/label
    natural=rate-3*label*a
    xs=[a]+[a+(natural-a)*i/subdivisions for i in range(1,subdivisions+1)]
    xs.extend(natural+(b-natural)*i/subdivisions for i in range(1,subdivisions+1))
    ps=[p for p in range(2,cap+1) if all(p%j for j in range(2,isqrt(p)+1))]
    bins=[n for n in ([17,43] if global_scale else [11,13,17,31,59]) if n<cap]+[cap]
    previous=10
    support=B(0)
    def price(lower,loss):
        removed=B('1.57')+sum(B(p).log()/p for p in ps if 2<p<=lower)
        charge=moment_envelope(ll,rr,B(0),B(0),loss,removed,global_scale,rate,label)
        for x,y in zip(xs,xs[1:]):
            if chord:
                charge+=moment_envelope(ll,rr,x,y,loss,removed,global_scale,rate,label,True)
            else:
                harm=(y/x).log()/2+B('.12')*x*ll*(-x*ll/2).exp()
                charge+=harm*moment_envelope(ll,rr,x,y,loss,removed,global_scale,rate,label)
        return charge
    for end in bins:
        begin=next(p for p in ps if p>previous)
        mass,loss=finite_mass(end,label)
        rowmass=mass-finite_mass(previous,label)[0]
        contribution=rowmass*price(begin,loss)
        support+=contribution
        if report:
            print('last prime range',begin,end,'support times 10^6',(contribution*1000000).hi)
        previous=end
    finite=support
    short_tail=price(cap,3*B(1009).log())
    support+=tail(cap)*short_tail
    if odd_tail:
        coef=B(min(B('.5041').hi,threshold_density(ll,3*B(5003).log(),5,t).hi))
        assert (t*ll-3*B(100003).log()).lo>35
        assert coef.lo>short_tail.hi
        support+=(coef-short_tail)*tail(1009)+(B('.5041')-coef)*tail(5003)+B('.4959')*tail(100003)
    else:
        support+=tail(1009)
    if report:
        print('last prime above',cap,'support times 10^6',((support-finite)*1000000).hi)
    pref=6*a*ll*B('2.5')/B('.7397')*(B('.600001')+B(50)/193*(t*ll+B(105).log()/2))
    main_pref=pref-6*a*ll*B('2.5')/B('.7397')*B(50)/193*log_saving
    if log_saving:
        assert log_saving==4
        check_log_saving(label)
    ordinary=main_pref*support*((t-B('.5'))*ll).exp()+pref*(64*((2*a-B('.5'))*ll).exp()
                   +(-ll/2).exp()+((b-B('.5'))*ll).exp())+B('1e-13')
    if lo>=250:
        switched=B('.004824261')*(ll/250)*(ll/250)*(-(B('.5')-B('.460')/k)*(ll-250)).exp()
        budget=B('.00837728')+B('.93634')/ll-B('.00004675')-B('.000336286')-B('.000004')-switched
    elif lo>=200:
        assert hi<=250 or global_scale
        scale=B(1)
        for _ in range(6):
            scale*=ll/200
        switched=scale*(B('.004122789')*(-(B('.5')-B('.460')/k)*(ll-200)).exp()
                        +B('.0017154')*(-B('.1525')*(ll-200)).exp())
        budget=B('.00837728')+B('.93634')/ll-B('.000384')-B('.000336286')-switched
    else:
        budget=B(0)
    print('three atoms',lo,hi,cap,subdivisions,'support',support.hi,
          'ordinary',ordinary.hi,'budget',budget.lo,'left margin',(budget-ordinary).lo)
    return ordinary


def check_log_saving(label):
    V=B(1)
    G=B(0)
    moment=B(0)
    ps=[n for n in range(2,56) if all(n%v for v in range(2,isqrt(n)+1))]
    for i,r in enumerate(ps[1:],1):
        g=B(1)/(r-1)
        if r>=11:
            mass=i-3-2*B(min(1,G.hi))
            average=B(r).log()-3*B('.7397')/(label*V)+moment/mass
            assert average.hi < -4
            G+=g
            moment+=(1-g)*B(r).log()
        V*=1-g
    assert B(59).log().lo>4


def high_head(lo,hi,rate=level,head_fraction=B(99)/128):
    cut=rate-3*a
    length=B(hi)
    T=head_fraction*B(5)/16*a*length/B('.7397')
    assert T.lo>1
    def primitive(x):
        return (x/(rate-x)).log()/(rate*rate)+1/(rate*(rate-x))
    e=B('.24')*(cut*lo)*(-(cut*lo)/2).exp()
    # Their product divides N, and each omitted prime is at least N**cut.
    maximum_prime_divisors=int((1/cut).hi)
    lost=maximum_prime_divisors/((cut*lo).exp()-1)
    high=B('3.56214')*a*a*(primitive(b)-primitive(cut))
    max_derivative=B('3.56216')*a*a/((rate-b)*(rate-b))
    pay=B('.000014')*T*T*((b/cut).log()+e)
    price=(B('.36')/T*(high-(e+lost)*max_derivative)-pay)/2
    assert (B('.36')/T*B('3.56214')/9-B('.000014')*T*T).lo>0
    print('finite head, large q',lo,hi,rate.lo,'gain',price.lo)
    return price


def principal(rate):
    old=import_module('r007-head-ordinary-main')
    rate=Q(str(rate))
    actual_a,actual_b=Q('.0925'),Q('.305')
    factor=old.a/actual_a
    turn=rate-3*actual_a
    left=old.price(factor*actual_a,factor*turn,factor*rate)[0]
    right=old.price(factor*turn,factor*actual_b,factor*rate)[0]
    return old.root(factor*rate)-left-right


def ordinary_only(lo,hi,rate,cap=251,parts=6,include_all=False):
    scalar=B(rate)
    distribution=moment_audit(lo,hi,cap,parts,False,scalar,B('.9987'),4 if include_all else 0,include_all)
    rebate=high_head(lo,hi,scalar)
    logz=a*lo
    harmonic=B('1.78108')*a/(scalar-b)*(B('.000445')+1/(logz.exp()-1))
    squares=(B('1.5')/(B('.70')*(logz.exp()-1))
             +B('2.25')*logz/(B('.70')*B('.2'))*(-B(lo)/5).exp()
             +6*logz*(lo+1)/B('.70')*(-B(3)*lo/10).exp()+B('1e-8'))
    main=principal(rate)
    low=import_module('r008-center').gain(lo,hi,Q(rate)) if include_all else B(0)
    net=main-harmonic-squares-distribution+rebate+low
    print('ordinary independent',lo,hi,rate,'main',main.lo,'harmonic',harmonic.hi,
          'square',squares.hi,'low and root',low.lo,'net',net.lo)
    return net


def original_bands():
    center=import_module('r008-center')
    label=B('.9987')
    lost=principal('.481')-principal('.477')
    change=B('3.56216')*a*(1/(B('.477')-b)-1/(B('.481')-b))
    pm=(B('.000445')+1/((a*160).exp()-1))*change/2
    assert pm.hi<B('.00001').lo and lost.hi<B('.007892398').lo
    bands=[(160,165,'.477','.013084397778',['.006037997','.000236780130','.000000007']),
           (165,170,'.477','.012949318112',['.005409073','.001458941','.000000062']),
           (170,175,'.477','.012819519570',['.005601818','.000788157','.000000010']),
           (175,200,'.481','.012695100649',['.004800369','.000434769','.000000001'])]
    for lo,hi,rr,principal_budget,cols in bands:
        rate=B(rr)
        price=moment_audit(lo,hi,251,8,False,rate,label,4,True)
        high=high_head(lo,hi,rate)
        low=center.gain(lo,hi,Q(rr))
        net=B(principal_budget)-sum(B(c) for c in cols)-price+high+low
        if rr=='.477':
            net-=lost+pm
        print('old switch, new ordinary',lo,hi,'net',net.lo)
        assert net.lo>0
    old_center=B('.006500505')
    price=moment_audit(200,250,251,5,False,level,label)
    gain=high_head(200,250)
    print('old switch, new ordinary',200,250,'left margin',(old_center-price+gain).lo)
    assert (old_center-price+gain).lo>B('.00021922').hi


def single_155_200(four_q_windows=True):
    lo,hi=155,200
    rate=B('.477')
    ordinary=moment_audit(lo,hi,251,2 if four_q_windows else 8,False,rate,B('.9987'),4,True,four_q_windows)
    center=import_module('r008-center')
    high_gain=high_head(lo,lo,rate)
    gain=high_gain+center.gain(lo,lo,Q('.477'))
    normalized_T=B(99)/128*B(5)/16*a/B('.7397')
    growth=B('.000014')*normalized_T*normalized_T*(B(hi)*hi*hi/lo-lo*lo)
    cubic=growth*(1+((b/a).log()+B('.001'))/2)
    main=principal('.477')
    frozen=main-B('.000428092253')
    def normalized_remainder(gain,cubic):
        difference=gain-cubic-ordinary-B('1e-13')*hi/lo
        return B(min(difference.lo,(difference*lo/hi).lo))
    # After multiplication by L, the constant 10^-13 is paid at 200.
    # The spectral part times L is dominated at the lower endpoint.
    assert (B('.5')-rate/B('.9987')-B(3)/lo).lo>0
    ordinary_bound=frozen+normalized_remainder(gain,cubic)
    print('single band 155--200',ordinary_bound.lo,'above .278941',(ordinary_bound-B('.278941')).lo)
    assert (ordinary_bound-B('.278941')).lo>B('.00005121').hi
    zlog=a*lo
    prime_error=sum(center.ordinary.base.positive_negative(zlog),B(0))+1/(zlog.exp()-1)
    assert prime_error.hi<B('.000119').lo
    paid=B('1.78108')*a/(rate-b)*B('.000119')+B('.000001281450')
    low_gain=center.paper_gain(lo,Q('.477'))
    no_root_cubic=growth*((b/a).log()+B('.001'))/2
    simple_bound=main-paid+normalized_remainder(high_gain+low_gain,no_root_cubic)
    print('root-free band',simple_bound.lo,'ordinary harmonic and square',paid.hi,
          'cubic',no_root_cubic.hi,'low gain',low_gain.lo)
    assert (simple_bound-B('.278941')).lo>B('.0002').hi
    # Upper level sets of F end at bL, whereas the lower endpoint is >= aL.
    top=b*lo
    classical_error=B('.000222')+B('.12')*top*(-top/2).exp()+1/(zlog.exp()-1)
    assert classical_error.hi<B('.000223').lo
    T=normalized_T*lo
    cut=rate-3*a
    integral=center.elementary_low(Q('.477'))
    assert (B('.000445')+1/(a*(zlog.exp()-1))).hi<B('.000455').lo
    assert (B('.000455')*B('3.56216')/9).hi<B('.000185').lo
    low=(B('.18')/T*(integral-B('.000185'))
         -B('.000007')*T*T*((cut/a).log()+B('.000455')))
    paid=B('1.78108')*a/(rate-b)*B('.000223')+B('.000001281450')
    classical=main-paid+normalized_remainder(high_gain+low,no_root_cubic)
    print('classical root-free band',classical.lo,'square plus harmonic',paid.hi,'low gain',low.lo)
    assert (classical-B('.278941')).lo>B('.00012').hi
    return ordinary_bound


def single_200_4600():
    rate,label=B('.481'),B('.9987')
    E=moment_audit(200,4600,251,2,True,rate,label,4,True,True)
    decay=B('.5')-rate/label
    peak=4/(200*decay)
    excess=(4*peak.log()-4+200*decay).exp()
    center=import_module('r008-center')
    T=B(99)/128*B(5)/16*a*250/B('.7397')
    low=(B('.18')/T*(center.elementary_low(Q('.481'))-B('.000185'))
         -B('.000007')*T*T*(((rate-3*a)/a).log()+B('.000455')))
    early=B('.006500505')+high_head(200,250,rate)+low-excess*E-B('1e-12')
    def main_fee(L):
        ratio=B(L)/200
        return E*ratio*ratio*ratio*(-decay*(L-200)).exp()+B('1e-13')
    def available(L):
        ratio=B(L)/250
        return (B('.00837728')+B('.93634')/L-B('.00004675')-B('.000336286')-B('.000004')
                -B('.004824261')*ratio*ratio*(-(B('.5')-B('.460')/k)*(L-250)).exp())
    middle=available(250)+high_head(250,270,rate)-main_fee(250)
    late=available(270)-main_fee(270)
    print('one table 200--4600, L-normalised peak',excess.hi,'budget margins',early.lo,middle.lo,late.lo)
    assert min(early.lo,middle.lo,late.lo)>B('.0005').hi


if __name__=='__main__':
    for lo,cap in [(333,43),(325,59),(320,97),(315,127),(312,251)]:
        audit(lo,cap)
    moment_audit(250,333)
    moment_audit(250,4600,127,4,True)
    moment_audit(220,250,251,5)
    for start,stop,rate in [(160,165,'.483'),(170,175,'.483'),(175,200,'.481'),(200,250,'.481')]:
        high_head(start,stop,B(rate))
    original_bands()
    ordinary_only(155,160,'.477',251,8,True)
    single_155_200()
    single_200_4600()
