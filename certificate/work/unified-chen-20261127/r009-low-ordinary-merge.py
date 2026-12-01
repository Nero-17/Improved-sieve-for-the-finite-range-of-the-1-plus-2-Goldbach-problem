"""A single physical ordinary sieve for 80 <= log N <= 90, with directed prices."""
from fractions import Fraction as Q
from importlib import import_module
from math import comb, prod

inverse = import_module("r008-low-inverse-wheel")
inverse.activate()
both, m = inverse.both, inverse.m
m.knots = {2**j for j in range(7, 17)}
from bounds import I, Interval, as_text, exp, exp_times, log, log_interval

beta = Q(65, 192)
cap, head = 2971, 17
shapes = ((6,58,0,632),(4,36,0,632),(3,22,0,652),(3,15,421,652),
          (2,12,329,652),(2,11,201,652),(2,8,157,652),(2,7,96,652),
          (4,9,75,430),(4,7,46,430),(3,6,36,430),(3,5,22,430))
gates = [Q(4000)] + [100000*Q(9,2)**i for i in range(10)]
strong_shapes = ((6,58,0,632),(5,46,0,632),(4,36,0,632),(3,22,0,652),
                 (3,17,0,652),(3,15,421,652),(2,12,329,652),(2,11,201,652),
                 (2,8,157,652),(2,7,96,652),(4,9,75,430),(4,7,46,430),
                 (3,6,36,430),(3,5,22,430))
strong_gates = [3000,10000,60000,250000,700000,2000000,9000000,36000000,
                170000000,850000000,4000000000,17000000000,67000000000]
old_rows = ((7,72,0,432),(5,44,0,632),(3,23,0,652),(3,14,0,652),
            (2,11,255,652),(2,8,145,652),(2,7,81,652),(4,8,52,430),
            (3,6,31,430),(2,5,19,430))
old_gates = [3000,37500,520000,4300000,39000000,310000000,
             2000000000,18000000000,140000000000]
switch = {80: (Q(".193477105"), Q(".201550456"), Q(".000463870")),
          85: (Q(".200158294"), Q(".201768617"), Q(".000463706"))}


def verify(*, rows=shapes, cuts=gates, root_head=head, refund=False,
           speed=Q(15,32), full=False, refund_edges=None):
    assert m.rank(cap) > m.rank(cap-1)
    assert m.rank(int(m.upper(exp(8)))) == m.rank(cap)
    assert cap < cuts[0] and sorted(set(cuts)) == cuts
    assert m.upper(log(cuts[-1]))+10*speed < beta*90
    assert m.upper(log(cap)) < 8
    regions = [(m.prime_at(k), m.prime_at(i), m.prime_at(j) if j else cap,
                tuple(map(int,str(digits)))) for k,i,j,digits in rows]
    prices = [tuple(both.rounded(x) for x in (m.upper(mean),a,c))
              for mean,a,c in (both.abc(*region) for region in regions)]
    p,a0,c0 = map(list,zip(*prices))
    assert all(x<y for x,y in zip(p,p[1:]))
    a = [max(a0[i:]) for i in range(len(p))]+[0]
    c = [max(c0[i:]) for i in range(len(p))]+[0]
    root, _, root_moment = both.abc(root_head,cap,cap,(5,))
    V = Interval(I(m.volume(cap)).lo,I(m.volume_upper(cap)).hi)
    if refund:
        edges=refund_edges or [2,71,128,256,512,1024,2048,cap]
        assert edges[0]==2 and edges[-1]==cap and edges==sorted(set(edges))
        theta = sum(m.lower(log(u))*(m.rank(v)-m.rank(u)) for u,v in zip(edges,edges[1:]))
        root_moment -= (a[0]*theta+c[0]*m.rank(cap))/2
        assert root_moment >= 0
    count = 0
    logmax = m.upper(sum((log(t) for t in m.small if t<=root_head),I(0))+5*log(cap))
    for h,i,j,digits in regions:
        for n_right,digit in enumerate(digits):
            if n_right>m.rank(j)-m.rank(i):
                break
            n_left=min(digit,m.rank(i)-m.rank(h))
            count=max(count,1+m.rank(h)+n_left+n_right)
            hlog=sum((log(t) for t in m.small if t<=h),I(0))
            logmax=max(logmax,m.upper(hlog+n_left*log(i)+n_right*log(j)+beta*90))
    assert count<=13 and m.rank(root_head)+5<=14 and logmax<85
    deleted=m.rank(cap)+2
    rank=0
    while m.upper(log(prod(m.prime_at(i) for i in range(1,rank+2))))<=90:
        rank+=1
    assert m.lower(log(prod(m.prime_at(i) for i in range(1,rank+2))))>90
    restore=6*deleted*90*(2+Q(90,8))*sum(comb(rank+1,j) for j in range(9))*exp(-80)/V
    assert m.upper(restore)<Q("1e-12")
    chi=Q("0.6")+both.sigma*85
    pole=1+(97+5*chi)*exp(-80)+(97+4*chi)*exp(-160)+2*exp(-240)
    assert m.upper(pole+Q(90,4)*(14+I(90)/log(2)+deleted))<5*80**2+50*80+100
    assert m.upper((5*80**2+50*80+100)*exp(-40))<Q(1,16)
    sums = m.scalar(2,cap)
    gap = m.lower(Q(1,2)+sums[0]-sums[5]-log_interval(log(cap))-Q(".261497213"))
    tail = Q(".002584")-m.scalar(71,cap)[4]
    # Every upper endpoint exceeds 10^8, so the RH tail starts at beta*80 directly.
    end_error = m.upper(Q(".12")*beta*80*exp(-beta*40))
    assert m.lower(beta*80-log(10**8))>0
    all_q=log_interval(I(beta*90)/log(cap))+tail-gap+end_error
    assert m.upper(Q(3,5)*(1+p[-1]*all_q/(2*V)))<2
    harmonic_constant=I(p[0]*(tail-gap)+p[-1]*end_error)
    curvature=I(p[-1]/80**2)
    for j,t in enumerate(cuts):
        top=log(t)+10*speed
        dif=p[j+1]-p[j]
        harmonic_constant+=I(dif*Q("1.52"))/(t*log(t))
        if top.hi>=log(10**8).lo:
            harmonic_constant+=dif*Q(".000222")
        curvature-=I(dif*speed**2)/(top*top)
    rate=Q(1,2)-beta
    curvature-=6*both.sigma*rate**2*a[-2]*exp(-rate*90)
    assert curvature.hi<0
    ordinary=[]
    for L in (80,85,90):
        v=[log(cap),*[log(t)+speed*(L-80) for t in cuts],I(beta*L)]
        harmonic=harmonic_constant+sum(x*log_interval(w/u) for x,u,w in zip(p,v,v[1:]))
        spectral=sum(exp_at*((a[j]-a[j+1])*Q("1.002")+(c[j]-c[j+1])*(I(1)/v[j+1]+I(Q(3,2))/(v[j+1]*v[j+1])))
                     for j,exp_at in enumerate([t*exp(speed*(L-80)) for t in cuts]+[exp(beta*L)]))
        # exp(-L/2) is evaluated together with the large spectral moment.
        cost=6*(2+both.sigma*(root_moment+spectral/2)/V)
        fee=Interval(exp_times(m.lower(cost),-Q(L,2)).lo,exp_times(m.upper(cost),-Q(L,2)).hi)
        ordinary.append((m.lower(root)-harmonic/2)/V-fee)
    net=[]
    for j,l in enumerate((80,85)):
        y0,y1,charge=switch[l]
        # Exact uniform convex-exponential chord correction from the common split at 85.
        value=both.s.mixed(Q(l),Q(l+5),[m.lower(x) for x in ordinary[j:j+2]],[I(y0),I(y1)],charge)
        net.append(m.lower(value))
    print("support",count,"log cap",float(logmax),"curvature",float(m.upper(curvature)))
    print("ordinary",*(as_text(x,False,10) for x in ordinary),"net",*(as_text(I(x),False,10) for x in net))
    if full:
        return ordinary,net,curvature
    assert min(net)>Q(".000256")


def improved_root():
    """Additional full-set main coefficient, less its own absolute spectral charge."""
    t=1024
    count=m.rank(t)-m.rank(19)
    assert count==164
    main=m.volume(17)*m.lower(m.signed(19,t,5)[5])/18
    mass=2**m.rank(17)*m.volume(17)*comb(count,5)
    marks=m.upper(mass*(log(19)+sum((log(p) for p in m.small if p<=17),I(0))/2+5*log(t)))
    V=Interval(I(m.volume(cap)).lo,I(m.volume_upper(cap)).hi)
    assert m.rank(17)+1+5<=14
    assert m.upper(sum((log(p) for p in m.small if p<=19),I(0))+5*log(t))<85
    increases=[]
    for length in (80,85,90):
        corrected=(main-exp_times(6*both.sigma*marks,-Q(length,2)))/V
        increases.append(m.lower(corrected))
    print("full-set root certificate improvement",*(as_text(I(g),False,12) for g in increases))
    return increases


if __name__=="__main__":
    o,_,_=verify(refund=True,full=True)
    w,_,_=verify(rows=strong_shapes,cuts=strong_gates,refund=True,full=True)
    gains=improved_root()
    for o1,prices,expected in (
        (o,(".19500605266",".19085855256",".19083277945",".20279333322"),".0000217645"),
        (w,(".195722192766",".191136342069",".191111865526",".203047179600"),".0001048069")):
        endpoints=list(map(Q,prices))
        parts=[min(m.lower(v) for v in o1[i:i+2])-max(endpoints[2*i:2*i+2])
               -Q(".000114052")-Q("1e-12") for i in range(2)]
        margin=min(parts)
        assert margin>Q(expected)
        print("shared switch net",as_text(I(margin),False,10))
        improved=min(v+g-Q("1e-12") for v,g in zip(parts,gains))
        assert improved>Q(".000256")
        print("with the positive root term",as_text(I(improved),False,10))
    assert set(old_rows) == set(both.source) - {(2,3,11,410)}
    values,_,_=verify(rows=old_rows,cuts=old_gates,speed=Q(9,20),refund=True,full=True)
    for j,(l,bound) in enumerate(((80,".0002978968"),(85,".0000220184"))):
        left,right,_=switch[l]
        margin=both.s.mixed(Q(l),Q(l+5),[m.lower(x) for x in values[j:j+2]],
                            [I(left),I(right)],Q(".000114052"))
        assert m.lower(margin)>Q(bound)
        assert m.lower(margin)+gains[j]-Q("1e-12")>Q(".000256")
        print("old physical upper rows and new square",as_text(margin,False,10))
