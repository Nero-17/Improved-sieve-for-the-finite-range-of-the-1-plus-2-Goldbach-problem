"""Four physical caps and terminal 4/7, independently of the bands search."""
from decimal import Decimal
from fractions import Fraction as Q
from importlib import import_module
from itertools import pairwise
from unittest.mock import patch

base=import_module("r011-finite-boolean-audit")
switch=import_module("r011-conductor-scalar-audit")
B,I,physical=base.B,base.I,base.source.physical
a,u,b=map(I,(Q(3,32),Q(31,96),Q(65,192)))
S=I(Q(300,193))


def prime_count(x):
    if x<=179:
        return sum(p<=x for p in base.primes)
    assert x in base.table
    return len(base.primes)+base.table[x][0]


def support(cap,indices,head,r):
    hr=[p for p in base.primes if p<=head]
    maxima=[len(hr)+5,sum((B(x).log() for x in hr),B(0))+5*B(cap).log()]
    for j in indices:
        h,i,z,code=physical(cap,j)
        assert i<=2971
        hp=[p for p in base.primes if p<=h]
        logh=sum((B(p).log() for p in hp),B(0))
        for k,d in enumerate(map(int,str(code))):
            if (z<=2971 and k>prime_count(z)-prime_count(i)) or (z==i and k):
                continue
            n=min(d,prime_count(i)-prime_count(h))
            maxima[0]=max(maxima[0],1+len(hp)+n+k)
            lg=b*r+logh+n*B(i).log()+k*B(z).log()
            maxima[1]=B(max(lg.lo,maxima[1].lo),max(lg.hi,maxima[1].hi))
    assert maxima[0]<=16 and maxima[1].hi<100
    return maxima[0],maxima[1].hi


def assumptions(l,r,cap,indices,head,rows):
    w=B(cap).log()
    assert w.hi<(u*l).lo and w.hi<(l/5).lo
    assert (b*r).exp().hi<10**19 and ((B(".5")-b)*l).lo>1
    delt=2/((w/2).exp()*w)
    V=B(".74100596")*(-delt).exp()/w
    sq=(I(Q(9,64))*B("1.52")/(cap*w)+12*(B("-.3")*l).exp()+B(".22")*(B("-.2")*l).exp())/V
    assert sq.hi<B(".000070").lo
    halfcap=V*a*l/(2*B(".742"))
    assert halfcap.lo>B(".48").hi
    outer=I(rows[-1][0])*((b*r/w).log()+B("1.52")/(cap*w)+base.audit.rho(u*l))
    extra=I(rows[0][0])*(base.audit.pos((a*r/w).log())+delt+B("1.52")/(cap*w))
    pole=B(".6")*(1+(outer+extra)/(2*V))
    assert pole.hi<2
    assert (B(cap)/2+1+r/B(2).log()).hi<11000
    rest=6*11000*r*(1+r/B(5166).log())*(-l).exp()/(4*V)
    assert rest.hi<B("1e-12").lo
    assert (2+r*(16+r/B(2).log()+11000)/4).hi<(l/2).exp().lo/16
    sigma=I(Q(300,193))
    top=(b*r-(r-l)/2).exp()
    cuts=[]
    for (m1,a1,c1),(m2,a2,c2) in pairwise(rows):
        x=I(m2-m1)*(l/2).exp()/(sigma*((l+r)*I(a1-a2)/8+I(c1-c2)))
        cut=base.raw.switch.arithmetic.larger(B(cap),base.raw.switch.arithmetic.smaller(x,top))
        assert cut.log().hi<l.lo/2
        cuts.append(cut)
    def before(x,y):
        return x.hi<y.lo or (x.lo==y.lo and x.hi==y.hi)
    assert all(before(x,y) for x,y in pairwise(cuts))
    assert before(B(cap),cuts[0]) and before(cuts[-1],top)
    omega,modulus=support(cap,indices,head,r)
    print("checks",cap,"first",physical(cap,indices[0]),"largest omega,log mod",omega,float(modulus),
          "square,pole,half cap",float(sq.hi),float(pole.hi),float(halfcap.lo),
          "cut ranges",float(cuts[0].log().lo),float(cuts[-1].log().hi),flush=True)


def run():
    width=b-u
    bound=(1-(-90*width).exp())/(90*width)*b/u*(1+B("1.5")/(90*u))/(1+B("1.5")/(90*b))
    assert bound.hi<I(Q(4,7)).lo
    k=width*(90-2/u)
    derivative_bound=(1-(-k).exp())/k
    assert derivative_bound.hi<I(Q(4,7)).lo
    print("two terminal bounds",float(bound.hi),float(derivative_bound.hi))
    cuts=list(map(Q,(90,"95.5","100.5",105,108)))
    caps=[5822,9547,14938,21382]
    central_net=Decimal(1)
    for j,(l,r) in enumerate(pairwise(cuts)):
        cap=caps[j]
        c=(a*I(l+Q(9,20)*(r-l))).exp()
        assert int(c.lo)==int(c.hi)==cap
        ids=[i for i in range((26,27,28,28)[j],(7,7,8,8)[j]-1,-1) if i not in (22,24)]
        head=(23,23,29,29)[j]
        rows,root,star=base.coefficients(cap,ids,head)
        assumptions(I(l),I(r),cap,ids,head,rows)
        outcomes=[]
        for x in (l,r):
            L=I(x)
            with patch.object(base.audit,"floor10",lambda z:z):
                full=base.central_average(x,l,r,cap,rows,root,star)
            tt=b*L
            gain=I(Q(3,7))*S*((b-B(".5"))*L).exp()*(I(rows[-1][1])+I(rows[-1][2])*(1+B("1.5")/tt)/tt)
            ordinary=switch.floor10(full+gain*a*L/B("1.484"))
            switched=switch.ceil10(switch.switched(Decimal(x.numerator)/Decimal(x.denominator),105 if l==105 else 90))
            outcomes.append((ordinary,switched,ordinary-switched))
        lower=min(t[-1] for t in outcomes)
        print("endpoints",l,r,*outcomes,"gap",lower,flush=True)
        assert lower>=Decimal(".0002280595")
        central_net=min(central_net,lower)
    print("minimum",central_net,"lambda upper,root",*[max(v for (*_,ds),v in base.stats.items() if (len(ds)>1)==flag) for flag in (True,False)])
    # These are the three-group high ordinary bounds of the four-band manuscript.
    rows=[("108","120",".2015069554",".2003101454"),
          ("120","140",".2006763297",".1999732597"),
          ("140","155",".2017074341",".2015694941"),
          ("155","4600",".1984755779",".1984755779")]
    upper_nets=[]
    for l,r,ol,orr in rows:
        nets=[Decimal(o)-switch.ceil10(switch.switched(Decimal(x),105)) for x,o in ((l,ol),(r,orr))]
        upper_nets.append(min(nets))
    print("high three-group gaps with 108 distribution 0.01113",upper_nets)
    assert min(upper_nets)==Decimal(".0002196053")


if __name__=="__main__":
    with base.source.source():
        run()
