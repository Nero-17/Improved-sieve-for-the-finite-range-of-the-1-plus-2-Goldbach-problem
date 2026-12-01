"""Independent scalar certificate for the radial tangent and its principal price."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod
from decimal import Decimal,ROUND_CEILING,ROUND_FLOOR

old=import_module('r009-conductor-simplex-independent')
B=old.cond.B
a,c,b=Q(3,32),Q(31,96),Q(65,192)
eta=Q(1,80)


def hi(x):return format(x.hi.quantize(Decimal('1e-14'),rounding=ROUND_CEILING),'f')
def lo(x):return format(x.lo.quantize(Decimal('1e-14'),rounding=ROUND_FLOOR),'f')
def big(x,y):return type(x)(max(x.lo,y.lo),max(x.hi,y.hi))
def rho(u):return B('.12')*u*(-u/2).exp()
def power(x,j):return prod([x]*j,start=B(1))


def density(s):
    alpha=B(a-eta/s)
    a1=B(0);d1=B(0);d96=B(0)
    def edge(t,y,z):
        return ((t-y)*(t-z)/(y*z)).log()/t
    for u,w in ((B(c),1),(B((b+c)/2),2),(B(b),1)):
        h=1-2*u;z=(h-alpha)/(1-alpha)
        k=(h/(h-z)).log()
        def moment(i):
            return power(h,i)*k-sum((power(h,i-j)*power(z,j)/j for j in range(1,i+1)),B(0))
        a1+=w*(moment(1)+moment(3)/3+moment(5)/(5*(1-z*z)))/4
        def d_at(x):
            return (edge(x-alpha,u,u)+2*edge(x-u,alpha,u))/4
        d1+=w*d_at(B(1))/4;d96+=w*d_at(B('.96'))/4
    return a1,d1,d96


def scaled_error():
    alpha=B(a-eta/90);cc=B(c)
    z=90*alpha;o=8*B(10).log()
    boundary=o/alpha*((1-alpha-cc)/cc).log()*rho(o)/(2*(1-alpha))
    finite=4*(-z/2).exp()/z/(4*cc*cc)
    tail=B('.24')*(o+2)*(-o/2).exp()/(4*cc*cc)
    ans=big(boundary,finite)+tail
    A=19*B(10).log()
    long=(B('1.95')*(-cc*90/2).exp()+2*A*rho(A))/cc
    assert long.hi<B('.0000035').lo
    error=B(2)/9*B('1.4')*B('1.3')*long
    assert error.hi<B('.000002').lo and ans.hi<B('.018033').lo
    return boundary,finite,tail,ans,error


def principal(L,loss='1.345',intercept='0.27629'):
    z=B(a*L)
    eps=big(B('.000222'),2*(-z/2).exp()/z)
    E=(1/(B(a)*(z.exp()-2))).exp()/power(1-1/((z-B(eta)).exp()-2),2)
    return B('1.78108')*B(a)*E/(1-eps)*(B(intercept)*B(L)-B(loss))/(B(Q(19,80)*L)-B('1.465'))+B('1e-58')


if __name__=='__main__':
    print('scaled short boundary/finite/tail/sup; long',*[hi(v) for v in scaled_error()])
    U,D1,D96=density(90)
    print('B1 D1 D.96 D1-B1 D1-D.96',hi(U),lo(D1),lo(D96),lo(D1-U),hi(D1-D96))
    assert U.hi<B('.276287').lo and (D1-U).lo>B('1.4').hi and (D1-D96).hi<B('.112').lo
    mass=B(Q(79,105))
    clipped=B(5)/6-3*(-B('7.2')).exp()/2+2*(-B('10.8')).exp()/3
    netder=B('.276287')*mass+(1-mass/90)*B('1.4')*clipped-scaled_error()[3]
    assert netder.lo>B('1.345').hi
    print('quartic coefficient minus scaled short error',lo(netder))
    old.cond.freq=old.frequency
    frozen={90:('.002672233516','.006876903988','.431783220032','.1075055485','.0095642555','.0692956190'),
            105:('.000379654110','.004008996833','.777271411854','.1144331446','.0116630161','.0777388346')}
    prices={}
    for s,ls in ((90,(90,105)),(105,(105,108,120,140,155,4600))):
        v=old.cond.costs(s,s,Q(1,2))
        L0,H0,Q1,e1,e2,e3=map(B,frozen[s])
        assert v[0].hi<L0.lo and v[1].hi<H0.lo and v[2].hi<Q1.lo
        assert all(a.lo>b.hi for a,b in zip(v[3:],(e1,e2,e3)))
        for L in ls:
            p=principal(L)
            lo_spec=L0*(-e1*(L-s)).exp()
            hi_spec=H0*(-e2*(L-s)).exp()*old.cond.root(Q1+(1-Q1)*(-e3*(L-s)).exp())
            total=p+lo_spec+hi_spec
            prices[s,L]=Q(total.hi.quantize(Decimal('1e-10'),rounding=ROUND_CEILING))
            print('endpoint',s,L,*[hi(x) for x in (p,lo_spec,hi_spec,total)],float(prices[s,L]))
    for menu in (old.central,[(90,93,'.2123703134','.2103565553'),(93,96,'.2108517832','.2103604996'),
                              (96,99,'.2100401816','.2089235677'),(99,102,'.2074874539','.2064766855'),
                              (102,105,'.2055929744','.2044316583'),(105,108,'.2038690274','.2022911926')]):
        gaps=[]
        for l,r,ol,orr in menu:
            s,t=(90,105) if l<105 else (105,108)
            for x,o in ((l,ol),(r,orr)):
                gap=Q(o)-prices[s,s]-(prices[s,t]-prices[s,s])*Q(x-s,t-s)
                gaps.append((gap,x,l))
        print('central chords min',(float(min(gaps)[0]),*min(gaps)[1:]))
        for l,r,ol,orr in old.upper:
            gaps.extend((Q(o)-prices[105,min(x,155)],x,l) for x,o in ((l,ol),(r,orr)))
        print('all chords min',(float(min(gaps)[0]),*min(gaps)[1:]))
        assert min(gaps)[0]>Q('.00011059')
