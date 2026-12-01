"""Eight ordinary and switched bounds using one 30030 wheel and primes through 71."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb

s=import_module('r008-low-switch-moments')
m=s.m
from bounds import I,Interval,SCALE,as_text,exp,log,log_interval

source=((2,3,11,410),(2,5,19,430),(2,7,81,652),(2,8,145,652),(2,11,255,652),
        (3,14,0,652),(3,6,31,430),(3,23,0,652),(4,8,52,430),(5,44,0,632),(7,72,0,432))
sigma=Q(50,193)

def rounded(x):
    return Q(1+(10**6*x+Q(1,3)).__floor__(),10**6)

def nearest(x):
    v=I(x)+Q(1,2)
    assert v.lo//SCALE==v.hi//SCALE
    return v.lo//SCALE

@cache
def abc(head,inner,outer,degrees):
    u=m.signed(head,inner,7);w=m.signed(inner,outer,7)
    upper1,upper2=m.scalar(head,inner)[1],m.scalar(inner,outer)[1]
    assert upper1+upper2<3
    cols=[(m.marked(head,inner,7,False,k),m.marked(inner,outer,7,False,k)) for k in (2,1)]
    mean=I(0);spec=m.zero
    n1=m.rank(inner)-m.rank(head);n2=m.rank(outer)-m.rank(inner)
    for j,d in enumerate(degrees):
        if j>n2:break
        for i in range(min(d,n1)+1):
            mean+=(-1)**(i+j)*u[i]*w[j]
            fee=m.times(cols[0][0][i],cols[0][1][j])
            extra=2*max(0,int(i<d)*upper1+int(j+1<len(degrees) and i<=degrees[j+1])*upper2-1)
            fee=m.add(fee,m.coeff(extra,m.times(cols[1][0][i],cols[1][1][j])))
            spec=m.add(spec,fee)
    vh=m.volume(head); fac=2**m.rank(head)*vh
    mass=fac*spec[0]
    mark=fac*spec[1]+mass*sum((log(p) for p in m.small if p<=head),I(0))/2
    return mean*vh,m.upper(mass),m.upper(mark)

def choose_menu(l,r,Z,beta,cap):
    n=m.rank(cap)
    if l<60:
        shapes=[]
        for a,b in ((2,1),(1,1),(Q(3,4),Q(5,8)),(Q(3,4),Q(1,3)),(Q(1,2),Q(1,5)),(Q(1,2),Q(1,10))):
            h=max(p for p in m.small if p*p<=a*a*cap)
            t=m.prime_at(m.rank((b*cap).__floor__()))
            assert m.scalar(h,t)[1]<1
            shapes.append((h,t,t,(2,)))
        cuts=[8*cap,*[6**j*cap**2 for j in range(4)]]
        return Q(9,20),cuts,shapes,[(m.upper(v),a,c) for v,a,c in (abc(*u) for u in shapes)]
    nu=Q(15,32);scale=Z/8*m.root(Z/8)
    data={};slopes={}
    for k,i,j,d in source:
        ii=max(k,min(n,nearest(i*scale)))
        jj=max(ii,min(n,nearest(j*scale))) if j else n
        row=m.prime_at(k),m.prime_at(ii),m.prime_at(jj),tuple(map(int,str(d)))
        g,a,c=abc(*row)
        data[row]=tuple(map(rounded,(m.upper(g),a,c)))
        slopes[row]=(l+r)/8*data[row][1]+data[row][2]
    active=[];edges=[]
    for row in sorted(data,key=lambda v:(data[v][0],slopes[v])):
        while active and slopes[active[-1]]>slopes[row]:
            y=active[-1]
            x=(data[row][0]-data[y][0])/(slopes[y]-slopes[row])
            if x>edges[-1]:break
            active.pop();edges.pop()
        if not active:active.append(row);edges.append(Q(0))
        elif slopes[active[-1]]>slopes[row]:active.append(row);edges.append(x)
    unit=Q(193,300)*exp((l+r)/4-nu*(r-l)/2)
    cuts=[nearest(unit*x) for x in edges[1:]]
    while cuts and cuts[0]<=cap:cuts.pop(0);active.pop(0)
    while cuts and m.lower(log(cuts[-1]))+nu*(r-l)>=beta*r:cuts.pop();active.pop()
    return nu,cuts,active,[data[row] for row in active]

def ordinary(l,r,Z,beta,cap,root_head):
    assert m.rank(cap)>m.rank(cap-1) and m.rank(m.upper(exp(Z)).__floor__())==m.rank(cap)
    assert Z<=l/10 and 12*Z>r and 3*beta>1
    speed,cuts,rows,v=choose_menu(l,r,Z,beta,cap)
    assert cuts==sorted(set(cuts)) and cuts[0]>cap and m.upper(log(cuts[-1]))+speed*(r-l)<beta*r
    P,A0,C0=map(list,zip(*v))
    A=[max(A0[i:]) for i in range(len(P))];C=[max(C0[i:]) for i in range(len(P))]
    assert all(x<=y for x,y in zip(P,P[1:]))
    early=l<60
    maxlog=51 if early else 85
    omega=0
    for h,i,j,degs in rows:
        for t,d in enumerate(degs):
            if t>m.rank(j)-m.rank(i):break
            v=min(d,m.rank(i)-m.rank(h))
            logmax=sum((log(p) for p in m.small if p<=h),I(0))+v*log(i)+t*log(j)+beta*r
            omega=max(omega,m.rank(h)+t+v+1)
            assert omega<=(11 if early else 13) and m.upper(logmax)<maxlog
    V=Interval(I(m.volume(cap)).lo,I(m.volume_upper(cap)).hi)
    rg,_,rc=abc(root_head,cap,cap,(5,))
    root_main=m.lower(rg)
    omega=max(omega,m.rank(root_head)+5)
    assert omega<=(11 if early else 14)
    assert m.upper(sum((log(p) for p in m.small if p<=root_head),I(0))+5*log(cap))<maxlog
    deleted=41 if early else m.rank(cap)+2
    chi=Q('0.6')+sigma*maxlog
    polar=1+(r+7+5*chi)*exp(-l)+(r+7+4*chi)*exp(-2*l)+2*exp(-3*l)
    assert m.upper(polar+r/4*(omega+I(r)/log(2)+deleted))<5*l*l+50*l+100
    assert m.upper((5*l*l+50*l+100)*exp(-l/2))<Q(1,16)
    if early:
        restore=6*deleted*r*(1+r/(2*Z))*exp(-l)/(4*V)
    else:
        degree=0;minimum_product=1
        while True:
            minimum_product*=m.prime_at(degree+1)
            if m.lower(log(minimum_product))>r:break
            degree+=1
        restore=6*deleted*r*(2+r/Z)*sum(comb(degree+1,j) for j in range(9))*exp(-l)/V
    assert m.upper(restore)<Q('1e-12')
    sums=m.scalar(2,cap)
    D0=m.lower(Q(1,2)+sums[0]-sums[5]-log_interval(log(cap))-Q('.261497213'))
    tail=Q('.002584')-m.scalar(71,cap)[4]
    ey=m.upper(2*exp(-beta*l/2)/(beta*l))
    if beta*r>Q('18.42'):ey=max(ey,m.upper(Q('.12')*Q('18.42')*exp(-Q('18.42')/2)))
    aq=log_interval(I(beta*r)/log(cap))+tail-D0+ey
    assert m.upper(Q(3,5)*(1+aq*P[-1]/(2*V)))<2
    const=P[0]*(tail-D0)+P[-1]*ey
    cur=I(P[-1]/l**2)
    for j,t in enumerate(cuts):
        v=log(t)+speed*(r-l)
        gap=P[j+1]-P[j]
        const+=m.upper(I(gap*Q('1.52'))/(t*log(t)))
        if v.hi>=log(10**8).lo:const+=gap*Q('.000222')
        cur-=I(gap*speed**2)/(v*v)
    rate=Q(1,2)-beta
    cur-=6*sigma*rate**2*A[-1]*exp(-rate*r)
    assert cur.hi<0
    endpoints=[]
    for L in (l,r):
        gates=[log(cap),*[log(t)+speed*(L-l) for t in cuts],I(beta*L)]
        harmonic=const+sum(w*log_interval(y/x) for w,x,y in zip(P,gates,gates[1:]))
        spec=I(0)
        for j in range(len(P)):
            aa,cc=(A[j]-A[j+1],C[j]-C[j+1]) if j<len(cuts) else (A[j],C[j])
            x=gates[j+1];t=cuts[j]*exp(speed*(L-l)) if j<len(cuts) else exp(beta*L)
            spec+=t*(Q('1.002')*aa+cc*(I(1)/x+I(Q(3,2))/(x*x)))
        endpoints.append((root_main-harmonic/2)/V-6*exp(-L/2)*(2+sigma*(rc+spec/2)/V))
    return endpoints

def square(l,Z,cap):
    if l<60:return Q('.00231022')
    tail=min(m.upper(I(Q('1.52'))/(exp(Z)*Z)),Q('.002584')-m.scalar(71,cap)[4])
    return m.upper(m.volume(17)*tail/(2*m.volume(cap))
                   +I((m.volume(7)-m.volume(17))*Q('1.503'))/(2*m.volume(cap)*exp(Q('.15')*l)*Q('.15')*l)
                   +Q('.000380221'))

def run():
    allcases=[('42.83','44.5','.35','4.28',0,0,71,0,0,0,0),*s.cases]
    for case,roothead in zip(allcases,(7,7,7,7,17,23,17,29)):
        l,r,b,Z=map(Q,case[:4]);cap=case[6]
        o=ordinary(l,r,Z,b,cap,roothead);sq=square(l,Z,cap)
        if l<Q('44.5'):
            sw=[I(Q('.191429822')),I(Q('.198644900'))]
            n=I(min(m.lower(x)-m.upper(y) for x,y in zip(o,sw)))-sq-Q('1e-12')
        else:
            sw,_=s.verify(case,quiet=True)
            n=s.mixed(l,r,tuple(map(m.lower,o)),sw,sq)
        print(l,r,'ordinary',*(as_text(x,False,11) for x in o),'switch',*(as_text(x,True,11) for x in sw),
              'square',as_text(I(sq),True,11),'net',as_text(n,False,11),flush=True)
        assert n.lo>0

def run_nine():
    nine=import_module('r008-ordinary-short-check')
    previous=nine.packet.portion,nine.packet.rank,nine.packet.rough
    # These cached values depend on the currently selected prime moments.
    dependent=(nine.summary,nine.env['block'],nine.env['abc'])
    small_head=tuple(sum(p**j for p in m.small if 13<p<=53) for j in range(5))
    def beyond_53(x):
        if x>=71:return tuple(v-h for v,h in zip(m.rough(x),small_head))
        return tuple(1+sum(p**j for p in m.small if 53<p<=x) for j in range(5))
    try:
        nine.packet.portion=lambda a,b:m.scalar(a,b)[:4]
        nine.packet.rank=m.rank
        nine.packet.rough=beyond_53
        for cached in dependent:
            cached.cache_clear()
        assert all(m.rank(x)==i for i,x in nine.physical.items())
        assert nine.calculate()>nine.B('.000346110808').hi
    finally:
        nine.packet.portion,nine.packet.rank,nine.packet.rough=previous
        for cached in dependent:
            cached.cache_clear()

if __name__=='__main__':
    import sys
    run()
    if '--nine' in sys.argv:run_nine()
