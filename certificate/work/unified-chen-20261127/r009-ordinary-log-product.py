"""The same local logarithm and first marked derivative on all ordinary rows."""
from bisect import bisect_right
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from io import StringIO
from math import comb, gcd, prod

z=import_module('r009-low-coarse-pairs')
m,both,terminal=z.m,z.both,import_module('r009-low-ordinary-merge')
from bounds import I,Interval,SCALE,exp,log,log_interval,as_text

CUTOFF=179
small=z.local_odds(CUTOFF)
wheel=(2,3,5)
ends=set()
ranges=set()
pair_calls=[]
corrections=[]
rough_args=set()
physical_marks=set()
periods=set()
partial_atoms=set()
paper_moments={
    181:(1,552486,305240),      211:(6,3078241,1582623),
    239:(11,5251476,2527735),   277:(18,7935915,3559300),
    281:(19,8291787,3685945),   313:(24,9953206,4238855),
    359:(31,12004069,4840687),  383:(35,13069594,5124598),
    509:(56,17767126,6182043),  587:(66,19569626,6507429),
    641:(75,21037582,6746995),  661:(80,21803833,6864436),
    929:(117,26473699,7459095), 941:(119,26686692,7481778),
    1231:(161,30569467,7842886),2213:(289,38230909,8314287),
    2917:(381,41835531,8456434),2971:(388,42072492,8464456)}


@cache
def complete_period(T,j):
    periods.add(T)
    base=180
    if T==base:return I(0)
    D=lambda k:prod(1-p**k for p in wheel)
    leading=log(Q(T,base)) if j==1 else I(Q(1,base)-Q(1,T))
    value=Q(4,15)*leading
    for k,b in ((1,-Q(j,12)),(3,Q(prod(range(j,j+3)),720)),
                (5,-Q(prod(range(j,j+5)),30240))):
        value+=b*D(k)*(Q(1,T**(j+k))-Q(1,base**(j+k)))
    error=Q(prod(range(j,j+5))*prod(1+p**5 for p in wheel),30240*base**(j+5))
    return value+Interval(I(-error).lo,I(error).hi)


@cache
def log_chord(x,y):
    n=ranks(y)-ranks(x)
    if not n:return I(0)
    A=x+1
    if A==y or n==1:return n*log(y)
    P=moment(y,1)-moment(x,1);Q2=moment(y,2)-moment(x,2)
    span=1-Q(A,y)
    factor=(log(Q(y,A))-span)/(span*span)
    # For every v<1, [-log(1-v)-v]/v^2 = int_0^1 (1-s)/(1-sv)^2 ds.
    return n*log(A)+(n-A*P)+factor*(n-2*A*P+A*A*Q2)


@cache
def rough(x,j):
    """Count or sum reciprocal powers on the eight unit residues."""
    if x<=CUTOFF:
        vals=tuple(k for k in range(1,x+1) if gcd(k,30)==1)
        return I(sum((Q(1,k**j) for k in vals),Q(0)))
    rough_args.add(x)
    if j>0:
        T=30*(x//30)
        tail=[T+r for r in (1,7,11,13,17,19,23,29) if T+r<=x]
        partial_atoms.update(tail)
        return rough(179,j)+complete_period(T,j)+sum((Q(1,n**j) for n in tail),Q(0))
    T=x//30
    return I(8*T+sum(30*T+r<=x for r in (1,7,11,13,17,19,23,29)))


@cache
def moment(x,j):
    assert j in (0,1,2)
    if x<=CUTOFF:
        return I(sum((Q(1,p**j) for p in small if p<=x),Q(0)))
    ends.add(x)
    out=rough(x,j)+moment(5,j)-1-Q(1,7**j)*(rough(x//7,j)-1)
    for p in small:
        if p<=7:continue
        if p*p>x:break
        hi=x//p
        if j==0:pair_calls.append((x,p))
        extras=tuple(q*r for iq,q in enumerate(small) if q>=p and q*q<=hi
                     for r in small[iq:] if q*r<=hi)
        assert hi<p**3
        if j==0:corrections.extend((x,p,k) for k in extras)
        tail=sum((Q(1,v**j) for v in extras),Q(0))
        out-=(moment(hi,j)-moment(p-1,j)+tail)/p**j
    return out


wheel_moment=moment


@cache
def paper_prefix(x,j):
    if x<=CUTOFF:return wheel_moment(x,j)
    n,a,b=paper_moments[x]
    if j==0:return I(n+len(small))
    low,width,scale=(a,2,10**8) if j==1 else (b,3,10**10)
    return wheel_moment(CUTOFF,j)+Interval(I(Q(low,scale)).lo,I(Q(low+width,scale)).hi)


def verify_paper_inputs():
    for x in paper_moments:
        for j in (0,1,2):
            exact,printed=wheel_moment(x,j),paper_prefix(x,j)
            assert printed.lo<=exact.lo<=exact.hi<=printed.hi


@cache
def ranks(x):
    if x<=CUTOFF:return bisect_right(small,x)
    for c,t in ((359,361),(661,665),(941,943),(2971,2980)):
        if x==c-1:
            assert all(c%p for p in (2,*small) if p*p<=c)
            return ranks(c)-1
        if c<x<=t:
            assert all(any(n%p==0 for p in (2,*small) if p*p<=n) for n in range(c+1,x+1))
            return ranks(c)
    n=moment(x,0)
    assert n.lo==n.hi and n.lo%SCALE==0
    return n.lo//SCALE


# Indices used in the old fixed physical menus; verification uses only (4).
ranks_in_order={46:211,58:277,75:383,96:509,157:929,201:1231,329:2213,421:2917}


def prime_at(i):
    if i<=len(small):return small[i-1]
    p=ranks_in_order[i]
    assert ranks(p)==i and all(p%q for q in (2,*small) if q*q<=p)
    return p


@cache
def local(x,y):
    """Enclose the local powers of g and its first logarithmic mark."""
    assert CUTOFF<=x<=y
    ranges.add((x,y))
    if x==y:return [I(0)]*8,I(0),0
    n=ranks(y)-ranks(x)
    if not n:return [I(0)]*8,I(0),0
    one,two=(moment(y,j)-moment(x,j) for j in (1,2))
    gmin,gmax=Q(1,y-1),Q(1,x)
    scale=1+gmax
    first=Interval((one+two*(1+gmin)).lo,(one+two*scale).hi)
    sb=Interval((two*(1+gmin)**2).lo,(two*scale**2).hi)
    sums=[I(n),first,sb]+[Interval((sb*gmin**(k-2)).lo,(sb*gmax**(k-2)).hi)
                           for k in range(3,8)]
    physical_marks.update((x,y))
    knots=(x,661,y) if x<661<y else (x,y)
    upperlog=sum((log_chord(l,h) for l,h in zip(knots,knots[1:])),I(0))
    theta=(upperlog-sums[1]*log(x+1)).upper()
    return sums,theta,n


@cache
def elementary(x,y):
    power,_,n=local(x,y)
    e=[I(1)]
    for j in range(1,8):
        val=sum(((-1)**(k-1)*power[k]*e[j-k] for k in range(1,j+1)),I(0))/j
        e.append(val.positive() if j<=n else I(0))
    return e


def conv(a,b,J):
    return [sum((a[i]*b[k-i] for i in range(k+1)),I(0)) for k in range(J+1)]


@cache
def small_prefix(k):
    if not k:return (Q(1),)+(Q(0),)*7,(I(0),)*7
    old,logs=small_prefix(k-1)
    p=small[k-1];g=Q(1,p-1)
    coeff=(Q(1),)+tuple(old[j]+g*old[j-1] for j in range(1,8))
    tagged=(1-g)*log(p)
    return coeff,tuple(logs[j]+g**j*tagged for j in range(7))


@cache
def small_block(x,y,J):
    l=bisect_right(small,x);r=bisect_right(small,y)
    a,s=small_prefix(l);b,t=small_prefix(r);e=[Q(1)]
    for j in range(1,J+1):
        e.append(b[j]-sum((a[i]*e[j-i] for i in range(1,j+1)),Q(0)))
    return e,[v-u for u,v in zip(s,t)],r-l


@cache
def signed(x,y,J):
    raw,_,_=small_block(x,y,J)
    e=list(map(I,raw))
    return conv(e,elementary(max(x,CUTOFF),y),J) if y>max(x,CUTOFF) else e


@cache
def scalar(x,y):
    gs=[Q(1,p-1) for p in small if x<p<=y]
    s=sum(gs,Q(0));k=sum((v*v for v in gs),Q(0));o=sum((v*v/(1+v) for v in gs),Q(0))
    vals=[s,s,k,k,o,o]
    A=max(x,CUTOFF)
    if y>A:
        sums,_,_=local(A,y)
        corr=Interval((sums[2]-sums[3]).lo,sums[2].hi)
        vals=[X+fn(V) for X,fn,V in zip(vals,(m.lower,m.upper)*3,
                                         (sums[1],sums[1],sums[2],sums[2],corr,corr))]
    return vals


@cache
def marked(x,y,J,weighted,ordinary):
    assert not weighted and ordinary in (1,2)
    e,logs,count=small_block(x,y,J)
    mass=[sum(((-ordinary)**i*comb(count-i,j-i)*e[i] for i in range(j+1)),Q(0))
          if j<=count else Q(0) for j in range(J+1)]
    means=[sum(((-ordinary)**i*comb(h,i)*logs[i] for i in range(h+1)),I(0))
           for h in range(J)]
    v=[m.unit]
    for j in range(1,J+1):
        tag=sum(((-1)**h*mass[j-1-h]*means[h] for h in range(j)),I(0))
        v.append((I(mass[j]),tag if j<=count else I(0),I(0)))
    A=max(x,CUTOFF)
    if y>A:
        _,mark,n=local(A,y)
        e=elementary(A,y)
        coeff=[I(1)]
        for j in range(1,J+1):
            coeff.append(sum(((-ordinary)**i*comb(n-i,j-i)*e[i]
                              for i in range(j+1)),I(0)) if j<=n else I(0))
        bk=[m.unit]
        for j in range(1,J+1):
            val=(mark*Q(n-j+1,n)*coeff[j-1]).upper() if j<=n else I(0)
            bk.append((coeff[j].upper(),val,I(0)))
        v=[tuple(sum((m.times(v[i],bk[k-i])[d] for i in range(k+1)),I(0))
                 for d in range(3)) for k in range(J+1)]
    return v


@cache
def volume(x):
    val=prod(Q(p-2,p-1) for p in small if p<=x)
    if x<=CUTOFF:return I(val)
    s,_,_=local(CUTOFF,x)
    t=-s[1]-s[2]/2-Interval(0,(s[3]/(3*(1-Q(1,CUTOFF)))).hi)
    return val*Interval(exp(m.lower(t)).lo,exp(m.upper(t)).hi)


def activate():
    m.small=small; m.rank=ranks; m.prime_at=prime_at
    m.scalar,m.signed,m.marked=scalar,signed,marked
    m.volume=lambda x:m.lower(volume(x));m.volume_upper=lambda x:m.upper(volume(x))
    both.abc.cache_clear()

menus={
    60:(( (7,53,359,652),(7,29,359,652),(5,19,359,652),(5,13,359,652),(5,11,239,652),
           (11,13,139,430),(7,11,73,430),(5,7,41,430),(5,5,19,410)),
        (1721,12344,64693,224989,776742,3558867,30064823,199187693)),
    68:(( (13,137,661,632),(7,61,661,652),(7,31,661,652),(5,23,661,652),(5,17,587,652),
           (5,13,281,652),(11,17,167,430),(7,11,89,430),(5,11,47,430),(5,5,23,410)),
        (1207,23470,157370,751884,2895238,18524303,117458349,905884268,5812531345)),
    73:(( (13,151,941,632),(7,67,941,652),(7,37,941,652),(5,29,941,652),(5,17,641,652),
           (5,17,313,652),(11,17,181,430),(7,13,101,430),(5,11,53,430)),
        (7454,136603,794550,4526562,23533866,130560390,1081226091,8539104729))}

def fixed_menu(l,r,Z,beta,cap):
    data,gates=menus[int(l)]
    rows=[(h,i,j,tuple(map(int,str(d)))) for h,i,j,d in data]
    prices=[tuple(both.rounded(x) for x in (m.upper(p),a,c)) for p,a,c in (both.abc(*row) for row in rows)]
    return Q(15,32),list(gates),rows,prices


def first_two():
    old=z.old;old.primes=small
    def coefficients(h,w,j):
        moment0,mass,mark=both.abc(h,w,w,(j,))
        return (m.lower(moment0) if j==5 else m.upper(moment0)),mass,I(mark)
    old.coefficients=coefficients
    for l,r,Z,fraction,switch in (
        (Q('42.83'),Q(52),Q('4.45'),Q(5,8),('.187540948397','.188716091331')),
        (Q(52),Q(60),Q('5.19'),Q(1),('.176584574376','.180546879027'))):
        _,o,_=z.low.ordinary(l,r,Z,l,factor=fraction)
        if l==52:
            cap=179;h=max(p for p in small if p*p<=4*cap)
            _,A,C=coefficients(h,cap,2)
            repay=(A*log(prod(p for p in small if p<=cap))+C*ranks(cap))/2
            assert repay.hi < coefficients(7,cap,5)[2].lo
            o=[v+6*old.slope*exp(-L/2)*repay/volume(cap) for L,v in zip((l,r),o)]
        square=Q(import_module('r009-low-square-all').price(l,Z).hi)
        net=z.outer.mixed(l,r,tuple(map(m.lower,o)),tuple(I(Q(t)) for t in switch),square)
        assert net.lo>0
        print(l,r,'ordinary',*[as_text(x,False,12) for x in o],flush=True)
        print('paired published switch',as_text(net,False,12),flush=True)


if __name__=='__main__':
    import sys
    verify_paper_inputs()
    if '--wheel' not in sys.argv:moment=paper_prefix
    activate()
    both.choose_menu=fixed_menu
    first_two()
    for l,r,Z,beta,cap,head in ((60,68,Q('5.89'),Q('.3525'),359,7),
                               (68,73,Q('6.5'),Q('.3525'),661,17),
                               (73,80,Q('6.85'),Q('.3475'),941,23),
                               (80,90,Q(8),Q(65,192),2971,17)):
        if l==80:
            with redirect_stdout(StringIO()):
                o=terminal.verify(rows=terminal.strong_shapes,cuts=terminal.strong_gates,
                                  refund=True,full=True,refund_edges=[2,2971])[0]
            allrows=[(prime_at(k),prime_at(i),prime_at(j) if j else 2971,tuple(map(int,str(d))))
                     for k,i,j,d in terminal.strong_shapes]
            A0=max(both.rounded(both.abc(*u)[1]) for u in allrows)
            C0=max(both.rounded(both.abc(*u)[2]) for u in allrows)
            theta=log(prod(small))
            for x,y in ((179,661),(661,2971)):
                n=ranks(y)-ranks(x); amount=m.upper(moment(y,1)-moment(x,1))
                theta+=n*log(Q(n)/amount)
            assert both.abc(17,2971,2971,(5,))[2]>(A0*m.upper(theta)+C0*ranks(2971))/2
            gain=A0*(theta-ranks(2971)*log(2))/2
            V=volume(2971)
            o=[v+6*both.sigma*exp(-Q(L,2))*gain/V for L,v in zip((80,85,90),o)]
            o=[o[0],o[-1]]
        else:o=both.ordinary(Q(l),Q(r),Z,beta,cap,head)
        print(l,r,'ordinary',*[as_text(x,False,12) for x in o],flush=True)
        square=Q(import_module('r009-low-square-all').price(l,Z).hi)
        if l==80:
            # 941-prefix, two published counts, no prime enumeration above 941.
            ps=map(Q,('.174335240805','.202426163379'))
            fs=map(Q,('.022244237359','.000230572680'))
            ns=[v-p-f-Q('.000117134938')-square-Q('1e-12') for v,p,f in zip(o,ps,fs)]
            assert min(v.lo for v in ns)>I('.0001605').hi
            print('paired 941-prefix',*[as_text(v,False,12) for v in ns],flush=True)
            ps=map(Q,('.174335207648','.202426124879'))
            fs=map(Q,('.022195256247','.000229936621'))
            ns=[v-p-f-Q('.000117134928')-square-Q('1e-12') for v,p,f in zip(o,ps,fs)]
            print('paired original switch',*[as_text(v,False,12) for v in ns],flush=True)
        else:
            pair={60:('.170917055400','.171546182371'),68:('.164051344226','.170784419195'),
                  73:('.171511252707','.179417067692')}[l]
            net=z.outer.mixed(Q(l),Q(r),tuple(map(m.lower,o)),tuple(I(Q(t)) for t in pair),square)
            assert net.lo>I('.0001754').hi
            print('paired published switch',as_text(net,False,12),flush=True)
    print('prime-moment arguments',sorted(ends),flush=True)
    print('cofactor groups, three-factor adjustments, local blocks',
          len(pair_calls),len(corrections),len(ranges),flush=True)
    print('rough arguments',len(rough_args),sorted(rough_args),'physical marks',len(physical_marks),sorted(physical_marks),flush=True)
    print('complete-period endpoints and tail entries',len(periods),sorted(periods),len(partial_atoms),
          'distinct cofactor prefixes',len({(p,int(m.lower(wheel_moment(x//p,0)))) for x,p in pair_calls}),
          'distinct triples',len({p*k for x,p,k in corrections}),flush=True)
