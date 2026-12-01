"""Generate ordinary gates from the fixed raw-moment paper table."""
from fractions import Fraction as F
from importlib import import_module
from contextlib import redirect_stdout
from io import StringIO
from math import prod

ordinary = import_module('r009-ordinary-log-product')
both, m, I = ordinary.both, ordinary.m, ordinary.I
shapes = (
    (2,3,11,410), (2,5,19,430), (2,7,81,652), (2,8,145,652),
    (2,11,255,652), (3,14,0,652), (3,6,31,430), (3,23,0,652),
    (4,8,52,430), (5,44,0,632),
)
middle_ranges = (
    (60,68,'5.89','.3525',359,7,'.170947685774','.171547582326','.000857828'),
    (68,73,'6.5','.3525',661,17,'.164076406997','.170787984399','.000461775'),
    (73,80,'6.85','.3475',941,23,'.171557783020','.179420702993','.000324532'),
)


def initialize():
    ordinary.moment = ordinary.paper_prefix
    ordinary.activate()
    ranks = {n+len(ordinary.small):x for x,(n,_,_) in ordinary.paper_moments.items()}
    m.prime_at = lambda i: ordinary.small[i-1] if i<=len(ordinary.small) else ranks[i]


def envelope(rows, prices, l, r, beta, cap, keep_early=False):
    speed = F(15,32)
    slope = [(l+r)*a/8+c for _,a,c in prices]
    active, start = [], []
    for i in sorted(range(len(prices)),key=lambda j:(prices[j][0],slope[j])):
        while active and slope[active[-1]]>slope[i]:
            k=active[-1]
            cross=(prices[i][0]-prices[k][0])/(slope[k]-slope[i])
            if cross>start[-1]: break
            active.pop();start.pop()
        if not active:
            active.append(i);start.append(F(0))
        elif slope[active[-1]]>slope[i]:
            active.append(i);start.append(cross)
    scale=F(193,300)*both.exp((l+r)/4-speed*(r-l)/2)
    gates=[both.nearest(scale*x) for x in start[1:]]
    if keep_early:
        gates=[max(cap+i+1,g) for i,g in enumerate(gates)]
    while gates and gates[0]<=cap:
        del gates[0],active[0]
    while gates and m.lower(both.log(gates[-1]))+speed*(r-l)>=beta*r:
        gates.pop();active.pop()
    return speed,gates,[rows[i] for i in active],[prices[i] for i in active]


def menu(l,r,Z,beta,cap):
    n=m.rank(cap)
    s=Z/8*m.root(Z/8)
    rows=[]
    for k,i,j,degrees in shapes:
        iy=max(k,min(n,both.nearest(i*s)))
        iz=max(iy,min(n,both.nearest(j*s))) if j else n
        rows.append((m.prime_at(k),m.prime_at(iy),m.prime_at(iz),tuple(map(int,str(degrees)))))
    prices=[tuple(both.rounded(x) for x in (m.upper(p),a,c)) for p,a,c in (both.abc(*row) for row in rows)]
    return envelope(rows,prices,l,r,beta,cap)


def run_middle(start=None):
    initialize()
    both.choose_menu=menu
    for l,r,Z,beta,cap,h,c0,c1,square in middle_ranges:
        if start is not None and l!=start:continue
        args=(F(l),F(r),F(Z),F(beta),cap)
        _,gates,_,_=menu(*args)
        ends=both.ordinary(*args,h)
        net=ordinary.z.outer.mixed(F(l),F(r),[m.lower(o) for o in ends],
                                   [I(F(c0)),I(F(c1))],F(square))
        print(l,r,'gates',gates,'ordinary',*[ordinary.as_text(o,False,12) for o in ends],
              'net',ordinary.as_text(net,False,12),flush=True)
        assert net.lo>I(F('.00014488')).hi


def tail_prices(rows):
    physical=[(m.prime_at(k),m.prime_at(i),m.prime_at(j) if j else 2971,
               tuple(map(int,str(d)))) for k,i,j,d in rows]
    prices=[tuple(both.rounded(x) for x in (m.upper(p),a,c))
            for p,a,c in (both.abc(*row) for row in physical)]
    return prices


def last(templates,show=False,keep_early=True):
    l,r=F(80),F(90)
    speed,gates,rows,v=envelope(templates,tail_prices(templates),l,r,F(65,192),2971,keep_early)
    with redirect_stdout(StringIO()):
        o=ordinary.terminal.verify(rows=rows,cuts=gates,speed=speed,refund=True,
                                   full=True,refund_edges=[2,2971])[0]
    a=max(x[1] for x in v); c=max(x[2] for x in v)
    th=both.log(prod(ordinary.small))
    for x,y in ((179,661),(661,2971)):
        n=m.rank(y)-m.rank(x)
        th+=n*both.log(F(n)/m.upper(ordinary.moment(y,1)-ordinary.moment(x,1)))
    assert both.abc(17,2971,2971,(5,))[2]>(a*m.upper(th)+c*m.rank(2971))/2
    gain=a*(th-m.rank(2971)*both.log(2))/2/ordinary.volume(2971)
    totals=[q+6*both.sigma*both.exp(-L/2)*gain for L,q in zip((l,r),(o[0],o[-1]))]
    costs=[sum(map(F,col)) for col in (('.174695566741','.021677579495'),
                                         ('.202844548899','.000224708885'))]
    fixed=F('.000117135204')+F('.000102725')+F('1e-12')
    margins=[w-c-fixed for w,c in zip(totals,costs)]
    if show:
        print('80 90','gates',gates,'ordinary',*[ordinary.as_text(w,False,12) for w in totals],
              'net',*[ordinary.as_text(w,False,12) for w in margins],flush=True)
    return rows,gates,margins


def snapped_templates(factor):
    ranks=range(1,len(ordinary.small)+1)
    available=sorted({*ranks,*(len(ordinary.small)+n for n,_,_ in ordinary.paper_moments.values())})
    def snap(value):
        return min(available,key=lambda r:(abs(r-value),r))
    return [(k,snap(max(k,factor*i)),snap(max(k,factor*i,factor*j)) if j else 0,d)
            for k,i,j,d in shapes]


def last_template():
    ranks=sorted({*range(1,len(ordinary.small)+1),
                  *(len(ordinary.small)+n for n,_,_ in ordinary.paper_moments.values())})
    def snap(q):
        return min(ranks,key=lambda j:(abs(j-q),j))
    rows=[]
    for j in range(6):
        for s in (F(3,5),F(1)):
            u=36*s*F(21,10)**j
            h=3+j if j<2 else 1+j//2
            i=both.nearest(m.root(u)*(1 if j<2 else F(2,3)))
            rows.append((h,i,snap(u),430 if j<2 else 652))
    rows.extend((4+j,snap(36*F(5,4)**j),0,632) for j in range(3))
    return rows


def run_last():
    initialize()
    rows,gates,margins=last(last_template(),True)
    assert len(rows)==15 and len(gates)==14
    assert min(m.lower(v) for v in margins)>F('.0002139')


if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='80':
        run_last()
    else:
        run_middle(int(sys.argv[1]) if len(sys.argv)>1 else None)
        if len(sys.argv)==1:run_last()
