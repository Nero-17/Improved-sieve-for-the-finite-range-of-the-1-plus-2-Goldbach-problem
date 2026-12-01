"""Independent telescoped Abel computation for the fixed-support line gates."""
from contextlib import ExitStack
from fractions import Fraction as Q
from importlib import import_module
from unittest.mock import patch

grid=import_module('r009-low-fixed-grid')
local,m,b=grid.local,grid.m,grid.both
from bounds import I,as_text,exp,exp_times,log,log_interval


def rounded_up(x):
    return Q((10**6*x+Q(1,3)).__floor__()+1,10**6)


def floor_box(x):
    a,b=m.lower(x),m.upper(x)
    assert a.__floor__()==b.__floor__()
    return a.__floor__()


def line_gates(ix,l,r,beta,cap):
    columns=[]
    for head,inner,outer,code in grid.supports[ix]:
        main,mass,mark=b.abc(head,inner,outer,tuple(map(int,str(code))))
        columns.append(tuple(rounded_up(x) for x in (m.upper(main),mass,mark)))
    p,a,d=map(tuple,zip(*columns))
    slopes=[(l+r)*x/8+y for x,y in zip(a,d)]
    assert all(u<v for u,v in zip(p,p[1:]))
    assert all(u>v for u,v in zip(slopes,slopes[1:]))
    scale=Q(3,5)*exp(l/2)
    crossings=[scale*(v-u)/(x-y) for u,v,x,y in zip(p,p[1:],slopes,slopes[1:])]
    assert all(x.hi<y.lo for x,y in zip(crossings,crossings[1:]))
    floor=floor_box(exp(l/2-(Q(1,2)-beta)*r))
    prior=[floor_box(x+Q(1,2)) for x in crossings]
    gates=[max(cap+j,min(old,floor)) for j,old in enumerate(prior,1)]
    assert cap+len(gates)<=floor
    assert all(u<v for u,v in zip([cap,*gates],gates))
    assert log(gates[-1]).hi<I(beta*r-(r-l)/2).lo
    assert log(gates[-1]).hi<I(beta*l).lo and log(gates[-1]).hi<I(l/2).lo
    assert min(gates)>0 and len(gates)+1==len(columns)
    nearest_margin=min(Q(1,2)-max(abs(m.lower(v)-a),abs(m.upper(v)-a))
                       for v,a in zip(crossings,prior))
    assert nearest_margin>0
    suffix=lambda v:tuple(max(v[j:]) for j in range(len(v)))
    return p,suffix(a),suffix(d),gates,prior,floor,crossings,nearest_margin


def ordinary_end(l,r,beta,c,head,p,a,d,gates):
    roots=local.paper.volume(c)
    root,_,root_mark=b.abc(head,c,c,(5,))
    credit=local.capped_refund(head,c,a[0],d[0])
    assert 0<=credit<=root_mark
    sm=m.scalar(2,c)
    D=m.lower(Q(1,2)+sm[0]-sm[5]-log_interval(log(c))-Q('.261497213'))
    tail=Q('.002584')-m.scalar(71,c)[4]
    ey=m.upper(2*exp(-beta*l/2)/(beta*l))
    if beta*r>Q('18.42'):
        ey=max(ey,m.upper(Q('.12')*Q('18.42')*exp(Q('-9.21'))))
    if l==80:
        assert I(beta*l).lo>log(10**8).hi
        ey=m.upper(Q('.12')*(beta*l)*exp(-beta*l/2))
    K=I(p[0]*(tail-D)+p[-1]*ey)
    delta=[v-u for u,v in zip(p,p[1:])]
    h=[log(g) for g in gates]
    thresholds=[]
    for i,(g,x,w) in enumerate(zip(gates,h,delta),1):
        K+=I(Q('1.52')*w)/(g*x)
        xmax=x+(r-l)/2
        assert xmax.hi<log(10**8).lo or xmax.lo>log(10**8).hi
        if xmax.lo>log(10**8).hi:
            K+=Q('.000222')*w
            thresholds.append(i)
    out=[]
    for L in (l,r):
        moving=[x+(L-l)/2 for x in h]
        # Telescope in the principal coefficients before the interval operations.
        H=K+p[-1]*log(beta*L)-p[0]*log_interval(log(c))
        H-=sum((w*log_interval(x) for w,x in zip(delta,moving)),I(0))
        assert m.lower(root)>m.upper(H)/2
        inner=I(0)
        for g,x,u,v,u1,v1 in zip(gates,moving,a,a[1:],d,d[1:]):
            inner+=g*(Q('1.002')*(u-v)+(u1-v1)*(I(1)/x+I('1.5')/(x*x)))
        up=beta*L
        outer=Q('1.002')*a[-1]+d[-1]*(1/up+Q('1.5')/up**2)
        nonprincipal=2*exp_times(root_mark-credit,-L/2)
        nonprincipal+=exp_times(m.upper(inner),-l/2)+exp_times(outer,(beta-Q(1,2))*L)
        cost=m.upper(12*exp(-L/2)+3*b.sigma*nonprincipal/m.lower(roots))
        lower=(m.lower(root)-m.upper(H)/2)/m.upper(roots)-cost
        out.append(lower)
    return tuple(out),tuple(thresholds)


def continuous(ix,l,r,ordinary,cost):
    left,right=ordinary
    start,finish,sq=map(Q,cost)
    endpoints=I(min(left-start,right-finish))
    which='left' if left-start<=right-finish else 'right'
    if ix==5:
        assert left<right
    elif right>left and finish>start:
        k=(r-l)/8
        inc=I(finish-start)/(1-exp(-k))
        ratio=inc*k/(right-left)
        if ratio.lo>I(1).hi and ratio.hi<exp(k).lo:
            endpoints=left-start-inc+(right-left)/k*(1+log_interval(ratio))
            which='interior'
        else:
            assert ratio.hi<=I(1).lo or ratio.lo>=exp(k).hi
    elif right<left and finish<start:
        assert l>8
    return endpoints-sq-Q('1e-12'),which


def run():
    lower=tuple(map(Q,('.000906903700','.001565457841','.000807152117','.000276854049',
                       '.001739960357','.000111443174')))
    with local.pricing(plain_tags=True), ExitStack() as locks:
        def forbidden(*args,**kwargs):
            raise AssertionError('old gate or endpoint generator called')
        for module,attr in ((grid,'fixed_table'),(grid.aggregate,'endpoints'),
                            (local.environment,'envelope'),(local.environment,'menu')):
            locks.enter_context(patch.object(module,attr,forbidden))
        for ix,(data,cost) in enumerate(zip(grid.parameters,grid.charges)):
            l,r,z,beta=map(Q,data[:4]);cap,head=data[4:]
            p,a,d,gs,prior,top,raw,margin=line_gates(ix,l,r,beta,cap)
            out,thresholds=ordinary_end(l,r,beta,cap,head,p,a,d,gs)
            net,where=continuous(ix,l,r,out,cost)
            assert m.lower(net)>lower[ix]
            clipped=[(i,g,before) for i,(g,before) in enumerate(zip(gs,prior),1) if g!=before]
            assert clipped==([(5,818312,833727)] if ix==0 else [(1,2972,1506)] if ix==5 else [])
            top_box=exp(l/2-(Q(1,2)-beta)*r)
            assert min(m.lower(top_box)-top,top+1-m.upper(top_box))>Q('.0148591')
            print(l,'ordinary',*[as_text(I(v),False,12) for v in out],
                  'net',as_text(net,False,12),'minimum',where,'gates',gs,flush=True)
            print('  ceiling',top,'clipped',clipped,'nearest margin>',as_text(I(margin),False,7),
                  'threshold gates',thresholds,'last log gap>',
                  as_text(beta*r-(r-l)/2-log(gs[-1]),False,12),flush=True)
            if ix in (0,5):
                changed=raw[-1] if ix==0 else raw[0]
                print('  before nearest',as_text(changed,False,7),as_text(changed,True,7),flush=True)


if __name__=='__main__':
    run()
