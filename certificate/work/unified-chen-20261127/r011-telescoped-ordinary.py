"""Positive tails at moving gates for the ordinary marked-prime sum."""
from contextlib import ExitStack,contextmanager
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from unittest.mock import patch
from math import exp, log
import sys

raw = import_module("r011-one-raw-moment-audit")
I, B = raw.I, raw.B
kernel = raw.switch
sigma = Q(50,193)
S = Q(6)*sigma
fees = ((".1781616410",".1884558924"),(".1656381028",".1803612487"),
        (".1677019001",".1653219623"),(".1528949962",".1642402810"),
        (".1670068516",".1818492687"),(".1908298098",".1995085703"),
        (".1952710993",".2010367127"))


@contextmanager
def source():
    with ExitStack() as e:
        e.enter_context(patch.object(raw.loc.paper,"paper_prefix",raw.raw))
        e.enter_context(patch.object(raw.loc,"moments",raw.moments))
        e.enter_context(raw.ordinary.pricing(kind="compact",marks="tanall"))
        yield


@cache
def physical(cap,j):
    l = import_module("r011-low-single-family")
    allowed=tuple(sorted({p for p in (*l.d.local.paper.small,*l.fiber.common.prefixes,5500,cap) if p<=cap}))
    heads=tuple(p for p in l.d.local.paper.small if p<=cap)
    t=8*Q(3,2)**j
    T=l.near(min(cap,t),allowed)
    I0=min(T,l.radical(t,allowed,0 if j>=10 else 5))
    h=min(I0,l.radical(I0,heads,0 if j>=10 else Q(1,2),Q(19,20) if j>=10 else 2))
    return h,I0,T,632 if j>=10 else 430


@cache
def price_at(cap,j):
    head,inn,top,digits=physical(cap,j)
    p,a,c=raw.ordinary.d.both.abc(head,inn,top,tuple(map(int,str(digits))))
    return tuple(map(raw.ordinary.d.both.rounded,(raw.hi(p),a,c)))


@cache
def table(cap):
    allrows = {}
    for j in range(29):
        shape = physical(cap,j)
        if shape in allrows:continue
        allrows[shape]=(j,price_at(cap,j))
    return tuple(allrows.values())


@cache
def rootdata(idx,head):
    l,r,z,b = map(Q,kernel.rows[idx][:4])
    cap=kernel.rows[idx][4]
    w=raw.log(cap)
    dat=raw.m.scalar(2,cap)
    gap = Q(".002584")-raw.m.scalar(71,cap)[4]-raw.lo(Q(1,2)+dat[0]-dat[5]-raw.log_interval(w)-Q(".261497213"))
    energy=2*raw.exp(-b*l/2)/(b*l)
    rho=lambda x:Q(".12")*x*raw.exp(-x/2)
    if b*r>Q("18.42"):energy=raw.check.maxbox(energy,rho(Q("18.42")))
    if idx==5:energy=rho(b*l)
    theta=raw.log(2)+2*raw.loc.capped_refund(head,cap,Q(1),Q(0))
    root,_,star=raw.ordinary.d.both.abc(head,cap,cap,(5,))
    return w,gap+energy,theta,root,star,raw.loc.paper.volume(cap)


def directed(row,head,weights,gates,L,primitive="old",interval=False):
    l,r,z,b = map(Q,kernel.rows[row][:4])
    c=kernel.rows[row][4]
    w,endpoint,theta,rt,star,V=rootdata(row,head)
    ps,aa,cc=zip(*weights)
    assert len(gates)+1==len(ps)
    assert all(p<=q and a>=x and d>=y for (p,a,d),(q,x,y) in pairwise(weights))
    top = I(b*r-(r-l)/2)
    for u in gates:assert u.lo>=w.lo and u.hi<=top.hi
    assert all(u.hi<=v.lo or u==v for u,v in pairwise(gates))
    ex=raw.check.exponential; ln=raw.log_interval
    if primitive=="one":G=lambda s:I(1)/(s-Q(8,5))
    elif primitive=="rational":
        k=1+I(1)/(w-3);G=lambda s:I(1)/(s-k)
    else:G=lambda s:I(1)/s+w/(w-2)/(s*s)
    cost=ps[0]*(ln(I(b*L)/w)+endpoint)
    for j,u in enumerate(gates):
        v=u+(L-l)/2
        cost+=I(ps[j+1]-ps[j])/(1-ex(-u))*ln(I(b*L)/v)
        cost+=S*(aa[j]-aa[j+1]+(cc[j]-cc[j+1])*G(v))*ex(u-l/2)
    cost+=raw.check.times_exp(S*(aa[-1]+cc[-1]*G(I(b*L))),(b-Q(1,2))*L)
    rem=raw.check.maxbox(I(0),2*I(star)-aa[0]*theta-cc[0]*(theta/w+c*(G(w)-I(1)/w)))
    cost+=raw.check.times_exp(S*rem,-L/2)
    pole=Q(3,5)*(1+ps[-1]*(ln(I(b*r)/w)+endpoint)/(2*V))
    if not interval:assert pole.hi < I(2).lo
    answer=(rt-cost/2)/V-12*raw.exp(-L/2)
    return answer if interval else raw.lo(answer)


def proxy(row,js=range(29),spacing=0):
    l,r,_,b=map(Q,kernel.rows[row][:4]); cap=kernel.rows[row][4]
    lookup=dict(table(cap))
    byval={v:j for j,v in lookup.items() if j in js}
    keys=list(byval)
    cells=raw.low.lines(keys,l,r)
    xmin=S*cap*raw.exp(-l/2);xmax=S*raw.exp((b-Q(1,2))*r)
    i=max(0,sum(q<raw.lo(xmin) for q,_,_ in cells)-2)
    j=sum(q<raw.lo(xmax) for q,_,_ in cells)
    chosen=[keys[k] for _,_,k in cells[i:j]]
    weights=[(p,max(w[1] for w in chosen[j:]),max(w[2] for w in chosen[j:])) for j,(p,_,_) in enumerate(chosen)]
    # The witness supplies its own gates even if the upper-priced lines cross in a different order.
    w=raw.log(cap); z=I(b*r-(r-l)/2); gates=[]
    for q,_,_ in cells[i+1:j]:
        v=raw.log(q)+l/2-raw.log(S)
        if spacing:
            vg=raw.lo(v)*spacing+Q(1,2)
            v=I(Q(vg.__floor__(),spacing))
        gates.append(raw.check.maxbox(w,raw.check.minbox(z,v)))
    return [byval[x] for x in chosen],weights,gates


ends=((10,1),(13,2),(17,2),(19,3),(21,4),(23,6))
short_menus=((10,8,6,4,3,2,1),(14,10,8,6,4,2),(14,10,9,7,5,3,2),
             (17,11,9,7,5,3),(21,18,16,14,12,11,10,9,8,7,6,5,4),
             (23,20,17,14,12,11,10,9,8,7,6))
short_48=(short_menus[0],(12,8,6,4,2),*short_menus[2:4],
          (21,18,14,12,11,10,9,8,7,6,5,4),short_menus[5])


def improved_gate(row,js,spacing,kind="first",primitive="old"):
    l,r,_,b=map(Q,kernel.rows[row][:4]); cap=kernel.rows[row][4]
    _ix,weights,_=gates_for(row,js,0)
    w=raw.log(cap); top=I(b*r-(r-l)/2); gs=[]
    for (p,a,z),(q,d,e) in pairwise(weights):
        base=raw.log((q-p)/S)+l/2
        default=raw.log((l+r)*(a-d)/8+z-e)
        initial=raw.check.maxbox(w,raw.check.minbox(top,base-default))
        if kind=="first":
            slope=initial+(r-l)/4
            final=base-raw.log_interval((a-d)*slope+(z-e))
        elif kind=="center":final=base-default
        else:raise ValueError(kind)
        if spacing:
            k=(raw.lo(final)*spacing+Q(1,2)).__floor__()
            assert k==(raw.hi(final)*spacing+Q(1,2)).__floor__()
            final=I(Q(k,spacing))
        gs.append(raw.check.maxbox(w,raw.check.minbox(top,final)))
    return js,weights,gs


def consecutive(row,stride,spacing,phase=0):
    l,r,_,b=map(Q,kernel.rows[row][:4]); cap=kernel.rows[row][4]
    lookup=dict(table(cap))
    highest,lowest=ends[row]
    js=[j for j in range(highest,lowest-1,-1)
        if j in lookup and (j in (highest,lowest) or (j-phase)%stride==0)]
    return gates_for(row,js,spacing)


def gates_for(row,js,spacing):
    l,r,_,b=map(Q,kernel.rows[row][:4]); cap=kernel.rows[row][4]
    weights=[price_at(cap,j) for j in js]
    root_count=0; boundmax=Q(0)
    for j in js:
        head,inn,t,ds=physical(cap,j)
        for n,dg in enumerate(map(int,str(ds))):
            if n>raw.m.rank(t)-raw.m.rank(inn):continue
            dk=min(dg,raw.m.rank(inn)-raw.m.rank(head))
            root_count=max(root_count,1+raw.m.rank(head)+dk+n)
            bound=raw.ordinary.d.grid.b_log_head(head)+dk*raw.log(inn)+n*raw.log(t)+b*r
            boundmax=max(boundmax,raw.hi(bound))
            assert raw.hi(bound)<128
    assert root_count<=16
    assert root_count<=13 and boundmax<79
    w=raw.log(cap); top=I(b*r-(r-l)/2)
    assert all(p<q and a>=d and z>=e for (p,a,z),(q,d,e) in pairwise(weights)),js
    gates=[]
    for (p,a,z),(q,d,e) in pairwise(weights):
        gate=raw.log((q-p)/((l+r)*(a-d)/8+z-e))+l/2-raw.log(S)
        if spacing:
            k=(raw.lo(gate)*spacing+Q(1,2)).__floor__()
            assert k==(raw.hi(gate)*spacing+Q(1,2)).__floor__()
            gate=I(Q(k,spacing))
        gates.append(raw.check.maxbox(w,raw.check.minbox(top,gate)))
    return js,weights,gates


def floor_net(k,l,r,a,b):
    sl,sr=map(B,fees[k]);oa=B(kernel.rational(a).lo);ob=B(kernel.rational(b).lo)
    if oa.lo>ob.hi:
        val=ob-sr if sr.lo>=sl.hi else min(oa,ob,key=lambda s:s.lo)-max(sl,sr,key=lambda s:s.hi)
    else:
        val=raw.sieve632.interval_lower(oa,ob,sl,sr,l,r)
    return val.lo-B(kernel.rows[min(k,5)][7]).hi-B("1e-12").hi


def single_obstruction(row):
    l,r=map(Q,kernel.rows[row][:2]); cap=kernel.rows[row][4]
    head=(7,7,7,17,23,13)[row]
    endpoint=l if row<5 else Q(85)
    if row==5:head=23
    all_rows=table(cap)
    upper=max(raw.hi(directed(row,head,[physical_price],[],endpoint,"one",True))
              for _,physical_price in all_rows)
    reference=Q(fees[row if row<5 else 6][0])+Q(kernel.rows[row][7])+Q("1e-12")
    print("single-weight ceiling",float(endpoint),len(all_rows),float(upper),float(upper-reference),flush=True)


def run_row(row,js,spacing,step=None,phase=0,short=False,kind="center",primitive="old",rule=0):
    l,r=map(Q,kernel.rows[row][:2])
    if rule:
        hi,lo=short_menus[row][0],short_menus[row][-1]
        ids=[i for i in range(hi,lo-1,-1) if i in dict(table(kernel.rows[row][4]))
             and (i in (hi,lo) or i<=rule or not i%2)]
        ix,weights,gates=improved_gate(row,ids,spacing,kind,primitive)
    elif short:ix,weights,gates=improved_gate(row,(short_48 if short==48 else short_menus)[row],spacing,kind,primitive)
    else:ix,weights,gates=proxy(row,js,spacing) if step is None else consecutive(row,step,spacing,phase)
    heads=(7,7,7,17,23,13)
    segments=[(l,r,heads[row],row)] if row<5 else [(l,Q(85),13,5),(Q(85),r,23,6)]
    nets=[]
    for u,v,h,k in segments:
        oa,ob=(directed(row,h,weights,gates,t,primitive) for t in (u,v))
        net=floor_net(k,u,v,oa,ob)
        nets.append(float(net))
        print(float(u),len(ix),ix,[round(float(raw.lo(z)),3) for z in gates],float(oa),float(ob),float(net),flush=True)
    return nets


def search(row,grid=2):
    from math import ceil,floor
    from collections import defaultdict
    l,r,_,b=map(float,map(Q,kernel.rows[row][:4]));c=kernel.rows[row][4]
    w,z=log(c),b*r-(r-l)/2
    ps={j:tuple(map(float,v)) for j,v in table(c)}
    head=(7,7,7,17,23,13)[row]
    cast=lambda x:float(raw.lo(I(x)))
    _,end,th,rt,star,V=map(cast,rootdata(row,head))
    if row==5:
        _,_,th2,rt2,star2,V2=map(cast,rootdata(row,23))
    points=(l,r) if row<5 else (80.,85.,85.,90.)
    sf=float(S)
    G=lambda t:1/t+w/(w-2)/(t*t)
    starts={};terms={}; nums={}
    for j,(p,a,C) in ps.items():
        starts[j]=[];terms[j]=[]
        for k,t in enumerate(points):
            rr,st,the=(rt2,star2,th2) if k>=2 else (rt,star,th)
            remain=max(0,2*st-a*the-C*(the/w+c/(w*(w-2))))
            base=p*(log(b*t/w)+end)+sf*exp(-t/2)*remain
            starts[j].append(rr/V-12*exp(-t/2)-base/(2*V))
            terms[j].append(-sf*exp((b-.5)*t)*(a+C*G(b*t))/(2*V))
    gs=[w]+[n/grid for n in range(ceil(w*grid),floor(z*grid)+1)]+[z]
    for i,(p,a,C) in ps.items():
        for j,(q,d,e) in ps.items():
            if not(i>j and q>p and a>=d and C>=e):continue
            es=[]
            for u in gs:
                es.append(tuple(-((q-p)*log(b*t/(u+(t-l)/2))/(1-exp(-u))
                    +sf*exp(u-l/2)*(a-d+(C-e)*G(u+(t-l)/2)))/(2*V) for t in points))
            nums[i,j]=es
    caps=[tuple(map(float,fees[row]))] if row<5 else [tuple(map(float,fees[5])),tuple(map(float,fees[6]))]
    def net(v):
        mn=100
        for k,(x,y) in enumerate(caps):
            a,b0=v[2*k:2*k+2]
            ll,rr=points[2*k:2*k+2]; h=(rr-ll)/8; gap=1-exp(-h)
            val=min(a-x,b0-y)
            if b0>a and y>x:
                stationary=h*(y-x)/((b0-a)*gap)
                if 1<stationary<exp(h): val=min(val,a-x-(y-x)/gap+(b0-a)*(1+log(stationary))/h)
            mn=min(mn,val-float(kernel.rows[row][7])-1e-12)
        return mn
    best={}
    for leftweight in (0,.25,.5,.75,1):
        if row<5: ws=(leftweight,1-leftweight)
        else: ws=(leftweight/2,(1-leftweight)/2,leftweight/2,(1-leftweight)/2)
        dot=lambda x:sum(a*b for a,b in zip(x,ws))
        add=lambda x,y:tuple(a+b for a,b in zip(x,y))
        paths={i:(dot(vec),vec,[i],[]) for i,vec in starts.items()}
        opts={e:max(range(len(vals)),key=lambda k:dot(vals[k])) for e,vals in nums.items()}
        for size in range(1,20):
            new={}
            for i,(value,vec,path,gates) in paths.items():
                final=add(vec,terms[i]); score=net(final)
                if size not in best or score>best[size][0]:
                    best[size]=(score,path,gates,final)
                for j in ps:
                    if (i,j) not in opts:continue
                    g=opts[i,j]
                    if gates and g<gates[-1]:continue
                    nv=add(vec,nums[i,j][g]); ns=dot(nv)
                    if j not in new or ns>new[j][0]:new[j]=(ns,nv,path+[j],gates+[g])
            paths=new
    print('row',row,[(n,round(x[0],6)) for n,x in best.items() if n<16],flush=True)
    k=min(n for n,v in best.items() if v[0]>.00005)
    for n in (k,min(19,k+1)):
        score,path,gi,final=best[n];gates=[gs[i] for i in gi]
        print('candidate',row,n,score,path,[round(x,3) for x in gates],final,flush=True)
        if n!=k:continue
        deg=[dict(table(c))[i] for i in path]
        wh=raw.log(c); zz=I(Q(kernel.rows[row][3])*Q(kernel.rows[row][1])-(Q(kernel.rows[row][1])-Q(kernel.rows[row][0]))/2)
        U=[wh if i==0 else zz if i==len(gs)-1 else I(Q(str(gs[i]))) for i in gi]
        actual=[directed(row,head if i<2 else 23,deg,U,Q(str(t))) for i,t in enumerate(points)]
        actual_net=min(floor_net(min(row+i//2,6),Q(str(points[i])),Q(str(points[i+1])),actual[i],actual[i+1])
                       for i in range(0,len(points),2))
        print('verified',row,float(actual_net),flush=True)


if __name__=="__main__":
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument("--stride",type=int,default=1)
    parser.add_argument("--offset",type=int,default=0)
    parser.add_argument("--spacing",type=int,default=0)
    parser.add_argument("--step",type=int)
    parser.add_argument("--phase",type=int,default=0)
    parser.add_argument("--search",action="store_true")
    parser.add_argument("--obstruction",action="store_true")
    parser.add_argument("--short",action="store_true")
    parser.add_argument("--short-48",action="store_true")
    parser.add_argument("--kind",choices=("first","center"),default="center")
    parser.add_argument("--primitive",choices=("old","one","rational"),default="old")
    parser.add_argument("--rule",type=int,default=0)
    parser.add_argument("--rows",nargs="+",type=int,default=range(6))
    args=parser.parse_args()
    with source():
        for i in args.rows:
            if args.obstruction:single_obstruction(i)
            elif args.search:search(i,args.spacing or 2)
            else:run_row(i,set(range(args.offset,29,args.stride))|{0,28},args.spacing,args.step,args.phase,
                         48 if args.short_48 else args.short,args.kind,args.primitive,args.rule)
