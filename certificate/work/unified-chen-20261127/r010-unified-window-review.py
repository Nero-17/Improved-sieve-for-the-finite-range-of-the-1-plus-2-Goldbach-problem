"""Check the published prime estimates on the shared 17 physical templates."""
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent/"r009-nine-windows"))
central=import_module("analytic-cap-principal")
local=import_module("r009-low-hermite-prices")
lower=import_module("r009-low-eight-prefix")
m,I=local.m,central.I
from bounds import log,exp,as_text

K=2971
prefix=(359,383,587,641,661,941,2213,2971)
common_menu=tuple((h,i,0 if t==K else t,d) for h,i,t,d in lower.terminal)+(
    (23,661,0,632),(7,71,5569,652),(7,47,2971,652))

def three_families():
    small=tuple(local.local.paper.small)
    choices=tuple(sorted((*small,*prefix,5500)))
    def snap(x):
        return min(choices,key=lambda p:(abs(x-p),p))
    def radical(radicand,scale,offset=Q(0)):
        # The lower prime wins each exactly equal-distance comparison.
        i=sum(1 for a,b in zip(small,small[1:]) if
              Q(a+b,2)<offset or (Q(a+b,2)-offset)**2<scale*scale*radicand)
        return small[i]
    rows=[]
    for k in range(4):
        inner=snap(112*Q(9,5)**k)
        rows.append((radical(inner,Q(15,16)),inner,0,632))
    for k in range(8):
        nominal=468*Q(3,2)**k
        inner=radical(nominal,Q(17,20))
        rows.append((max(5,radical(inner,Q(9,10))),inner,snap(nominal) if k<7 else 0,652))
    for k in range(5):
        top=snap(83*Q(7,5)**k)
        inner=radical(top,1,5)
        rows.append((radical(inner,2,Q(1,2)),inner,top,430))
    assert len(rows)==len(set(rows))==17
    return tuple(rows)

def spectral_prices(small,theta_mode):
    @cache
    def column(left,right,d):
        if right<=K:
            return small(left,right,7,False,d),m.scalar(left,right)[1]
        assert left<=K
        below=m.scalar(left,K)
        far_min,far_max=central.s.large_mass(right)
        mass=below[0]+far_min
        n=central.s.rank_bounds(right)[1]-m.rank(left)
        theta=(I(right)-I('.05')*m.root(right) if theta_mode=="buthe"
               else I(right)*Q(theta_mode))
        logsum=theta-log(2)-central.s.theta_lower(left)
        slots=[m.unit]
        for j in range(1,8):
            mean=1-d*mass/n
            slots.append((I(comb(n,j)*mean**j),
                          comb(n,j)*Q(j,n)*mean**(j-1)*logsum,I(0)))
        return slots,below[1]+far_max

    @cache
    def coefficients(head,inner,outer,degrees):
        stock=[]
        for d in (2,1):
            inside,si=column(head,inner,d)
            outside,so=([m.unit]+[m.zero]*7,0) if inner==outer else column(inner,outer,d)
            stock.append((inside,outside))
        result=m.zero
        for j,degree in enumerate(degrees):
            for k in range(degree+1):
                v=m.times(stock[0][0][k],stock[0][1][j])
                extra=2*max(0,int(k<degree)*si+int(j+1<len(degrees) and k<=degrees[j+1])*so-1)
                result=m.add(result,m.add(v,m.coeff(extra,m.times(stock[1][0][k],stock[1][1][j]))))
        factor=2**m.rank(head)*m.volume(head)
        return (m.upper(factor*result[0]),m.upper(factor*(result[1]
                    +result[0]*log(local.local.small_prefix(m.rank(head))[3])/2)))
    return coefficients

def alternative_rank(x,upper_rs,lower_rs):
    if x<=K:
        return m.rank(x),m.rank(x)
    v=log(x)
    ls,us=(None,None) if upper_rs and lower_rs else rank_original(x)
    if upper_rs in ("abel","chord","power"):
        v0=log(K)
        theta0=I(K)-I('1.95')*m.root(K)
        if upper_rs=="chord":
            integral=Q(x-K,2)*(I(1)/(v0*v0)+I(1)/(v*v))
        elif upper_rs=="power":
            integral=Q('1.35')*(I(x)/(v*v)-I(K)/(v0*v0))
        else:
            integral=I(x)/(v*v)*(1+I('3.25')/v)-I(K)/(v0*v0)*(1+I('3.25')/v0)
        us=m.upper(m.rank(K)+I(x)/v-theta0/v0+integral).__floor__()
    elif upper_rs=="dusart":
        us=m.upper(I(x)*(1+I('1.2762')/v)/v).__floor__()-1
    elif upper_rs:
        us=m.upper(I(x)*(1+I('1.5')/v)/v).__floor__()-1
    if lower_rs=="prefix":
        ls=m.rank(K)
    elif lower_rs=="dusart":
        ls=m.lower(I(x)/(v-1 if x>=5393 else v)).__ceil__()-1
    elif lower_rs:
        ls=m.lower(I(x)/v).__ceil__()-1
    return ls,us

rank_original=central.s.rank_bounds

def support(menu,T,l,r,head):
    nmax=m.rank(head)+5
    logmax=m.upper(local.direct.grid.b_log_head(head)+5*log(T))
    for h,i,t,d in menu:
        for j,degree in enumerate(map(int,str(d))):
            nmax=max(nmax,1+m.rank(h)+degree+j)
            logmax=max(logmax,m.upper(local.direct.grid.b_log_head(h)
                                    +degree*log(i)+j*log(min(t or T,T))+central.b*r))
    return nmax,logmax

def low_check(menu):
    l,r,T=Q(80),Q(90),K
    rows=tuple(dict.fromkeys((h,i,min(t or T,T),d) for h,i,t,d in menu))
    table=central.paper.paper_moments
    with patch.dict(table,{t:table[t] for t in prefix},clear=True),local.prices((11,37,179)):
        paid=[]; physical_by_price={}
        for h,i,t,d in rows:
            p,a,c=central.both.abc(h,i,t,tuple(map(int,str(d))))
            pp,aa,cc=[central.both.rounded(x) for x in (m.upper(p),a,c)]
            paid.append((pp,aa,cc,(l+r)*aa/8+cc))
            physical_by_price[(pp,aa,cc)]=(h,i,t,d)
        active=[]
        for p,a,c,s in paid:
            lower_bound=Q(0);upper_bound=None
            for other,_,_,slope in paid:
                if s<slope:lower_bound=max(lower_bound,(p-other)/(slope-s))
                if s>slope:
                    cut=(other-p)/(s-slope)
                    upper_bound=cut if upper_bound is None else min(upper_bound,cut)
            if upper_bound is None or lower_bound<upper_bound:
                active.append((lower_bound,p,a,c))
        active.sort()
        raw=[central.both.nearest(Q(3,5)*exp(l/2)*z[0]) for z in active[1:]]
        full=raw.copy()
        while len(raw)>1 and raw[1]<=T:
            del raw[0];del active[0]
        top=m.lower(exp(central.b*r-(r-l)/2)).__floor__()
        while raw and raw[-1]>=top:
            raw.pop();active.pop()
        gates=[max(T+i,g) for i,g in enumerate(raw,1)]
        assert all(x<y for x,y in zip([T,*gates],gates)) and gates[-1]<top
        _,p,a,c=map(tuple,zip(*active))
        physical=[physical_by_price[(x,y,z)] for x,y,z in zip(p,a,c)]
        def feasible(seq):
            count=m.rank(17)+5
            limit=m.upper(local.direct.grid.b_log_head(17)+5*log(T));at=None
            for H,inside,last,code in seq:
                for j,dd in enumerate(map(int,str(code))):
                    if j>m.rank(last)-m.rank(inside):continue
                    k=min(dd,m.rank(inside)-m.rank(H))
                    value=m.upper(local.direct.grid.b_log_head(H)+k*log(inside)+j*log(last)+central.b*r)
                    count=max(count,1+m.rank(H)+j+k)
                    if value>limit:
                        limit=value;at=H,inside,last,code,j,k
            return count, as_text(I(limit),True,8), at
        print("low all 17 feasible",feasible(rows),"active feasible",feasible(physical))
        a=[max(a[i:]) for i in range(len(a))];c=[max(c[i:]) for i in range(len(c))]
        ends,_=local.review.ordinary_end(l,r,central.b,T,17,p,a,c,gates)
        left,right,sq=map(Q,local.direct.grid.charges[5])
        assert ends[1]>ends[0]
        net=min(u-v for u,v in zip(ends,(left,right)))-sq-Q('1e-12')
        n,support_limit=support(rows,T,l,r,17)
        moment=m.scalar(2,T)
        dc=m.lower(Q(1,2)+moment[0]-moment[5]-central.log_interval(log(T))-Q('.261497213'))
        hsum=(central.log_interval(I(central.b*r)/log(T))+Q('.002584')-m.scalar(71,T)[4]-dc
               +Q('.12')*central.b*l*exp(-central.b*l/2))
        pole=Q(3,5)*(1+p[-1]*hsum/(2*central.paper.volume(T)))
        print("low physical",len(active),"raw",len(full),[g for g in full if g<=T],
              "above",sum(g>=top for g in full),"ends",[as_text(I(x),False,12) for x in ends],
              "net",as_text(I(net),False,12),"pole",as_text(pole,True,6),
              "support",n,float(support_limit))

def run(label,upper_rs=False,lower_rs=False,theta="buthe",gates_report=False,refund="buthe",abel_theta=None,menu=common_menu):
    table=central.paper.paper_moments
    needed={x:table[x] for x in prefix}
    out=[]
    with ExitStack() as stack:
        stack.enter_context(patch.dict(table,needed,clear=True))
        stack.enter_context(local.prices((11,37,179)))
        original_rank=m.rank
        def rank(x):
            if x>K:
                raise AssertionError("undeclared prime prefix")
            return original_rank(x)
        stack.enter_context(patch.object(m,"rank",rank))
        stack.enter_context(patch.object(central.s,"rank_bounds",lambda x:alternative_rank(x,upper_rs,lower_rs)))
        stack.enter_context(patch.object(central.s,"spec_kernel",lambda marked:spectral_prices(marked,theta)))
        old_theta=central.s.theta_lower
        def lower_theta(x):
            if refund=="buthe" or x<=K:
                return old_theta(x)
            prime_log=central.log(local.local.small_prefix(m.rank(179))[3])
            for left,right in ((179,661),(661,K)):
                count=m.rank(right)-m.rank(left)
                rec=m.upper(central.paper.paper_prefix(right,1)-central.paper.paper_prefix(left,1))
                prime_log+=count*central.log(Q(count)/rec)
            if refund=="dilate":
                count=max(0,central.s.rank_bounds(x)[0]-m.rank(K))
                prime_log+=count*log(K)
            if refund=="jensen":
                count=max(0,central.s.rank_bounds(x)[0]-m.rank(K))
                rec=central.s.large_mass(x)[1]
                if count:prime_log+=count*log(Q(count)/rec)
            return m.lower(prime_log)
        stack.enter_context(patch.object(central.s,"theta_lower",lower_theta))
        if abel_theta is not None:
            # The two sums over q use the same theta-bound constant.
            def substitute(value=0,*args):
                if value=="1.002":return Q(abel_theta)
                return Q(value,*args)
            stack.enter_context(patch.object(central,"Q",substitute))
        for l in range(90,108,3):
            r=l+3
            physical=m.lower(exp(central.a*(l+Q(6,5)))).__floor__()
            shapes=tuple(dict.fromkeys((h,i,min(physical,t or physical),d)
                                        for h,i,t,d in menu))
            nearest0=central.both.nearest
            raw=[]
            def nearest(v):
                value=nearest0(v)
                raw.append(value)
                return value
            details={}
            def observe(frame,event,arg):
                if frame.f_code is central.calc.__code__ and event=="return":
                    details.update({k:frame.f_locals[k] for k in ('principal','squ','gextra')})
                return observe if frame.f_code is central.calc.__code__ else None
            with patch.object(central,"shapes",shapes),patch.object(central.both,"nearest",nearest):
                if gates_report:sys.settrace(observe)
                try:values,n=central.calc(Q(l),Q(r),physical,23 if l==90 else 29,False,False)
                finally:sys.settrace(None)
            out.append(min(v-central.sw(l,L) for L,v in zip((l,r),values)))
            if gates_report:
                ceiling=m.lower(exp(central.b*r-Q(r-l,2))).__floor__()
                count_bound,log_bound=support(shapes,physical,l,r,23 if l==90 else 29)
                print(l,"raw",len(raw),"at/below T",[g for g in raw if g<=physical],
                      "smallest above",min(g for g in raw if g>physical),"above top",sum(g>=ceiling for g in raw),
                      "equal top",any(g==ceiling for g in raw),"pole",as_text(details['principal'],True,6),
                      "sq",as_text(details['squ'],True,8),"support",count_bound,as_text(I(log_bound),True,4),
                      "windows",n,"ends",*[as_text(I(k),False,12) for k in values],
                      flush=True)
    print(label,*(as_text(I(n),False,12) for n in out),flush=True)
    return out

if __name__=="__main__":
    if "--three" in sys.argv:
        menu=three_families()
        print(menu)
        low_check(menu)
        for count,theta in (("dusart","1"),("prefix","1"),("prefix","1.01624")):
            run("three: "+count+" theta="+theta,"dusart",count,theta,True,"prefix",theta,menu)
        sys.exit()
    if "--simple" in sys.argv:
        for k in ("dusart","chord","power","abel"):
            for theta in ("1","1.01624"):
                run(k+" + "+theta,k,"dusart" if k=="dusart" else True,theta)
        sys.exit()
    if "--gates" in sys.argv:
        run("original",gates_report=True)
        run("Dusart", "dusart","dusart","1",True)
        sys.exit()
    if "--refund" in sys.argv:
        for refund in ("buthe","prefix","dilate","jensen"):
            for theta in ("1","1.01624"):
                run(refund+" all theta "+theta,"dusart","dusart",theta,
                    refund=refund,abel_theta=theta)
        sys.exit()
    for name,upper,lower_count,theta in (
        ("original",False,False,"buthe"),("theta=x",False,False,"1"),
        ("theta=1.01624x",False,False,"1.01624"),
        ("RS upper",True,False,"buthe"),("RS both",True,True,"1"),
        ("RS both + theta=1.01624x",True,True,"1.01624")):
        run(name,upper,lower_count,theta)
