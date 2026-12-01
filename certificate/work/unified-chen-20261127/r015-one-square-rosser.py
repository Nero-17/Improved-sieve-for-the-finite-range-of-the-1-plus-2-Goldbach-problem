"""A finite positive enumeration of tested Rosser prefixes at three physical points."""
from bisect import bisect_right
from decimal import ROUND_CEILING, ROUND_FLOOR
from functools import cache
from fractions import Fraction as F
from importlib import import_module
from math import comb

sq=import_module('r015-one-square-low'); B,Q,ln=sq.B,sq.Q,sq.ln
ar=sq.ar
SCALE=10**8
def ceil(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def floor(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def lo(x):return floor(x.lo*SCALE)
def hi(x):return ceil(x.hi*SCALE)


@cache
def prime_table():
    ps,*_=ar.factor_table(100000)
    positions=[]; totals=[B(0)]
    for p in ps:
        positions.append(lo(ln(p)))
        totals.append(totals[-1]+ln(p))
    return ps,positions,totals


def price(L,parts=4):
    ell=Q(L); theta=Q('.475'); a,d=sq.a,sq.d
    z,_,_,_,V=sq.data(L)
    ps,positions,totals=prime_table()
    iz=bisect_right(ps,z); ptr=bisect_right(ps,7)
    atoms=ps[ptr:iz]
    Y=a*ell*V; prod=B(5)/16
    J,mark={},{}
    for p in atoms:
        J[p]=Y/prod
        mark[p]=(1-1/B(p-1))*ln(p)
        prod*=B(p-2)/(p-1)
    assert V.lo<=prod.hi and prod.lo<=V.hi
    cap=hi(theta*ell); edge=hi(d*ell)
    ratio=max((ln(p)/J[p]).hi for p in atoms if p>=13)
    assert (ln(105)+theta*ell*B(max(1,ratio))).hi < (Q('.6')*ell).lo
    # Per-character secondary and the whole possibly pruned universe.
    delta=(3*ell*ell+30*ell+50+ell*(sq.b*ell).exp()/4)*(-ell/2).exp()
    alpha=B(50)/193
    fixed=alpha*ln(105)/2-B(1)/16+delta
    @cache
    def prime_cost(bound):
        if bound<positions[iz]:return 0,0
        if bound<positions[-1]:
            j=bisect_right(positions,bound)
            return j-iz,hi(totals[j]-totals[iz])
        # Upward steps of 1/500 in log q above the small exact table.
        bucket=(bound+SCALE//500-1)//(SCALE//500)
        return high_prime_cost(bucket)
    @cache
    def high_prime_cost(bucket):
        u=B(bucket)/500; x=u.exp()
        n=ceil((x*(1+B('1.2762')/u)/u).hi)-iz
        logs=ar.smaller(n*u,B('1.002')*x-totals[iz]);return n,hi(logs)

    def optional(factors):
        g=sum((1/B(p-1) for p in factors),B(0))
        m=B(len(factors)+1)-2*ar.smaller(B(1),g)
        total=sum((mark[p] for p in factors),B(0))
        return m,total

    # The unmarked root and all its single children are a single group.
    on,logs=optional(atoms)
    mass=on*(fixed+B('.6'))+alpha*logs
    als,alslog=prime_cost(edge)
    mass+=(als*(fixed+B('.6')/(B(z)-1))+alpha*B(alslog)/SCALE)/2
    counts=[0,0]
    for r in atoms:
        mr,extra=optional([p for p in atoms if p<r])
        constant=mr*(fixed+alpha*mark[r]+B('.6')/(r-1))+alpha*extra
        previous=alpha*mr
        cuts=(11,13,17,23,31,43,59,79,107,149,199,269,359,487,653,877,1181)
        zs=[r]+[v for v in cuts if r<v<z]+[z]
        cells=[]
        for left,right in zip(zs,zs[1:]):
            sub=[p for p in atoms if left<p<=right]
            if sub:cells.append((len(sub),lo(J[sub[0]]),hi(sum((mark[p] for p in sub),B(0))/len(sub))))
        cells.reverse()
        marked_min=lo(a*ell)
        terminal=[lo(3*J[r]/(1-B(j)/(parts*(r-1)))) for j in range(parts)]
        units,log_units=0,0
        def visit(begin,num,acc,root_test,q_test,ways,cond):
            nonlocal units,log_units
            if acc+terminal[0]>cap:return
            if num%2:
                if root_test<=cap:
                    trials=bisect_right(terminal,cap-acc)
                    n=2*ways*trials
                    units+=n;log_units+=n*cond
            elif q_test<=cap-marked_min:
                for last in terminal:
                    top=min(edge,cap-max(q_test,acc+last))
                    n,harm=prime_cost(top)
                    units+=ways*n;log_units+=ways*(n*cond+harm)
            for k in range(begin,len(cells)):
                size,lowest,mean=cells[k]
                for take in range(1,min(size,(cap-acc-terminal[0])//lowest)+1):
                    m=num+take
                    rpt=take-m%2
                    qpt=take-(1-m%2)
                    ev=max(root_test, acc+(rpt+2)*lowest) if rpt else root_test
                    od=max(q_test, acc+(qpt+2)*lowest) if qpt else q_test
                    if ev>cap and od>cap-marked_min:break
                    visit(k+1,m,acc+take*lowest,ev,od,ways*comb(size,take),cond+take*mean)
        visit(0,0,0,0,0,1,0)
        mass+=(constant*units+previous*B(log_units)/SCALE)/(2*parts)
        counts[0]+=units
    norm=15*(-ell/2).exp()/V
    return norm*mass,delta,counts[0]/(2*parts)


if __name__=='__main__':
    import sys
    for v in (sys.argv[1:] or ['42.83','55','75']):
        L=F(v); ans,per,paths=price(L)
        print(v,'distribution',ans.hi,'per-character secondary',per.hi,'tested abs count',paths,flush=True)
