"""Last-label pricing with the exact positive formula for conductor mass."""
from bisect import bisect_right,bisect_left
from functools import cache
from fractions import Fraction as F
from importlib import import_module
from math import prod

ref=import_module('r015-one-ordinary-box')
Q,B,ln=ref.Q,ref.B,ref.ln
label_scale=10**10
log_scale=10**8
a,d,theta=F(3,32),F(21,80),F(19,40)


def fl(x):return x.numerator//x.denominator
def ce(x):return -fl(-x)


@cache
def tables(cap,strata):
    small=list(map(int,ref.prime_table(cap)[0][4:]))
    g=[F(1,p-1) for p in small]
    assert sum(g,F(0))<1
    common=prod(p-1 for p in small)
    J=[a*prod(1-u for u in g[j:]) for j in range(len(g))]
    V=F(5,16)*prod(1-u for u in g)
    logceil=[ce(F(ln(p).hi)*F(p-2,p-3)*log_scale) for p in small]
    low=[[fl(label_scale*v/(1-u*F(k,strata))) for k in range(strata)] for u,v in zip(g,J)]
    high=[[ce(label_scale*v/(1-u*F(k+1,strata))) for k in range(strata)] for u,v in zip(g,J)]
    results=[]
    for upper in (False,True):
        budget=ce(label_scale*(theta-(a if upper else 0)))
        possible={};certain={};zero=[0]*strata
        def visit(n,depth,sl,sh,lows,highs,mass,ab,logmass):
            # Accommodate equal corner levels with a single aggregated prefix.
            def collect(table,values,lead):
                prev=values[0]; count=0
                for v in (*values,3*label_scale):
                    if v!=prev:
                        entry=table.setdefault(prev,[0,0,0])
                        entry[0]+=lead*count
                        if table is possible:
                            entry[1]+=ab*count
                            entry[2]+=ab*logmass*count
                        count=0;prev=v
                    count+=1
            # A signed principal term uses its upper extreme if positive,
            # its lower extreme if negative. Both sums are recorded separately.
            sign=-1 if depth%2 else 1
            for edge,data in ((lows,possible),(highs,certain)):
                collect(data,edge,sign*mass if (sign>0)==(data is possible) else 0)
            for j in range(n):
                if ((depth+1)%2==1)==upper:
                    L=[max(lows[0],sl+3*k) for k in low[j]]
                    if L[0]>=budget:continue
                    H=[max(highs[-1],sh+3*k) for k in high[j]]
                else:L,H=lows,highs
                p=small[j]
                visit(j,depth+1,sl+low[j][0],sh+high[j][-1],L,H,
                      mass//(p-1),ab//(p-1)*(p-3),logmass+logceil[j])
        visit(len(small),0,0,0,zero,zero,common,common,0)
        # The root needs a lower signed main term. Use the complementary
        # endpoint choices for it, with a separate direct summation below.
        results.append((accum(possible),accum(certain)))
    return V,common,results


def accum(table):
    keys=sorted(table); stored=[(0,0,0)]
    for k in keys:stored.append(tuple(x+y for x,y in zip(stored[-1],table[k])))
    return keys,stored


def ordinary(l,r,cap,bins,ps,prefix,strata=16):
    V,common,rows=tables(cap,strata)
    norm=6*Q(-l/2).exp()/Q(V)*Q('50/193')
    layout=rows[1]
    def price(data,lo,hi):
        px,sx=data
        left=fl(F(lo.lo)*label_scale); right=ce(F(hi.hi)*label_scale)
        m,a1,c1=px[1][bisect_right(px[0],right)]
        n,_,_=sx[1][bisect_left(sx[0],left)]
        m=Q(F(5*(m+n),16*common*strata))
        absolute=Q(F(5*a1,2*common*strata))
        logmoment=Q(F(5*c1,2*common*strata*log_scale))+absolute*ln(105)/2
        return m,absolute,logmoment
    # The independent elementary root corners are already nearly exact.
    # Bound its loss by the full set of even corner failures and use the
    # pre-existing signed lower bound computed on the full divisor tree.
    # trees[cap] was constructed by evaluate() before its alternate callback.
    root,unused=ref.trees[cap]
    p,c=root
    pos=p[1][bisect_right(p[0],theta)]
    sure=c[1][bisect_left(c[0],theta)]
    rootlower=Q(F(5*(sure[1]+pos[2]),16*common))
    _,_,rootlog=price(rows[0],Q(theta),Q(theta))
    principal=expense=B(0)
    for j in range(bins):
        u=Q(a*l+(d*r-a*l)*j/bins)
        v=Q(a*l+(d*r-a*l)*(j+1)/bins)
        i=max(bisect_right(ps,cap),bisect_right(ps,ref.integer(u.exp())))
        k=bisect_right(ps,ref.integer(v.exp()))
        if i>=k:continue
        m,amt,cl=price(layout,Q(theta)-ln(int(ps[k-1]))/Q(l),Q(theta)-ln(int(ps[i]))/Q(r))
        harmon=Q(F(int(prefix[k]-prefix[i]),10**14))
        principal+=m*harmon/(2*Q(V))
        expense+=norm*(k-i)/2*(cl+amt*ln(int(ps[k-1])))
    return rootlower/Q(V)-norm*rootlog-principal-expense


if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('left',nargs='?',default='42.83')
    p.add_argument('right',nargs='?',default='42.83')
    p.add_argument('--step',default='.12')
    p.add_argument('--bins',type=int,default=120)
    p.add_argument('--min',type=F,default=F(0))
    args=p.parse_args()
    l,r,step=F(args.left),F(args.right),F(args.step)
    assert F('42.83')<=l<=r<=50 and step>0
    count=0;minimum=None
    while True:
        h=min(l+step,r)
        val,caps=ref.box(l,h,args.bins,alternate=ordinary)
        print(l,h,caps,val.lo,flush=True)
        if minimum is None or val.lo<minimum[0]:minimum=(val.lo,l,h)
        assert F(val.lo)>args.min
        count+=1
        if h==r:break
        l=h
    print('all',count,'worst',minimum,flush=True)
