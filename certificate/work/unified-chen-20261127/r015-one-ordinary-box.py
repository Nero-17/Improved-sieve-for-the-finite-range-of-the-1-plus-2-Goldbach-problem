"""Outward finite pricing of the actual Rosser root and marked tree on an interval.

Every support test is bounded by its two independent-label corners. The
interval on each marked-prime band is charged without Fourier cancellation.
"""
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from math import isqrt, prod

from decimal import Decimal as Dec

ar=import_module('r005-center-ramp-check')
B=ar.Bound


def Q(x):
    k=F(x)
    return B(k.numerator)/k.denominator


@cache
def prime_table(n):
    import numpy as np
    ok=bytearray([1])*(n+1)
    ok[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if ok[p]:
            ok[p*p::p]=bytes((n-p*p)//p+1)
    ps=np.flatnonzero(np.frombuffer(ok,dtype=np.uint8))
    K=10**14
    terms=(K+ps-2)//(ps-1)
    pref=np.concatenate(([0],np.cumsum(terms,dtype=np.int64)))
    assert K*(n.bit_length()+1)+len(ps)<2**63
    return ps,pref


def integer(v):
    assert int(v.lo)==int(v.hi)
    return int(v.lo)


@cache
def ln(p):
    return B(p).log()


trees={}


def evaluate(length,end,cap,bins,ps,prefix,verbose=False,alternate=None):
    L,R=F(length),F(end)
    a,d,c,b,theta=map(F,('3/32','21/80','31/96','65/192','19/40'))
    small=[int(x) for x in ps[bisect_right(ps,7):bisect_right(ps,cap)]]
    g=[F(1,p-1) for p in small]
    left=[a*prod(1-h for h in g[i:]) for i in range(len(g))]
    right=[v/(1-h) for v,h in zip(left,g)]
    V=F(5,16)*prod(1-h for h in g)
    # Store only the viable prefixes. The strict lower corners ensure that a
    # branch pruned here can never admit a descendant for any label vector.
    def terms(upper,cap):
        out=[]
        logparts=[int((ln(p).hi*10**7).to_integral_value(rounding='ROUND_CEILING')) for p in small]
        def walk(position,order,sumlo,sumhi,lo,hi,domain,v,logparts_sum):
            out.append((lo,hi,domain,v,logparts_sum))
            for j in range(position):
                A,B1=lo,hi
                if ((order+1)%2==1) == upper:
                    A=max(A,sumlo+3*left[j]); B1=max(B1,sumhi+3*right[j])
                    if A>=cap:continue
                walk(j,order+1,sumlo+left[j],sumhi+right[j],A,B1,
                     domain*small[j],-v*g[j],logparts_sum+logparts[j])
        walk(len(small),0,F(0),F(0),F(0),F(0),1,F(1),0)
        return out
    common=prod(p-1 for p in small)
    def prepare(upper):
        data=terms(upper,theta-(a if upper else 0))
        output=[]
        for lo,hi,domain,v,logscaled in data:
            # A deliberately coarser mean-log estimate uses log d.
            signmass=v*common
            assert signmass.denominator==1
            output.append((lo,hi,domain,int(signmass),logscaled))
        # Sort the two corners once. Integer prefix sums price whole q ranges.
        rows=[]
        for endpoint in (0,1):
            order=sorted(output,key=lambda t:t[endpoint])
            cut=[]; sums=[(0,0,0,0,1)]
            for lo,hi,dom,s,lc in order:
                cut.append((lo,hi)[endpoint])
                n,splus,sminus,lg,largest=sums[-1]
                sums.append((n+1,splus+max(0,s),sminus+min(0,s),lg+lc,max(largest,dom)))
            rows.append((cut,sums))
        return rows
    if cap not in trees:
        trees[cap]=prepare(False),prepare(True)
    root,upper=trees[cap]
    def counts(rows,threshold):
        possible,sure=rows
        u=possible[1][bisect_right(possible[0],F(threshold.hi))]
        from bisect import bisect_left
        v=sure[1][bisect_left(sure[0],F(threshold.lo))]
        return u,v
    loghead=ln(105)/2
    def cost(pos,sure):
        return (Q(F(5*(sure[1]+pos[2]),16*common)),
                Q(F(5*(pos[1]+sure[2]),16*common)),
                Q(F(5,2)*pos[0]), Q(F(5,2))*(Q(F(pos[3],10**7))+pos[0]*loghead))
    h=Q(theta); norm=6*Q(-L/2).exp()/Q(V)
    r,s=counts(root,h)
    rlo,rhi,A,C=cost(r,s)
    assert 105*r[4]<integer(Q(F('.6')*L).exp())
    rootgross=norm*Q(F(50,193))*C
    if verbose: print('root',float((rlo/Q(V)).lo),float(rootgross.hi),r[0],s[0],flush=True)
    # Exact integer majorants of reciprocal sums suffice; all transcendental
    # operations are interval calls and the finite prime list is exhaustive.
    accuracy=10**14
    def harmon(i,j):
        return Q(F(int(prefix[j]-prefix[i]),accuracy))
    lowmain=lowfee=B(0)
    for j in range(bins):
        ux=Q(a*L+(d*R-a*L)*j/bins)
        vx=Q(a*L+(d*R-a*L)*(j+1)/bins)
        i=bisect_right(ps,integer(ux.exp()))
        k=bisect_right(ps,integer(vx.exp()))
        i=max(i,bisect_right(ps,cap))
        if i==k:continue
        if i>k:continue
        possible,_=counts(upper,h-ln(int(ps[i]))/Q(R))
        _,sure=counts(upper,h-ln(int(ps[k-1]))/Q(L))
        _,p,A,C=cost(possible,sure)
        subj=105*int(ps[k-1])*possible[4]
        assert subj<integer(Q(F('.6')*L).exp())
        lowmain+=p*harmon(i,k)/(2*Q(V))
        lowfee+=norm/2*Q(F(50,193))*(A*ln(int(ps[k-1]))+C)*(k-i)
    before_square=rlo/Q(V)-rootgross-lowmain-lowfee
    if alternate is not None:
        before_square=ar.larger(before_square,alternate(L,R,cap,bins,ps,prefix))
    if verbose: print('low principal, spectrum',float(lowmain.hi),float(lowfee.hi),flush=True)
    # At this endpoint R<49. The only square generators are 1 and individual
    # primes. All coefficients in the centered local basis have a fixed sign.
    beta=Q('1.46')
    def radius(q,t):
        return beta*Q(t/4).exp()/( (Q(t)*B(int(q))).log()/2 ).exp()
    start=bisect_right(ps,integer(Q(d*L).exp()))
    assert radius(ps[start],R).hi<91 and cap>=11
    square_main=square_fee=B(0)
    highmarks=0
    for k in range(2*bins):
        ux=Q(d*L+(b*R-d*L)*k/(2*bins))
        vx=Q(d*L+(b*R-d*L)*(k+1)/(2*bins))
        begin=bisect_right(ps,integer(ux.exp())); end=bisect_right(ps,integer(vx.exp()))
        if begin==end:continue
        q0,q1=int(ps[begin]),int(ps[end-1])
        rl,rr=radius(q1,L),radius(q0,R)
        cuts=[begin,end]
        for p in [7,*small,77]:
            if rl.lo<=p<=rr.hi:
                for t in (L,R):
                    bound=beta*beta*Q(t/2).exp()/(Q(t)*p*p)
                    check=bisect_right(ps,integer(bound))
                    if begin<check<end:cuts.append(check)
        for i,j in zip(sorted(set(cuts)),sorted(set(cuts))[1:]):
            if i==j:continue
            pp,qq=int(ps[i]),int(ps[j-1])
            hweight=ar.smaller(B(1),(Q(b*R)-ln(pp))/Q((b-c)*R))
            tl=1/radius(pp,R); tr=1/radius(qq,L)
            allowed=[p for p in [7,*small] if p<=integer(radius(pp,R))]
            certain=integer(radius(qq,L))
            lo=[1-tr,*[(B(1)/(p-2)-tr if p<=certain else B(0)) for p in allowed]]
            hi=[1-tl,*[B(1)/(p-2)-tl for p in allowed]]
            den=sum(lo,B(0))
            if certain>=77:den+=B(1)/45-tr
            den*=den
            principal=hi[0]*hi[0]+sum(((p-2)*w*w for p,w in zip(allowed,hi[1:])),B(0))
            A=principal; C=B(0)
            seen=seenlog=B(0)
            for t,p in enumerate(allowed,1):
                assert (2*lo[0]-(p-3)*hi[t]).lo>0
                coeff=(p-2)*(2*hi[0]*hi[t]-(p-3)*lo[t]*lo[t])
                A+=coeff; C+=coeff*ln(p)
                z=(p-2)*hi[t]
                A+=2*z*seen
                C+=2*z*(ln(p)*seen+seenlog)
                seen+=z;seenlog+=z*ln(p)
            if integer(radius(pp,R))>=77:
                # The only eligible composite below 91 is 7*11. The gross
                # character norm and log moment of U_7 U_11 are 45 and 45 log(77).
                atom=B(1)/45-tl
                principal+=45*atom*atom
                extra=45*atom
                previous=hi[0]+sum(((p-2)*v for p,v in zip(allowed,hi[1:])),B(0))
                moment=sum(((p-2)*v*ln(p) for p,v in zip(allowed,hi[1:])),B(0))
                A+=extra*(2*previous+extra)
                C+=2*extra*(moment+(previous+extra)*ln(77))
            scale=hweight/(2*den)
            square_main+=scale*Q('3/8')*principal*harmon(i,j)/Q(V)
            square_fee+=norm*scale*Q('3/2')*Q('50/193')*(j-i)*(A*(ln(qq)+ln(15)/2)+C)
            highmarks+=j-i
    if verbose:print('high principal, spectrum',float(square_main.hi),float(square_fee.hi),flush=True)
    ordinary=before_square-square_main-square_fee
    lowcap=cap
    out=B('1.6449340668482264364724151666460251892189499013')
    for p in map(int,ps[:bisect_right(ps,lowcap)]):
        out*=1-1/B(p*p)
    sq=(Q('9/64')*(1+1/B(lowcap))*(out-1)+12*Q(-3*L/10).exp()
        +Q('.22')*Q(-L/5).exp())/Q(V)
    # The original chains are removed before the auxiliary linearization. The
    # price below even multiplies all restorations by the full half-mark bound.
    N=Q(L).exp(); rootN=Q(L/2).exp(); quart=Q(L/4).exp()
    Rhi=radius(ps[start],R)
    secondary=3*Q(R)*Q(R)+30*Q(R)+50+Q(R)*(Q(b*R).exp()+Rhi+2)/4
    assert secondary.hi<(rootN/16).lo
    pole=Q('3/5')*6/Q(L/2).exp()*(rhi/Q(V)+lowmain+square_main)
    # Summing 1/p^2 past exp(cL) gives 1.5/(c L exp(cL))
    # by the prime-counting bound used immediately following (1).
    repeated=6*Q(R)*(rootN+quart+Q(R)+1+N*Q('1.5')/(Q(c*L)*Q(c*L).exp()))
    chains=Q(b*R).exp()*Q(R)*(Rhi+2)/4
    deductions=sq+pole+(1+1/(2*Q(a)))*6*(repeated+chains)/(N*Q(V))
    if verbose:print('deductions',float(deductions.hi),flush=True)
    return ordinary-deductions


def box(l,r,bins=96,verbose=False,alternate=None):
    l,r=F(l),F(r)
    a,b=F(3,32),F(65,192)
    caplength=5*max(9,-(-r//5))
    ps,prefix=prime_table(integer(Q(b*caplength).exp()))
    c0=bisect_right(ps,integer(Q(a*l).exp()))-1
    c1=bisect_right(ps,integer(Q(a*r).exp()))-1
    caps=list(map(int,ps[c0:c1+1]))
    out=[evaluate(l,r,cap,bins,ps,prefix,verbose,alternate) for cap in caps]
    return B(min(x.lo for x in out)),caps

if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('left',nargs='?',default='42.83')
    p.add_argument('right',nargs='?',default='45')
    p.add_argument('--step',default='.25')
    p.add_argument('--bins',type=int,default=96)
    p.add_argument('--min',type=Dec,default=Dec('0'))
    p.add_argument('--detail',action='store_true')
    args=p.parse_args()
    l,r,step=F(args.left),F(args.right),F(args.step)
    assert F('42.83')<=l<r<=50 and step>0 and args.bins>0
    minimum=None
    count=0
    while l<r:
        h=min(l+step,r)
        price,caps=box(l,h,args.bins,args.detail)
        print(str(l),str(h),caps,price.lo,flush=True)
        assert price.lo>args.min
        if minimum is None or price.lo<minimum[0]:
            minimum=(price.lo,l,h)
        count+=1
        l=h
    print('all',count,'worst (price,l,r)',minimum,flush=True)
