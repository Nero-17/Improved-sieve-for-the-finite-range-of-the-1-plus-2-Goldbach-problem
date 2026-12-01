"""Closed intervals of the original high ordinary physical rule between 50 and 65."""
from bisect import bisect_right
from fractions import Fraction as F
from importlib import import_module
from functools import cache

main_dp=import_module('r015-one-middle-main')
wide=import_module('r015-one-square-band-budget')
ep=wide.ep
sq=ep.sq
B,Q,ln,ar=sq.B,sq.Q,sq.ln,sq.ar
a,d,c,b=map(F,('3/32','21/80','31/96','65/192'))
theta=F(19,40)
alpha=B(50)/193
beta=B('1.46')


def real_radius(L,x):
    l=Q(L)
    return beta*((B(1)/4-Q(x)/2)*l-l.log()/2).exp()


@cache
def ledger_data(l,h):
    left,right=Q(l),Q(h)
    zl,_,_,_,vl=sq.data(l)
    zh,_,_,_,vh=sq.data(h)
    cap=ar.integer(real_radius(h,d))
    _,wt,gt=ar.factor_table(cap)
    def snap(limit):
        lst=[n for n in range(1,cap+1) if wt[n] and gt[n]<=limit]
        S=B(0);n=U=0;A=C=B(0)
        out=[]
        for k in lst:
            S+=1/B(wt[k]);n+=1;U+=wt[k];A+=ln(k);C+=wt[k]*ln(k)
            out.append((S,n,U,A,C))
        return lst,out
    pmin=snap(zl);pmax=snap(zh)
    rmax=real_radius(h,d)
    sec=(3*left*left+30*left+50+left*(rmax+2)/4)*(-left/2).exp()
    const=alpha*(2*beta.log()+ln(15)/2-left.log())-B(1)/16+sec+B('.6')/((Q(d)*left).exp()-1)
    assert const.hi<0
    return vl,vh,pmin,pmax,const


def denominator(table,r):
    slots,data=table
    i=bisect_right(slots,ar.integer(r))-1
    s,n,*_=data[i]
    return s-n/r


def cell(l,h,u,v):
    vl,vh,small,large,const=ledger_data(l,h)
    rm=real_radius(l,v);rx=real_radius(h,u)
    zmin=denominator(small,rm);zmax=denominator(large,rx)
    def bounds(table,upper):
        slots,rows=table
        begin=bisect_right(slots,ar.integer(rm))-1
        end=bisect_right(slots,ar.integer(rx))-1
        low=B(10);up=B(0);absorb=B(0)
        for j in range(begin,end+1):
            left=ar.larger(rm,B(slots[j]))
            right=rx if j==end else B(slots[j+1])
            S,n,U,A,C=rows[j]
            mmin=ar.smaller((n-U/left)/left,(n-U/right)/right)
            low=ar.smaller(low,mmin)
            if upper:
                mmax=sq.max_quadratic(B(n),B(U),left,right)
                moment=sq.max_quadratic(A,C,left,right)
                neg=ar.smaller(B(0),moment-mmin*left.log())
                price=24*beta*beta*((alpha/2+const/Q(h))*mmax+2*alpha*neg/Q(h))
                # Use also the largest possible q on this cell.
                alt=24*beta*beta/Q(l)*(mmax*(alpha*(Q(v*h)+ln(15)/2)-B(1)/16+B('.001'))+2*alpha*moment)
                if l>=50: price=ar.smaller(price,alt)
                absorb=ar.larger(absorb,price);up=ar.larger(up,mmax)
        return low,up,absorb
    mrlo,_,_=bounds(small,False)
    _,mrhi,A=bounds(large,True)
    assert A.hi<1 and (mrhi/zmin).hi<B(3).lo/8
    rebate=ar.smaller(B(1)/2,1-A)*mrlo/(zmax*zmax)
    return B(3)/16/(vh*zmin),B(3)/16*rebate/vl


def harmonic_width(l,h,upper):
    lo=Q(d*l);transition=8*ln(10)
    small=2*(-lo/2).exp()/lo
    if Q(upper*h).hi<transition.lo:return small
    if lo.lo<transition.hi:return B('.000222')+ar.larger(small,B('.000222'))
    return B('.24')*lo*(-lo/2).exp()


def ramp_integral(u,v):
    x,y=Q(u),Q(v)
    if v<=c:return (y/x).log(),B(1)
    return (Q(b)*(y/x).log()-(y-x))/Q(b-c),(Q(b)-x)/Q(b-c)


def high_price(l,h,bins):
    out=give=B(0)
    discrepancy=harmonic_width(l,h,b)
    grossmax=B(0)
    for x,y in ((d,c),(c,b)):
        for k in range(bins):
            u=x+(y-x)*k/bins;v=x+(y-x)*(k+1)/bins
            gross,refund=cell(l,h,u,v)
            integral,ramp=ramp_integral(u,v)
            out+=gross*integral
            # Upper gross error is paid once after averaging the right cutoff.
            # The lower refund in a single subinterval uses the same averaged cutoff.
            give+=refund*ar.larger(B(0),integral-ramp*discrepancy)
            grossmax=ar.larger(grossmax,gross)
    extra=grossmax*(discrepancy+1/(Q(d*l).exp()-1))
    return out+extra-give,out,give,extra


def ordinary_principal(l,h,grid,windows,strata):
    data=main_dp.inputs(l,h,grid,strata)
    root=1-main_dp.loss(data,grid,theta*l,theta*h,False)
    total=maximum=B(0)
    for k in range(windows):
        x=a+(d-a)*k/windows;y=a+(d-a)*(k+1)/windows
        price=1+main_dp.loss(data,grid,(theta-y)*l,(theta-x)*h,True)
        maximum=ar.larger(maximum,price);total+=maximum*Q(y/x).log()
    _,seconds,*_=ep.harmonic(l)
    end=Q(d*l); upper=2*(-end/2).exp()/end
    assert Q(d*h).hi<(8*ln(10)).lo
    total+=maximum*(upper+seconds)-main_dp.middle.minimum_discrepancy(l,h)
    return root,total/2


def price(l,h,grid=64,windows=48,strata=2,bins=24,details=False):
    l,h=F(l),F(h)
    assert F(50)<=l<=h<=F(65)
    root,low_mark=ordinary_principal(l,h,grid,windows,strata)
    high,gross,rebate,err=high_price(l,h,bins)
    if l==h:
        spectral=ep.rs.price(l,4)[0]
    else:
        spectral=wide.band.price(l,h,4)[0]
    # Compare the original exact terminal allowances, also at decimal endpoints.
    side=wide.price(l,h,F('1.46'),spectral)
    terminal,restore=side[4:6]
    net=root-low_mark-high-spectral-terminal-restore
    return (net,root,low_mark,high,gross,rebate,err,spectral,terminal,restore) if details else net


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('interval',nargs='+',help='two rational endpoints separated by a comma')
    ap.add_argument('--grid',type=int,default=64)
    ap.add_argument('--windows',type=int,default=48)
    ap.add_argument('--strata',type=int,default=2)
    ap.add_argument('--bins',type=int,default=24)
    args=ap.parse_args()
    for s in args.interval:
        l,h=map(F,s.split(','))
        vals=price(l,h,args.grid,args.windows,args.strata,args.bins,True)
        print(l,h,'net,root,lowmark,highmark,gross,unspent,abel,spectrum,terminal,restore',
              *(str(z.lo if i in (0,1,5) else z.hi)[:17] for i,z in enumerate(vals)),flush=True)
