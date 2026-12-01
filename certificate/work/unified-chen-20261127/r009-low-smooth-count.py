"""Rosser--Schoenfeld bounds for the six remote physical cutoffs in 52 <= L <= 90."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module

base=import_module("r009-low-coarse-pairs")
m,outer=base.m,base.outer
from bounds import I, Interval, as_text, exp, log, log_interval

rows=((52,60,'5.19','.35',179,17,1097,0),(60,68,'5.89','.3525',359,29,2903,0),
      (68,73,'6.5','.3525',661,37,6007,0),(73,80,'6.85','.3475',941,13,10009,113))


@cache
def small_data(c):
    primes=(2,*base.local_odds(c))
    first=sum((Q(1,p) for p in primes),Q(0))
    d=I(first)-log_interval(log(c))-Interval(I('.261497210').lo,I('.261497213').hi)
    return d,sum((log(p) for p in primes),I(0))


def real_integrals(c,t,weighted,parts):
    """Upper bounds for the three continuous integrals in equation (1)."""
    a,b=log(c),log(t)
    u=Q(1,2) if weighted else Q(1)
    vc=m.root(c) if weighted else I(c)
    vt=m.root(t) if weighted else I(t)
    one=(vt-vc)/u
    two=((b-1/u)*vt-(a-1/u)*vc)/u
    if parts==0:
        z0=a*u
        z1=b*u
        zero=log_interval(b/a)
        left=right=I(1)
        for k in range(1,33):
            left=left*z0/k
            right=right*z1/k
            zero+=(right-left)/k
        zero+=Interval(0,(right*z1/(33*33)/(1-z1/34)).hi)
    else:
        assert parts==2
        midpoint=(a+b)/2
        vm=Interval(exp(m.lower(u*midpoint)).lo,exp(m.upper(u*midpoint)).hi)
        zero=I(0)
        for l,r,A,B in ((a,midpoint,vc,vm),(midpoint,b,vm,vt)):
            mass=(B-A)/u
            marked=((r-1/u)*B-(l-1/u)*A)/u
            zero+=((l+r)*mass-marked)/(l*r)
    return zero,one,two


@cache
def affine_marks(c,t,parts,weighted,paper):
    """Intercepts and slopes of six prime bounds before the spectral majorant."""
    a,b=log(c),log(t)
    dc,theta=small_data(c)
    lc=m.root(c) if weighted else I(1)
    tc=m.root(t) if weighted else I(1)
    u=Q(1,2) if weighted else Q(1)
    out=[]
    for j,(inte,lv,tv) in enumerate(zip(real_integrals(c,t,weighted,parts),
                                         (I(1),a,a*a),(I(1),b,b*b))):
        fc,ft=lv/lc,tv/tc
        rt=ft*(u+I(j)/b)/(1+b)
        if paper:
            lam=m.lower((I(1),a)[j-1]) if not weighted and j>0 else m.lower(rt)
        else:
            rc=fc*(u+I(j)/a)/(1+a)
            lam=min(m.lower(rc),m.lower(rt),m.lower(ft/b))
        intercept=inte+lam*(c-theta)-c*(fc-lam*a)*dc
        slope=t*(ft-lam*b)
        assert m.upper(slope)>=0
        out.append((m.upper(intercept),m.upper(slope)))
    return tuple(out)


def outer_block(c,t,d,parts,paper):
    a,b=log(c),log(t)
    dc,_=small_data(c)
    one=log_interval(b/a)-dc+d
    if paper:
        length=Q(1,c)-Q(1,t)
        ratio=Q(c,t)
        error=I(4)/(3*c*m.root(c)*a)*(1-ratio*m.root(ratio))
        lo=length*(I(1)/a+I(1)/b)/2-dc/c+I(d)/t
        hi=I(length)/log(Q(2*c*t,c+t))-dc/c+I(d)/t+error
        two=Interval(lo.lo,hi.hi)
        low_g=(one+two).lower()
        low_square=two.lower()
    else:
        _,baseline=base.analytic_moments(c,t)
        span=I(2)/(m.root(t)*b)
        two=Interval((baseline.lower()+I(d)/t).lo,
                     (baseline.upper()-span.lower()/t+I(d)/t).hi)
        low_g=(one+two*(1+Q(1,t-1))).lower()
        low_square=(two*(1+Q(1,t-1))**2).lower()
        fixed_g=(log_interval(b/a)-dc+baseline.lower()*(1+Q(1,t-1))).lower()
    high_g=(one+two*(1+Q(1,c))).upper()
    arrays=[]
    for weighted in (False,True):
        upper=tuple(I(intercept+slope*d) for intercept,slope in
                    affine_marks(c,t,parts,weighted,paper))
        if weighted:
            cap=m.root(2) if paper else m.root(Q((t-2)*(2*t-3),(t-1)**2))
            upper=tuple(cap*v for v in upper)
        elif not paper:
            upper=tuple(v-fixed_g*w for v,w in zip(upper,(I(1),a,a*a)))
        assert all(v.lo>0 for v in upper)
        arrays.append((upper,tuple(v/2 for v in m.times(upper,upper))))
    return None,low_g,high_g,low_square,one,two,arrays


def verify(parts=0,paper=True):
    results=[]
    original_estimates,original_moment=base.estimates,base.moment
    def remote_count_forbidden(*args):
        raise AssertionError("Exact remote counts or prime moments entered the certificate.")
    try:
        base.moment=remote_count_forbidden
        for ll,rr,zz,bb,c,h,t,mid in rows:
            l,r,z,b=map(Q,(ll,rr,zz,bb))
            ordinary=base.ordinary(l,r,z,b,c)
            switched=[]
            max_d=m.upper(I(2)/(m.root(t)*log(t)))
            for d in (Q(0),max_d):
                base.estimates=lambda left,right,mode:outer_block(left,right,d,parts,paper)
                switched.append(base.mixed_switch(l,r,z,b,c,h,(t,),True,mid))
            ends=[I(max(m.upper(v) for v in pair)) for pair in zip(*switched)]
            net=outer.mixed(l,r,tuple(map(m.lower,ordinary)),ends,Q(base.sq.price(ll,z,b).hi))
            print(ll,rr,'switch',*(as_text(v,True,10) for v in ends),
                  'net',as_text(net,False,11),flush=True)
            assert net.lo>0
            results.append(net)
    finally:
        base.estimates,base.moment=original_estimates,original_moment
    return results


@cache
def rosser_count_bounds(x):
    """Theorem 16, using the positive series for Ei at its two real arguments."""
    v=log(x)
    power=I(1)
    series=I(0)
    difference=log(2)
    for k in range(1,41):
        power=power*v/k
        series+=power/k
        difference+=power*(1-Q(1,2**k))/k
    tail=power*v/(41*41)/(1-v/42)
    # gamma <= 1; it cancels from li(x)-li(sqrt(x)).
    upper=1+log_interval(v)+series+tail
    return -(-m.lower(difference)).__floor__(),m.upper(upper).__floor__()


def last_row(local_cap):
    last=import_module("r009-low-coarse-last")
    count,large=last.count,last.large
    def small_count(x):
        assert x<=2971
        return count(x)
    def interval_count(x):
        if x<=2971:
            value=small_count(x)
            return value,value
        return rosser_count_bounds(x)
    def bound_large(c,t,unused_n,dc,lower_theta,exact=False):
        lo_c,hi_c=interval_count(c)
        lo_t,hi_t=interval_count(t)
        return large(c,t,(lo_t-hi_c,hi_t-lo_c),dc,lower_theta,exact)
    try:
        # The old entry point requests a scalar before building each block. Supply
        # its smooth upper bound; bound_large supplies both directed endpoints.
        last.count=lambda x:interval_count(x)[1]
        last.large=bound_large
        o=(last.compact_head(local_cap) if local_cap<2971 else
           base.ordinary(Q(80),Q(90),Q(8),Q(65,192),2971))
        checker=last.setup(False,local_cap,0)
        return checker(last.switch.two_prefix,(m.lower(o[0]),m.lower(o[-1])),True)
    finally:
        last.large=large
        last.count=count


def cross_check():
    """Optional direct enumeration; separate from both proof calculations."""
    from math import fsum,isqrt,log as real_log
    largest=max(row[6] for row in rows)
    flags=bytearray([1])*(largest+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(largest)+1):
        if flags[p]:
            for k in range(p*p,largest+1,p):
                flags[k]=0
    primes=tuple(i for i in range(2,largest+1) if flags[i])
    for ll,rr,_,_,c,_,t,_ in rows:
        window=[p for p in primes if c<p<=t]
        # Lower d makes every tested upper bound smaller; here use even the upper B_1.
        d=fsum(1/p for p in primes if p<=t)-real_log(real_log(t))-.261497213
        for weighted in (False,True):
            for j,(intercept,slope) in enumerate(affine_marks(c,t,0,weighted,True)):
                exact=fsum((p**-.5 if weighted else 1)*real_log(p)**j for p in window)
                assert exact+1e-8<float(intercept)+float(slope)*d
        print(ll,rr,'six independent single-prime sums checked')


if __name__=='__main__':
    import sys
    if '--last' in sys.argv:
        print('RS16',[(x,rosser_count_bounds(x)) for x in (8000,80000)])
        last_row(2971 if '--full-head' in sys.argv else 941)
    elif '--cross-check' in sys.argv:
        cross_check()
    else:
        parts=next((int(a) for a in sys.argv[1:] if a in ('0','2')),0)
        verify(2 if '--elementary' in sys.argv else parts,'--coupled' not in sys.argv)

