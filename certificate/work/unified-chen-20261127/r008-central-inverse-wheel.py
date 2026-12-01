"""Three multiplicative weights 1, 1/n, 1/n² on a 510510 wheel."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import gcd,isqrt

common=import_module('r008-two-block-common-proof')
calc=common.calc
short=calc.short
B=short.B
small=short.known

def frac(x):return short.exact(Q(x))

@cache
def tail(n):
    r=Q(1,n)
    return (B(n).log()+frac(r/2-r**2/12+r**4/120-r**6/252),
            frac(-r+r**2/2-r**3/6+r**5/30-r**7/42))

anchor=32
harm0=[(B(0),B(0))]
for i in range(1,anchor+1):
    u,v=harm0[-1]
    harm0.append((u+B(1)/i,v+B(1)/(i*i)))
@cache
def harmonic(n):
    if n<=anchor:return harm0[n]
    u,v=tail(n);a,b=tail(anchor)
    e1=frac(Q(2,252*anchor**6));e2=frac(Q(2,42*anchor**7))
    return (harm0[-1][0]+u-a+B(-e1.hi,e1.hi),harm0[-1][1]+v-b+B(-e2.hi,e2.hi))

divisors=[(1,1)]
for p in (2,3,5,7,11,13,17):
    divisors += [(p*d,-s) for d,s in divisors]
divisors.sort()
@cache
def wheel(x):
    n=0;u=B(0);v=B(0)
    for d,s in divisors:
        if d>x:break
        k=x//d
        one,two=harmonic(k)
        n+=s*k;u+=s*one/d;v+=s*two/(d*d)
    return n,u,v

@cache
def rough(x):
    assert 53<=x<=87557
    n,u,v=wheel(x)
    def shift(z,lo,hi,sign):
        a,b,c=wheel(lo);d,e,f=wheel(hi)
        return sign*(d-a),sign*(e-b)/z,sign*(f-c)/(z*z)
    for p in range(19,isqrt(x)+1,2):
        if gcd(p,510510)!=1:continue
        dn,du,dv=shift(p,p-1,x//p,-1)
        n+=dn;u+=du;v+=dv
    for q in range(19,isqrt(x)+1,2):
        if q**3>x:break
        if gcd(q,510510)!=1:continue
        for p in range(q+2,x//(q*q)+1,2):
            if gcd(p,510510)!=1:continue
            dn,du,dv=shift(q*p,q-1,x//(q*p),1)
            n+=dn;u+=du;v+=dv
    return n,u,v

@cache
def portion(x,y):
    if x==y:return (Q(0),)*4
    assert 53<=x<y
    # Treat p<=71 exactly to sharpen the shift from 1/p to 1/(p-1).
    g=[Q(1,p-1) for p in small if x<p<=min(y,71)]
    z=sum(g,Q(0));z2=sum((t*t for t in g),Q(0))
    if y<=71:return z,z,z2,z2
    a=max(x,71)
    na,ua,va=rough(a);nb,ub,vb=rough(y)
    if na==nb:return z,z,z2,z2
    one=ub-ua;two=vb-va
    assert two.lo>0
    u1=frac(z)+one+two*(B(1)+B(1)/(y-1))
    v1=frac(z)+one+two*(B(1)+B(1)/a)
    u2=frac(z2)+two*(B(1)+B(1)/(y-1))**2
    v2=frac(z2)+two*(B(1)+B(1)/a)**2
    return Q(u1.lo),Q(v1.hi),Q(u2.lo),Q(v2.hi)

def indices(start,finish):
    out=sorted({start,finish}|{i for i in calc.physical if start<i<finish})
    return zip(out,out[1:])

def physical_intervals(a,b):
    edges=[a,*[x for x in calc.fixed_cutoffs if a<x<b],b]
    return tuple(zip(edges,edges[1:])) if a<b else ()

@cache
def upper_log(start,finish):
    return sum(((b-a)*B(calc.physical[b]).log() for a,b in indices(start,finish)),B(0))

@cache
def summary(left,right):
    x,y=calc.physical[left],calc.physical[right]
    f0,f1,s0,s1=portion(x,y)
    return B(frac(f0).lo,frac(f1).hi),B(frac(s0).lo,frac(s1).hi),upper_log(left,right),B(x).log()

def activate(split=True):
    calc.packet.portion=calc.packet.positive_packet=portion
    calc.packet.rank=lambda x:count(x)+5 if x>=53 else sum(p<=x for p in small)
    short.summary=summary
    calc.prior_block=short.module['make_blocks'](53,packet=summary,small_block=short.small_block)
    calc.log_mean=lambda a,b:calc.upper(upper_log(a,b)/(b-a)) if a<b else Q(0)
    calc.intervals=physical_intervals if split else lambda a,b:((a,b),) if a<b else ()
    assert all(calc.packet.rank(x)==i for i,x in calc.physical.items())

@cache
def integer_count(x):
    return sum(s*(x//d) for d,s in divisors if d<=x)

@cache
def count(x):
    total=integer_count(x)
    for p in range(19,isqrt(x)+1,2):
        if gcd(p,510510)==1:total-=integer_count(x//p)-integer_count(p-1)
    for q in range(19,isqrt(x)+1,2):
        if q**3>x:break
        if gcd(q,510510)!=1:continue
        for p in range(q+2,x//(q*q)+1,2):
            if gcd(p,510510)==1:total+=integer_count(x//(q*p))-integer_count(q-1)
    return total

def intersect(a,b):
    lo,hi=max(a.lo,b.lo),min(a.hi,b.hi)
    assert lo<=hi
    return B(lo,hi)

@cache
def offsets(n):
    return sum(210*(k//48)+30*((k%48)//8)+2*(k%8) for k in range(n))

@cache
def count_bounds(a,b,ratio):
    first=B(0);second=B(0)
    while a<b:
        end=min(b,a+a//ratio+1)
        n=count(end)-count(a)
        if n:
            gaps=offsets(n)
            low=Q(n*n,n*end-gaps)
            high=Q(n,a)-Q(n+gaps,a*end)
            low2=Q(n**3,(n*end-gaps)**2)
            high2=Q(n,a*a)-Q((a+end)*(n+gaps),(a*end)**2)
            first+=B(frac(low).lo,frac(high).hi)
            second+=B(frac(low2).lo,frac(high2).hi)
        a=end
    return first,second

def analytic_packet(cap,ratio=0):
    @cache
    def prefix(x):
        if x<=cap:
            return rough(x)[1]+sum((B(1)/p for p in (2,3,5,7,11,13,17)),B(-1))
        lx=B(x).log()
        left=lx.log()+B('.26149721')
        right=lx.log()+B('.26149722')+B(2)/((lx/2).exp()*lx)
        return B(left.lo,right.hi)
    @cache
    def sums(a,b):
        if b<=cap:
            _,u,v=rough(a);_,t,w=rough(b)
            return t-u,w-v
        n=count(b)-count(a)
        one=intersect(prefix(b)-prefix(a),B((B(n)/b).lo,(B(n)/a).hi))
        v=B(0)
        if a<cap:
            v=rough(cap)[2]-rough(a)[2]
        for t,w in physical_intervals(max(a,cap),b):
            k=count(w)-count(t)
            h=intersect(prefix(w)-prefix(t),B((B(k)/w).lo,(B(k)/t).hi))
            v+=B((h/w).lo,(h/t).hi)
        if ratio:
            first,second=count_bounds(max(a,cap),b,ratio)
            if a<cap:
                first+=rough(cap)[1]-rough(a)[1]
                second+=rough(cap)[2]-rough(a)[2]
            one=intersect(one,first);v=intersect(v,second)
        return one,v
    @cache
    def packet(a,b):
        if b<=cap:return portion(a,b)
        start=max(a,71)
        sm=[Q(1,p-1) for p in small if a<p<=min(71,b)]
        g=sum(sm,Q(0));g2=sum((x*x for x in sm),Q(0))
        f,s=sums(start,b)
        a1=frac(g)+f+s*(B(1)+B(1)/(b-1))
        b1=frac(g)+f+s*(B(1)+B(1)/start)
        a2=frac(g2)+s*(B(1)+B(1)/(b-1))**2
        b2=frac(g2)+s*(B(1)+B(1)/start)**2
        return Q(a1.lo),Q(b1.hi),Q(a2.lo),Q(b2.hi)
    return packet

def activate_analytic(cap,ratio=0):
    exact_portion=globals()['portion']
    analytic=analytic_packet(cap,ratio)
    # Keep the original exact packet at and below the cutoff.
    merged=lambda a,b:exact_portion(a,b) if b<=cap else analytic(a,b)
    calc.packet.positive_packet=calc.packet.portion=merged
    calc.packet.rank=lambda x:count(x)+5 if x>=53 else sum(p<=x for p in small)
    @cache
    def access(i,j):
        a,b=calc.physical[i],calc.physical[j]
        q,t,u,v=merged(a,b)
        return B(frac(q).lo,frac(t).hi),B(frac(u).lo,frac(v).hi),upper_log(i,j),B(a).log()
    short.summary=access
    calc.prior_block=short.module['make_blocks'](53,packet=access,small_block=short.small_block)
    @cache
    def gblock(left,right):
        if right<=left:return [B(1)]+[B(0)]*7
        a,b=calc.physical[left] if left else 2,calc.physical[right]
        sums=[B(0)]*8
        for p in calc.packet.small:
            if a<p<=b:
                g=B(1)/(p-1)
                for j in range(1,8):sums[j]+=g**j
        h1,h2=sums[1],sums[2]
        if b>53:
            aa=max(53,a)
            for x,y in calc.intervals(aa,b):
                f,t,u,v=merged(x,y)
                sq=B(frac(u).lo,frac(v).hi)
                sums[1]+=B(frac(f).lo,frac(t).hi);sums[2]+=sq
                for j in range(3,8):
                    sums[j]+=sq*B((B(1)/(y-1)).lo,(B(1)/x).hi)**(j-2)
            f,t,u,v=merged(aa,b)
            sums[1]=intersect(sums[1],h1+B(frac(f).lo,frac(t).hi))
            sums[2]=intersect(sums[2],h2+B(frac(u).lo,frac(v).hi))
        values=[B(1)]
        for j in range(1,8):
            e=sum(((-1)**(i-1)*sums[i]*values[j-i] for i in range(1,j+1)),B(0))/j
            values.append(B(max(0,e.lo),max(0,e.hi)) if j<=right-left else B(0))
        return values
    calc.g_block=gblock
    assert all(calc.packet.rank(x)==i for i,x in calc.physical.items())

switch={90:('.19280601','.18674293'),95:('.18291089','.18087686'),100:('.17921708','.17884808'),
        105:('.178105532','.172026145'),115:('.170798200','.169685460'),120:('.169607846','.169032132'),
        125:('.168929675','.168758944'),128:('.168771360','.168705516')}

def run():
    def lower_text(x,places):
        scale=10**places;v=(x*scale).__floor__();n=abs(v)
        return ('-' if v<0 else '')+str(n//scale)+'.'+str(n%scale).zfill(places)
    for l,r,*params in common.fixed:
        rows,mins,speeds=common.weights(l,r,*params)
        ordinary=calc.ordinary(l,r,rows,mins,speeds)
        root=Q(calc.root_credit(l,r,*common.root_plans[l]).lo) if l in common.active_rows else Q(0)
        upper,classes=common.fixed_refunds(l,r,rows)
        sq=Q(common.early_sq[l]) if l<105 else Q(calc.square(l).hi)
        net=[Q(o.lo)+root+upper-sq-Q('1e-12')-Q(sw) for o,sw in zip(ordinary,switch[l])]
        print(l,r,'net',*(lower_text(t,12) for t in net),'root',lower_text(root,10),
              'upper',lower_text(upper,10),classes,flush=True)

if __name__=='__main__':
    import sys
    if '--baseline' not in sys.argv:activate('--whole' not in sys.argv)
    if '--cap' in sys.argv:
        ratio=int(sys.argv[sys.argv.index('--mesh')+1]) if '--mesh' in sys.argv else 0
        activate_analytic(int(sys.argv[sys.argv.index('--cap')+1]),ratio)
    run()
