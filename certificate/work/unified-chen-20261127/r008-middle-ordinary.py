"""Three-node ordinary distribution estimate for the central Chen parameters."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import isqrt
import sys
from contextlib import redirect_stdout
from io import StringIO

args=list(sys.argv[1:])
high = import_module('r008-high')
ordinary = import_module('r007-head-ordinary-main')
publication = import_module('r006-sharp-ordinary')
B = high.B
a,cut = B(3)/32,B('.2625')
ps=[p for p in range(2,5004) if all(p%d for d in range(2,isqrt(p)+1))]
slopes={11:('.016','.036'),13:('.018','.039'),17:('.020','.040'),19:('.022','.044')}


@cache
def logp(p):
    return B(p).log()


def smallest(*choices):
    return B(min(x.hi for x in choices))


def check_seeds():
    seeds=import_module('r008-parity-seeds')
    for row in seeds.parameters:seeds.verify(*row)


def price(lo,hi,rate,parts=6,verbose=False,tail_bound=None,tail_only=False):
    k,Y=publication.published(lo,hi,Q(3,32))
    k,y=ordinary.point(k),ordinary.point(Y)
    assert y.lo>B('.7397').hi
    high.check_log_saving(k)
    theta=B(rate); t=theta/k; lt=B(lo); rt=B(hi)
    turn=theta-3*k*a
    xs=[a+(turn-a)*i/parts for i in range(parts+1)]
    xs.extend(turn+(cut-turn)*i/parts for i in range(1,parts+1))
    def width(x):
        return B(min(a.lo,((theta-x)/(3*k)).lo),min(a.hi,((theta-x)/(3*k)).hi))
    def bound(x0,x1,loss,r,root):
        ws=[a,a] if root else [width(x0),width(x1)]
        bmin,bmax=ws[1]*lt,ws[0]*rt
        e=lambda u:B('.12')*u*u*(-u/2).exp()
        r=min(r,max(p for p in ps if logp(p).hi<bmin.lo))
        removed=B('1.67')+sum((logp(p)/p for p in ps if 2<p<=r),B(0))
        mass=1+(1-removed+e(bmin))/bmax
        first=B('1.002')+2/(bmin*bmin)
        # With theta(v)<=1.002 v, ignore the increasing portion of
        # (log(v)-B/2)/v below exp(1+B/2) in partial summation.
        hp=B('1.002')*(B('.25')+1/(bmin*bmin))
        half=hp+2*(-bmin/2).exp()/(bmin*bmin)
        # The theta bound is valid on the entire central range.
        small=ps[ps.index(r)] if r in ps else max(p for p in ps if p<r)
        lp=logp(small)
        tr=sum((logp(p) for p in ps if p<=small),B(0))
        correction=lp*(1-lp/2)*B('1.002')-lp*tr/small+1
        assert correction.hi<0
        first=smallest(first,B('1.002')+2*correction/(bmax*bmax))
        wts=(high.pos(mass-first+half),high.pos(first-2*half),half)
        mprime=mass-1/bmax
        dprime=first-2/(bmax*bmax)
        hprime=hp
        prime=(high.pos(mprime-dprime+hprime),high.pos(dprime-2*hprime),hprime)
        mc=1/bmin; dc=2/(bmin*bmin); hc=2*(-bmin/2).exp()/(bmin*bmin)
        continuous=(high.pos(mc-dc+hc),high.pos(dc-2*hc),hc)
        @cache
        def cofactor(i):
            return B(min(((t-x-w*i/2)*l-loss).lo for x,w in zip([x0,x1],ws) for l in (lt,rt)))
        ratio=B(min(((t-x-loss/lt)/w).lo for x,w in zip([x0,x1],ws)))
        tail=(-bmin).exp()/(B('.171')*bmin)
        row=[B(1)]; remainder=B(0); best=high.parity_polygon(cofactor(0))
        for j in range(1,6):
            if ratio.lo<=j-1: break
            new=[B(0) for _ in range(2*j+1)]
            for i,cnt in enumerate(row):
                factor=cnt/(ratio-B(i)/2)
                remainder+=factor*tail
                for s,w in enumerate(wts):new[i+s]+=factor*w
            row=new
            value=remainder+sum((w*high.parity_polygon(cofactor(i)) for i,w in enumerate(row)),B(0))
            best=smallest(best,value)
        wheel=B(1)
        for p in ps:
            if p<=min(r,19):wheel*=1-B(1)/p
        se,so=map(B,slopes[min(r,19)])
        even_kernel=lambda u: B('.52')+se*high.pos(20-u)
        odd_kernel=lambda u: B('.52')+so*high.pos(20-u)
        unit=B(0) if root else (-cofactor(0)).exp()/wheel
        sign=int(root)
        row=[(B(int(sign==0)),B(int(sign==1)))]
        paid=B(0)
        best=smallest(best,(odd_kernel if sign else even_kernel)(cofactor(0))+unit)
        @cache
        def source_value(i,idx):
            return ((B(0),B('.2'),B('.5'),B(1))[idx]*(-cofactor(i+2))).exp()
        for j in range(1,6):
            if ratio.lo<=j-1:break
            new=[[B(0),B(0)] for _ in range(2*j+1)]
            source=[B(0) for _ in range(4)]
            for i,(even,odd) in enumerate(row):
                den=ratio-B(i)/2
                ff,gg=even/den,odd/den
                paid+=(ff+gg)*tail
                for m in range(4):source[m]+=gg*source_value(i,m)
                for s,(w,v) in enumerate(zip(prime,continuous)):
                    new[i+s][0]+=ff*v+gg*w
                    new[i+s][1]+=gg*v+ff*w
            paid+=smallest(*source)*B('1.002')/(wheel*bmin)
            row=new
            value=paid+sum((f*even_kernel(cofactor(i))+g*odd_kernel(cofactor(i)) for i,(f,g) in enumerate(row)),B(0))+unit
            best=smallest(best,value)
        return best
    @cache
    def harmonic(x,y):
        return ((y/x).log()+ordinary.base.positive_negative(y*lt)[0]+ordinary.base.positive_negative(x*lt)[1])/2
    def combined(r,loss):
        root=bound(B(0),B(0),loss,r,True)
        qs=sum((harmonic(x,z)*bound(x,z,loss,r,False) for x,z in zip(xs,xs[1:])),B(0))
        return root,qs
    if tail_only:
        return tail_bound(combined)
    finite=[];V=B(1);delta=B(1);seen=B(0)
    for i,p in enumerate(ps,1):
        if p>251:break
        if p<=19:delta*=1-B(1)/p
        if p>=11:
            g=B(1)/(p-1);mass=(B(i-4)-2*B(min(1,seen.lo)))*delta
            exponent=3*y/(k*V)
            finite.append((p,g,mass,exponent));seen+=g
        if p>2:V*=1-B(1)/(p-1)
    total=B(0); roots=B(0); marked=B(0); prev=10
    for n in (11,13,17,19,23,29,31,37,43,53,67,83,107,149,191,251):
        r=next(p for p in ps if p>prev)
        segments=2 if n<=43 else 1
        for j in range(segments):
            l=B(j)/segments;h=B(j+1)/segments;dm=B(0);loss=B(0)
            for p,g,v,exponent in finite:
                if prev<p<=n:
                    d=exponent*g
                    dm+=v*(-exponent).exp()*((-d*l).exp()-(-d*h).exp())/d
                    loss=B(max(loss.hi,(exponent/(1-g*h)).hi))
            root,qs=combined(r,loss)
            roots+=dm*root;marked+=dm*qs;total+=dm*(root+qs)
        prev=n
    left_tail=B(0)
    if tail_bound is None:
        for n in (383,593,911,1409,2203,3407,5003):
            r=next(p for p in ps if p>prev)
            dm=B('.171025')*sum((B(i-4)/(p**3) for i,p in enumerate(ps,1) if prev<p<=n),B(0))
            root,qs=combined(r,3*B(n).log())
            if (root+qs).hi<1:
                roots+=dm*root;marked+=dm*qs
            left_tail+=dm*smallest(root+qs,B(1));prev=n
        total+=left_tail+high.tail(5003)
    else:
        total+=tail_bound(combined)
    pref=6*a*lt*B('2.5')/y
    common=B('.600001')+B(50)/193*(t*lt+B(105).log()/2)
    full=pref*(common-B(200)/193)*total*((t-B('.5'))*lt).exp()
    full+=pref*common*(64*((2*a-B('.5'))*lt).exp()+(-lt/2).exp()+((cut-B('.5'))*lt).exp())
    full+=48*a*lt/y*((3*lt*lt+30*lt+50)*((t-1)*lt).exp()+lt/4*((t+B(65)/192-1)*lt).exp())
    full+=40*a*lt*lt/y*(-lt).exp()
    if verbose:
        factor=pref*(common-B(200)/193)*((t-B('.5'))*lt).exp()
        print('root marked shared',*[float(v.hi) for v in (factor*roots,factor*marked,full-factor*(roots+marked))])
        if tail_bound is None:print('tail',*[float(v.hi) for v in (left_tail,high.tail(5003),total)])
    return full


def rebate(left,right,at,rate):
    ar=Q(3,32);theta=Q(rate);s=(theta-ar)/ar;turn=theta-3*ar
    X=ordinary.point
    U=2*ordinary.eg/X(s)*(1+ordinary.integral_I(s-3))
    f=ordinary.root(theta)
    mass=a*(2*ordinary.eg/3-U)
    moment=a*(X(turn)*2*ordinary.eg/3-a*U-a*(X(s+1)*f-2*ordinary.eg*B(3).log()))
    low=mass*mass/moment
    def primitive(x):
        t=X(theta)
        return (x/(t-x)).log()/(t*t)+1/(t*(t-x))
    upper=B('3.56214')*a*a*(primitive(cut)-primitive(X(turn)))
    errors=B('.000222')+2*(-a*left/2).exp()/(a*left)
    ex=1/((a*left).exp()-1);maxD=B('3.56216')*a*a/((X(theta)-cut)*(X(theta)-cut))
    integral=low+upper-(errors+ex/a)*maxD
    k,Y=publication.published(left,right,ar)
    T=B(5)/16*a*at/X(Y)*B(99)/128
    T_max=B(5)/16*a*right/X(Y)*B(99)/128
    upper_derivative=(U-2*ordinary.eg*(X(s)-2).log()/(X(s)-1))/X(s)
    assert (B('.36')*upper_derivative/T_max-B('.000014')*T_max*T_max).lo>0
    tangent=B(left+right)/2
    factor=B(at)*(2*tangent-at)/(tangent*tangent)
    gain=B('.36')*factor/T*(integral/2+(U-f)/X(s+1))
    return gain-B('.000014')*T*T*(1+((cut/a).log()+errors+ex)/2)


def square_gain(left,right):
    conv=import_module('r007-head-convolution')
    X=ordinary.point;ordinary.L=left
    knots=(Q('.2625'),Q('.272'),Q('.28125'),Q(65,192))
    original={x:Q(int(ordinary.square_rate(x,right).lo*100000),100000) for x in knots}
    y=B('.740') if left>=120 else B('.741')*(1-2*(-a*left/2).exp()/(a*left))
    def cost(l,h,shift):
        t0,t1=original[l]+shift,original[h]+shift
        v=t0-(t1-t0)/(h-l)*l
        return ordinary.eg*X(Q(3,32)/v)*X(h*(t0-l)/(l*(t1-h))).log()
    gain=B(0)
    for l,h in zip(knots,knots[1:]):
        logR=B('1.42').log()+(B('.25')-X(h)/2)*left-B(left).log()/2
        delta=2*B('1.78107')*y*sum(conv.gain(logR.exp()),B(0))/(B('.375')*right)
        shift=Q(int(delta.lo*10**9),10**9)
        gain+=cost(l,h,0)-cost(l,h,shift)
    return gain


def audit(l,h,rate,parts=6):
    k,Y=publication.published(l,h,Q(3,32));t=B(rate)/ordinary.point(k)
    ordinary.L=l
    with redirect_stdout(StringIO()):
        main=ordinary.compare([rate]*6,Q('.2625'),h,{rate:'0 0 0 0 0 0 0 0 0 0 0'})[0]
    extra=square_gain(l,h)
    fee=price(l,h,rate,parts=parts,verbose=True)
    beta=B('.5')-t-B(2)/l
    assert beta.lo>0
    print('band',l,h,rate,'main',main.lo,'extra square',extra.lo,'fee',fee.hi,'beta',beta.lo,flush=True)
    output=[]
    for at in (l,h):
        discounted=fee*(-beta*(at-l)).exp();wall=rebate(l,h,at,rate)
        net=main+extra+wall-discounted-B('1e-18')
        print('endpoint',at,'wall',wall.lo,'distribution',discounted.hi,'ordinary',net.lo,flush=True)
        output.append(net)
    return output


def full_audit():
    check_seeds()
    cases=((105,112,'.475','.175099610','.173505264','.00017511'),
           (112,120,'.475','.173505264','.173048134','.00437639'),
           (120,140,'.477','.173048134','.174330447','.00460422'),
           (140,155,'.477','.178759112','.180813344','.00253979'))
    for left,right,theta,c0,c1,lower in cases:
        values=audit(left,right,theta)
        margin=min((v-B(c)).lo for v,c in zip(values,(c0,c1)))
        assert margin>B(lower).hi
        print('paired margin',left,right,margin,flush=True)


if __name__=='__main__':
    if args==['seeds']:
        check_seeds();sys.exit()
    if not args or args==['verify']:
        full_audit();sys.exit()
    left,right,rate=args[:3]
    audit(int(left),int(right),rate,parts=int(args[3]) if len(args)>3 else 6)
