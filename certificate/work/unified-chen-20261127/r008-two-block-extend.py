"""Directed finite two-block ordinary estimates in the central Chen range."""
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from math import comb, factorial
import sys

short=import_module('r008-ordinary-short-check')
B=short.B
packet=short.packet
old=short.raw_model
physical=short.physical
more={19:71,29:113,33:139,45:199,68:347,87:457,103:569,235:1487,352:2381,
      525:3779,790:6067,1190:9643,1785:15289,2590:23209,3900:36787,5750:56713,8500:87557}
physical.update(more)
packet.thresholds.update(more)
fixed_cutoffs=sorted(set(physical.values()))
wheel_moments=import_module('r008-low-prime-moments').rough
small_sums=tuple(sum(p**j for p in packet.small if p>13) for j in range(5))

@cache
def rough(x):
    """Return the unit and the primes after 53, with powers up to four."""
    if x<53:raise ValueError("Small primes are kept separately")
    return tuple(v-sm for v,sm in zip(wheel_moments(x),small_sums))

packet.rough=rough
packet.portion=packet.positive_packet

@cache
def intervals(x,y):
    points=[x,*[p for p in fixed_cutoffs if x<p<y],y]
    out=[]
    for start,end in zip(points,points[1:]):
        while end-1>F(3,2)*start:
            stop=3*start//2+1
            out.append((start,stop))
            start=stop
        if start!=end:out.append((start,end))
    return out

@cache
def g_block(left,right):
    if right<=left:return [B(1)]+[B(0)]*7
    x,y=physical[left] if left else 2,physical[right]
    sums=[B(0)]*8
    for p in packet.small:
        if x<p<=y:
            g=B(1)/(p-1)
            for j in range(1,8):sums[j]+=g**j
    if y>53:
        for h,u in intervals(max(x,53),y):
            f0,f1,s0,s1=packet.positive_packet(h,u)
            g1=B(short.exact(f0).lo,short.exact(f1).hi)
            g2=B(short.exact(s0).lo,short.exact(s1).hi)
            sums[1]+=g1;sums[2]+=g2
            for j in range(3,8):
                sums[j]+=g2*B((B(1)/(u-1)).lo,(B(1)/h).hi)**(j-2)
    values=[B(1)]
    for j in range(1,8):
        next_value=sum((((-1)**(i-1))*sums[i]*values[j-i] for i in range(1,j+1)),B(0))/j
        values.append(B(max(0,next_value.lo),max(0,next_value.hi)) if j<=right-left else B(0))
    return values

prior_block=short.raw.block
@cache
def block(left,right,kind):
    if kind=='g':return g_block(left,right),[B(0)]*8
    return prior_block(left,right,kind)
short.raw.block=short.env['block']=block

def ordinary(l,r,rows,gates,speeds):
    assert len(rows)==len(gates)+1 and len(gates)==len(speeds)
    assert all(max(physical[k],physical[i],physical.get(j,0))<(B(3)*l/32).exp().lo
               for k,i,j,d in rows)
    functions=[(B(str(t)),B(str(w))-l*B(str(t))) for w,t in zip(gates,speeds)]
    old.gates=short.env['gates']=functions
    old.items=short.env['items']=rows
    return short.wrapper['short_slab'](l,r)

def root_credit(l,r,split,indices):
    Z=B(3)*l/32
    Y=B('.741')*(1-2*(-Z/2).exp()/Z)
    _,k,_,_=old.root_bound(l,r,Y)
    f,s,_,_=short.summary(15,split)
    oldharm=sum((B(1)/p for p in short.known[:15]),B(0))+f-s/(1+B(1)/53)
    outer=Z.log()+B('.26149721')-B('.5')-oldharm
    ws=B(1);total=B(0)
    pi=Z.exp()/Z*(1+B('1.5')/Z)
    norm=B(6)*50/193*(-B(l)/2).exp()*Z/Y*(2**k)*short.vol[k]
    for j,idx in enumerate(indices):
        if j:ws*= (outer-B(j-1)/(physical[split]-1))/j
        assert ws.lo>0 and idx<=split
        u=g_block(k,idx)
        gain=ws*(u[6-j]-u[7-j])*short.vol[k]*Z/B('.744605')
        cost=norm*pi**j/factorial(j)*sum((comb(idx-k,d)*(short.heads[k]/2+d*B(physical[idx]).log()+j*Z)
                                            for d in (6-j,7-j)),B(0))
        assert gain.lo>=0
        total+=gain-cost
    return total

denominator=10**18
def lower(x):return F((F(x.lo)*denominator)//1,denominator)
def upper(x):return F(-((-F(x.hi)*denominator)//1),denominator)

@cache
def log_mean(start,finish):
    if start==finish:return F(0)
    x,y=physical[start],physical[finish]
    mass=sum(p for p in packet.small if x<p<=min(y,53))
    if y>53:mass+=rough(y)[1]-rough(max(x,53))[1]
    return upper((B(mass)/(finish-start)).log())

@cache
def elements(start,finish,j):
    val=g_block(start,finish)[j]
    return lower(val),upper(val)

def upper_credit(l,r,rows,preselected=False,min_row=0,max_row=8):
    choices=(19,29,45,68,96,157,235,352,525,790,1190,1785,2590,3900,5750,8500)
    Z=B(3)*l/32;Y=B('.741')*(1-2*(-Z/2).exp()/Z)
    height=(B(3)*l/32).exp().lo
    harmonic_error=2*(-Z/2).exp()/Z+B('.000011')
    edges=[(B(3)/32,B(0)),*old.gates,(B(65)/192,B(0))]
    def gate(j,t):
        slope,offset=edges[j]
        return short.env['min'](B(65)*t/192,short.env['max'](B(3)*t/32,slope*t+offset))
    total=F(0);selected=[]
    for i,(k,u,m,shape) in enumerate(rows):
        ul,ur=gate(i,l),gate(i,r)
        vl,vr=gate(i+1,l),gate(i+1,r)
        harmonic=short.env['min']((vl/ul).log(),(vr/ur).log())-harmonic_error
        base=lower(short.vol[k]*Z*harmonic/(2*B('.744605')))
        # Keep the tiny exponential and the Fourier mass in the same unit.
        highcost=3*B(50)/193*(B(3)*r/32)/Y*(2**k)*short.vol[k]*(vl-B(l)/2).exp()
        norm=F(highcost.hi); mp=upper((1+B('1.5')/vl)/vl)
        prefix=upper(short.heads[k]/2); logU=log_mean(k,u);nU=u-k
        odd_factor=1-elements(k,u,1)[1]
        valid=[v for v in choices if u<v and (not m or v<=m) and physical[v]<height]
        best=F(0);best_plan=()
        if preselected:
            def nearest(mark,active):
                return min(active,key=lambda v:(abs(v-mark),v)) if active else None
            scale,first,second,small_scale=preselected
            T0=nearest(scale[i] if isinstance(scale,tuple) else scale*u,valid)
        for T in ([T0] if preselected and T0 is not None else [] if preselected else valid):
            subtotal=F(0);plan=[]
            for j in (0,1,2):
                record=F(0);param=None
                capped=[v for v in valid if v<=T]
                fixed_s=nearest(small_scale*T,capped) if preselected and j==2 else T
                for small in ([fixed_s] if preselected else valid):
                    if small>T:break
                    if small-u<3-j:continue
                    ca,cb=comb(small-u,3-j),comb(small-u,4-j)
                    effect=odd_factor*elements(u,small,3-j)[0]-elements(u,small,4-j)[1]
                    if effect<=0 or base<=0:continue
                    A=ca*(1+nU)+cb
                    shortlog=log_mean(u,small)
                    fixed=ca*((3-j)*shortlog*(1+nU)+logU*nU)+cb*(4-j)*shortlog
                    permitted=[t for t in valid if t>T]
                    if j==0:big_values=[T]
                    elif preselected:
                        fixed_b=nearest((first if j==1 else second)*T,permitted)
                        big_values=[fixed_b] if fixed_b is not None else []
                    else:big_values=permitted
                    for big in big_values:
                        if big-T<j:continue
                        mass=elements(T,big,j)[0] if j else 1
                        count=comb(big-T,j)
                        marked=fixed+A*(prefix+j*log_mean(T,big))
                        credit=base*mass*effect-norm*count*(F('1.002')*A+mp*marked)
                        if credit>record:record,param=credit,(small,big)
                subtotal+=record;plan.append(param)
            if subtotal>best:best,best_plan=subtotal,(T,*plan)
        if min_row<=i<=max_row:total+=best
        selected.append((best,best_plan))
    return B(total.numerator)/total.denominator,selected

slabs=[
    (105,115,[(9,157,0,632),(7,103,0,632),(5,45,0,632),(3,29,1785,652),
              (3,19,790,652),(3,15,421,652),(2,11,201,652),(2,8,103,652),(2,5,68,432)],
     (12.4,16,19.5,22.25,25,27.25,30,32.375),(.39,.36,.37,.49,.49,.49,.49,.49),157,(157,157,68,29)),
    (115,120,[(9,235,0,632),(7,103,0,632),(5,45,0,652),(5,45,2590,632),
              (3,29,1785,652),(3,19,790,652),(2,12,352,652),(2,8,157,652),(5,8,103,430)],
     (15.25,19.375,22.25,24.25,27.125,30.25,33.5,36.25),(.4,.35,.385,.49,.49,.49,.49,.49),157,(157,157,157,45)),
    (120,125,[(11,235,0,632),(7,157,0,632),(5,68,0,652),(5,45,3900,632),
              (3,29,2590,652),(3,19,1190,652),(3,15,421,652),(2,11,201,652),(2,7,96,652)],
     (15.75,19.75,22.75,25.875,28.875,31.625,34.625,37.5),(.375,.35,.40,.49,.49,.49,.49,.49),157,(157,157,157,68)),
    (125,128,[(11,352,0,632),(9,235,0,632),(7,103,0,632),(5,68,8500,652),
              (5,45,3900,632),(3,29,1785,652),(3,19,525,652),(2,12,235,652),(2,8,103,652)],
     (15.625,19.125,22.5,25.125,28.5,32.375,36,39.375),(.40,.36,.39,.49,.49,.49,.49,.49),235,(235,235,235,68)),
    (128,130,[(13,352,0,632),(9,235,0,632),(7,157,0,632),(5,68,0,652),
              (5,45,3900,652),(3,29,1785,652),(3,19,790,652),(2,12,352,652),(2,8,157,652)],
     (15.75,19.75,22.5,25.875,29.75,33.5,36.625,40),(.385,.35,.345,.375,.49,.49,.49,.49),352,(352,352,352,96,19))]

def square(l):
    Z=B(3)*l/32
    return B('1.5')/(B('.70')*(Z.exp()-1))+B('11.25')*Z/B('.70')*(-B(l)/5).exp()+6*Z*(l+1)/B('.70')*(-3*B(l)/10).exp()+B('1e-8')

def switch_bounds(l,r,rate):
    st=import_module('r008-strip')
    gate=import_module('r007-cut-low-side')
    rad=F(rate)
    first,d0=gate.center.principal(l,l,rate,True,False)
    end,d1=gate.center.principal(l,r,rate,True,False)
    tangent=first+(end-first)*d1/d0
    assert end.lo>first.hi
    lo=gate.printed(gate.lo.lowest,l,r,73,True,part=-2,rho=rate)
    mid=gate.printed(gate.mi.estimate,l,r,F('.28'),rho=rate,prime_spacing=True)
    _,phys=st.averaged(l,r,8,(1,16,64,256),rad,wheel=8,coarse=True,
                      shape=F(1,2),cuts=(F(1,64),F(1,8)),plain=True)
    left=F(first.hi)+lo+mid+phys
    rates=[F(1,2)-(1-F(3,32))/4-rad/2-F(6,l),F(1,2)-F('.28')-rad/2-F(3,l),
           F(1,2)-2*rad-2*F('2.4543')/(l*(rad*l+F('2.4543')))]
    right=F(tangent.hi)+sum(fee*st.z.upper_exp(-decay*(r-l))
                             for fee,decay in zip((lo,mid,phys),rates))
    return left,right

if __name__=='__main__':
    assert all(packet.rank(p)==i for i,p in physical.items())
    for l,r,rows,gates,speeds,split,cutoffs in slabs:
        values=ordinary(l,r,rows,gates,speeds)
        gain=root_credit(l,r,split,cutoffs)
        upper_gain,plans=upper_credit(l,r,rows)
        sq=square(l)
        print(l,r,'ordinary',*[f'{b.lo:.10f}' for b in values],
              'root gain',f'{gain.lo:.10f}','upper gain',f'{upper_gain.lo:.10f}',
              'square',f'{sq.hi:.10f}','adjusted',
              *[f'{(v+gain+upper_gain-sq-B("1e-12")).lo:.10f}' for v in values],flush=True)
        if '--switch' in sys.argv:
            rate=sys.argv[sys.argv.index('--switch')+1]
            switched=switch_bounds(l,r,rate)
            margins=[F(v.lo)+F(gain.lo)+F(upper_gain.lo)-F(sq.hi)-F('1e-12')-u
                     for v,u in zip(values,switched)]
            print('  switch',*(f'{float(x):.12f}' for x in switched),'net',
                  *(f'{float(x):.12f}' for x in margins),flush=True)
