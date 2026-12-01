"""A single physical upper-sieve menu tested on both sides of log N = 90."""
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path
from unittest.mock import patch
import sys

lower=import_module('r009-low-eight-prefix')
data=lower.d.local.paper.paper_moments
sys.path.insert(0,str(Path(__file__).resolve().parent/'r009-nine-windows'))
hermite=import_module('r009-low-hermite-prices')
core=import_module('r009-low-support-direct')
fit=import_module('r009-low-window-refit')
q=core.m
central=((23,661,0,632),(17,359,0,632),(13,179,0,632),(11,157,0,632),
         (7,79,0,652),(7,71,5569,652),(7,47,2971,652),(5,41,2213,652),
         (5,31,941,652),(5,23,941,652),(5,19,587,652),(13,29,383,430),
         (11,19,179,430),(7,17,157,430))
terminal=tuple((h,i,0 if t==2971 else t,d) for h,i,t,d in lower.terminal)
frozen=tuple(dict.fromkeys(terminal+tuple(central[i] for i in (0,5,6))))


def select(priced,l,r,cap,drop,early=None,beta=Q(65,192)):
    slope=lambda row:(l+r)*row[0][1]/8+row[0][2]
    rows=[];start=[]
    for ent in sorted(priced):
        while rows and slope(rows[-1])>slope(ent):
            x=(ent[0][0]-rows[-1][0][0])/(slope(rows[-1])-slope(ent))
            if x>start[-1]:break
            rows.pop();start.pop()
        if not rows:rows.append(ent);start.append(0)
        elif slope(rows[-1])>slope(ent):rows.append(ent);start.append(x)
    raw=[core.both.nearest(Q(3,5)*core.exp(l/2)*x) for x in start[1:]]
    if early is not None:
        while len(raw)>early and raw[early]<=cap:
            raw.pop(0);rows.pop(0)
    top=q.lower(core.exp(beta*r-(r-l)/2)).__floor__()
    if drop:
        while raw and raw[-1]>=top:raw.pop();rows.pop()
    gates=[min(top,max(cap+i+1,x)) for i,x in enumerate(raw)]
    if gates!=sorted(set(gates)):raise ValueError('clipped gates coincide')
    assert cap<gates[0] and q.upper(core.log(gates[-1]))<l/2
    assert q.upper(core.log(gates[-1]))+(r-l)/2<beta*r
    return tuple(v[1] for v in rows),gates


def numeric(menu,cap):
    return tuple(dict.fromkeys((h,i,min(t or cap,cap),d) for h,i,t,d in menu))


def low(menu,out=False,early=None):
    with hermite.prices(lower.published_cuts):
        priced=[]
        for h,i,t,d in numeric(menu,2971):
            v=core.both.abc(h,i,t,tuple(map(int,str(d))))
            priced.append((tuple(core.both.rounded(y) for y in (q.upper(v[0]),v[1],v[2])),(h,i,t,d)))
        rows,gates=select(priced,Q(80),Q(90),2971,True,early)
        raw={s:p for p,s in priced}
        pp,aa,cc=zip(*(raw[x] for x in rows))
        aa=[max(aa[i:]) for i in range(len(aa))]
        cc=[max(cc[i:]) for i in range(len(cc))]
        count=0;logcap=0
        for h,i,t,d in rows:
            for j,deg in enumerate(map(int,str(d))):
                if j>q.rank(t)-q.rank(i):break
                k=min(deg,q.rank(i)-q.rank(h))
                count=max(count,1+q.rank(h)+j+k)
                logcap=max(logcap,q.upper(core.grid.b_log_head(h)+k*core.log(i)+j*core.log(t)+Q(65*90,192)))
        assert count<=16 and logcap<128
        with patch.object(core,'fixed_shapes',lambda *a:(gates,pp,aa,cc)):
            _,o=core.ordinary(Q(80),Q(90),Q(65,192),2971,17,5,Q('1.416'))
        # Same secondary-term estimates as O2, using the slightly larger modulus cap.
        assert (2+Q(90,4)*(16+core.I(90)/core.log(2)+2972)).hi<(core.exp(40)/16).lo
        bill=map(Q,core.grid.charges[5]);a,b,sq=bill
        prices=float(min(v-c for v,c in zip(o,(a,b)))-sq-Q('1e-12'))
        if out:
            print('low',len(rows),prices,rows,'ordinary',*[core.as_text(core.I(v),False,12) for v in o],'gates',gates,
                  'modulus factors/log',count,float(logcap),flush=True)
        assert o[0]<o[1]
        return prices,rows


analytic=import_module('analytic-cap-principal')
prefixes=(359,383,587,641,661,941,2213,2971)
def analytic_mid(menu,point=False,ramp=False,short=True,out=False):
    raw={x:data[x] for x in prefixes}
    vals=[]
    with patch.dict(data,raw,clear=True),hermite.prices((11,37,179)):
        for l,r,T,h in ([(l,l+3,q.lower(core.exp(analytic.a*(l+Q(6,5)))).__floor__(),23 if l==90 else 29)
                         for l in range(90,108,3)] if short else analytic.rows):
            rows=numeric(menu,T)
            for H,i,t,d in rows:
                for j,deg in enumerate(map(int,str(d))):
                    assert 1+q.rank(H)+j+deg<=16
                    assert q.upper(core.grid.b_log_head(H)+deg*core.log(i)+j*core.log(t)+Q(65,192)*r)<128
            with patch.object(analytic,'shapes',rows):
                v,n=analytic.calc(Q(l),Q(r),T,h,point,ramp)
            vals.append(min(y-analytic.sw(l,x) for x,y in zip((l,r),v)))
            if out:print('central',l,r,T,h,n,*[core.as_text(core.I(y),False,12) for y in (*v,vals[-1])],flush=True)
    return min(vals),vals


def three_rules():
    small=tuple(lower.d.local.paper.small)
    assert small[0]==3 and small[-1]==179 and len(small)==40
    allowed=sorted(set(small+prefixes+(5500,)))
    def closest(x,choices):return min(choices,key=lambda p:(abs(p-x),p))
    def radical(x,factor,offset=Q(0)):
        # Compare offset + factor sqrt(x) to each exact midpoint, taking the lower endpoint on ties.
        for left,right in zip(small,small[1:]):
            difference=Q(left+right,2)-offset
            if difference>=0 and difference**2>=factor**2*x:return left
        return small[-1]
    rows=[]
    for j in range(4):
        i=closest(112*Q(9,5)**j,allowed)
        rows.append((radical(i,Q(15,16)),i,0,632))
    for j in range(8):
        x=468*Q(3,2)**j
        i=radical(x,Q(17,20))
        rows.append((max(5,radical(i,Q(9,10))),i,closest(x,allowed) if j<7 else 0,652))
    for j in range(5):
        t=closest(83*Q(7,5)**j,allowed);i=radical(t,Q(1),Q(5))
        rows.append((radical(i,Q(2),Q(1,2)),i,t,430))
    return tuple(rows)


if __name__=='__main__':
    if '--three' in sys.argv:
        review=import_module('r010-unified-window-review')
        candidates=three_rules()
        with patch.dict(data,{x:data[x] for x in prefixes},clear=True):
            net,chosen=low(candidates,out=True,early=1)
            assert net>.000061289901 and len(chosen)==16
        nums=review.run('three: fixed-count refund', 'dusart','prefix','1',True,'prefix','1',candidates)
        assert min(nums)>Q('.000154478960')
    else:
        low(frozen,out=True,early=1)
        minimum,_=analytic_mid(frozen,out=True)
        assert minimum>Q('.000162129328')
