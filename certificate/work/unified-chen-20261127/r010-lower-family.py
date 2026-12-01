"""Test scalar dilations of the same geometric family on the three lower slabs."""
from importlib import import_module
from fractions import Fraction as Q
from unittest.mock import patch
from math import sqrt
s=import_module('r010-unified-window')
d=s.core; m=d.m


def scaled(c,K=2971,ipower=.5,opower=1,scale_head=True,keep_first=False,indices=range(17),tail_dilation=None):
    small=[p for p in d.local.paper.small if p<=c]
    allp=sorted(set(small+[p for p in s.prefixes if p<=c]))
    sc=min(1,c/K)
    def near(x,ps):return min(ps,key=lambda p:(abs(p-x),p))
    rows=[]
    base=s.three_rules()
    for index in indices:
        h,i,t,digits=base[index]
        if digits==430 and tail_dilation and len(tail_dilation)==3:
            den,shift,factor=tail_dilation
            T=near(min(c,t*t/den),allp)
            I=min(T,near(factor*sqrt(T)+shift,allp))
        else:
            fi,ft=tail_dilation if digits==430 and tail_dilation else (sc**ipower,sc**opower)
            T=near(t*ft,allp) if t and t*ft<c else c
            I=min(T,near(i*fi,allp))
        if scale_head:
            target={632:15*sqrt(I)/16,652:max(5,.9*sqrt(I)),430:2*sqrt(I)+.5}[digits]
            H=near(target,small)
        else:H=h
        rows.append((min(H,I),I,T,digits))
    if keep_first:
        rows.append(s.lower.shapes(c)[0])
    return tuple(dict.fromkeys(rows))


def check(index,rows,early=1,strict=False,principal_bound=Q('1.416')):
    l,r,z,b=map(Q,d.grid.parameters[index][:4]);cap,head=d.grid.parameters[index][4:]
    a,e,sq=map(Q,d.grid.charges[index])
    with s.hermite.prices((11,37,179)):
        prices=[]
        for h,i,t,code in rows:
            val,A,C=d.both.abc(h,i,t,tuple(map(int,str(code))))
            prices.append((tuple(d.both.rounded(v) for v in (m.upper(val),A,C)),(h,i,t,code)))
        chosen,gates=s.select(prices,l,r,cap,True,early,b)
        raw={v:k for k,v in prices}
        P,A,C=zip(*(raw[y] for y in chosen))
        A=[max(A[k:]) for k in range(len(A))];C=[max(C[k:]) for k in range(len(C))]
        with patch.object(d,'fixed_shapes',lambda *args:(gates,P,A,C)):
            _,v=d.ordinary(l,r,b,cap,head,index,principal_bound if strict else Q(2))
        if v[1]<=v[0]:
            net=min(v[0]-a,v[1]-e)-sq-Q('1e-12')
        else:net=m.lower(d.local.paper.z.outer.mixed(l,r,v,[d.I(a),d.I(e)],sq))
        if strict:
            assert v[1]>=v[0] or e>=a, 'inspect inverse chord separately'
            maxf,maxlog=0,0
            for H,i,t,degrees in chosen:
                for j,k in enumerate(map(int,str(degrees))):
                    if j>m.rank(t)-m.rank(i):break
                    k=min(k,m.rank(i)-m.rank(H))
                    maxf=max(maxf,1+m.rank(H)+j+k)
                    maxlog=max(maxlog,m.upper(d.grid.b_log_head(H)+k*d.log(i)+j*d.log(t)+b*r))
            print('endpoints',index,len(chosen),*[d.as_text(d.I(x),False,14) for x in v],
                  'modulus',maxf,float(maxlog),'net',d.as_text(d.I(net),False,14),flush=True)
            assert maxf<=13 and maxlog<85
        return float(net),len(chosen)


def fixed_dilation(c,indices):
    small=[p for p in d.local.paper.small if p<=c]
    allowed=sorted(set(small+[p for p in s.prefixes if p<=c]))
    choose=lambda v,minset:min(minset,key=lambda p:(abs(v-p),p))
    def close_root(x,f,b=Q(0)):
        for lo,hi in zip(small,small[1:]):
            z=Q(lo+hi,2)-b
            if z>=0 and z*z>=f*f*x:return lo
        return small[-1]
    ans=[]
    for j in indices:
        h,i,t,degree=s.three_rules()[j]
        t=choose(Q(t,9),allowed) if t and t<9*c else c
        i=min(t,choose(Q(i,3),allowed))
        h={632:close_root(i,Q(15,16)),652:max(5,close_root(i,Q(9,10))),
           430:close_root(i,Q(2),Q(1,2))}[degree]
        ans.append((min(i,h),i,t,degree))
    return tuple(dict.fromkeys(ans))


def fixed_report():
    for indices in [(1,2,*range(4,12),15,16),(1,2,5,6,8,9,10,11,15,16)]:
        total=set()
        for j in (2,3,4):
            c=d.grid.parameters[j][4];a=fixed_dilation(c,indices)
            total.update(a); check(j,a,0,True,Q('1.5'))
        print('candidates',len(indices),'distinct prices across three caps',len(total),flush=True)

if __name__=='__main__':
    import sys
    if '--fixed' in sys.argv:
        fixed_report()
        raise SystemExit
    for K,ip,op,h in [(2971,.5,1,True),(2971,.7,.85,True),(2971,.5,.7,True),(4500,.5,1,True),
                      (4500,.5,.7,True),(2971,.5,1,False),(4000,.65,.8,True)]:
        values=[]
        for idx in (2,3,4):
            c=d.grid.parameters[idx][4]
            try:values.append(check(idx,scaled(c,K,ip,op,h)))
            except (AssertionError,ValueError,IndexError) as err: values.append(type(err).__name__)
        print(K,ip,op,h,values,flush=True)
