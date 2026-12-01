"""Low ordinary Fourier prices after averaging the character on the marked prime."""
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from itertools import combinations
from unittest.mock import patch
import sys

common = import_module("r010-unified-window")
lower = import_module("r010-lower-family")
d, m = common.core, common.q
I = d.I
sigma = F(50,193)


def parameters(index):
    data = d.grid.parameters[index]
    return (*map(F,data[:4]),*data[4:])


def shapes(index):
    cap = parameters(index)[4]
    if index == 5:
        return common.numeric(common.three_rules(),cap)
    return common.lower.shapes(cap)


@cache
def prices(shape):
    h,i,t,digits = shape
    mu,a,c = d.both.abc(h,i,t,tuple(map(int,str(digits))))
    return tuple(d.both.rounded(x) for x in (m.upper(mu),a,c))


def verify_const():
    alpha, s = F(193,100), F(243,100)
    q=83
    qpower=d.exp(m.lower(s*d.log(q)))
    euler=(F("1.7")*d.log(2*q)+F(".65"))/qpower+d.log(q)/((q-1)*(qpower-1))
    gamma=(d.log(s/(2*F("3.14159265")))/2-1/(4*s)+euler)/alpha
    assert gamma.hi < I("-.29931068").lo
    alpha3=(F(3,2),F(103,50),F(5,2))
    weights=(F(1,4),F(1,2),F(1,4))
    e2=(2*d.log(2*q)+F("1.2"))/q**2+d.log(q)/((q-1)*(q**2-1))
    assert e2.hi < I(".0017").lo
    assert sum(w/(2*a) for w,a in zip(weights,alpha3))<F(".2547")
    assert sum(w/a*(1/(a+F(1,2))+1/(a-F(1,2))) for w,a in zip(weights,alpha3))<F(".584")
    g3=sum((w/a*(d.log((a+F(1,2))/(2*F("3.14159265")))/2-1/(4*(a+F(1,2)))+F(".0017"))
            for w,a in zip(weights,alpha3)),I(0))
    assert g3.hi < I("-.2933258").lo
    for index in range(6):
        l,r,z,b,cap,h=parameters(index)
        second=(2+I(r/4)*(16+I(r)/d.log(2)+cap+1))*d.exp(-l/2)
        assert second.hi<I(".000002").lo
    return gamma


def prep(index, rows, root_credit, credit, qslope=sigma):
    l,r,z,b,cap,h=parameters(index)
    pairs=[(prices(row),row) for row in rows]
    if index==5 or tuple(rows)!=tuple(shapes(index)):
        sel,gates=common.select(pairs,l,r,cap,True,1 if index==5 else 0,b)
    else:
        with patch.object(d.grid,"supports",{index:rows}):
            gates,*unused=d.fixed_shapes(l,r,b,cap,h,index,original_clipping=False)
        sel=rows
    rat=qslope/sigma
    data=[prices(row) for row in sel]
    P,A,C=zip(*data)
    mass=[a*rat for a in A]
    mark=[max(F(0),rat*c-(credit/sigma)*a) for a,c in zip(A,C)]
    mass=tuple(max(mass[i:]) for i in range(len(mass)))
    mark=tuple(max(mark[i:]) for i in range(len(mark)))
    rootmark=d.both.abc(h,cap,cap,(5,))[2]
    rawrefund=d.local.capped_refund(h,cap,mass[0],mark[0])
    maxlog=m.upper(d.grid.b_log_head(h)+5*d.log(cap))
    return (gates,P,mass,mark), min(rootmark,rawrefund+root_credit*rootmark/(sigma*maxlog)), tuple(sel)


def evaluate(index,rows,root_credit=F(".06249"),credit=F(".2993"),qslope=sigma,published=False,move_gate=None):
    l,r,z,b,cap,h=parameters(index)
    table,refund,selected=prep(index,tuple(rows),root_credit,credit,qslope)
    if move_gate is not None:
        at,factor=move_gate
        gates=list(table[0])
        gates[at-1]=(factor*gates[at-1]+F(1,2)).__floor__()
        assert gates==sorted(set(gates)) and cap<gates[0]
        assert m.upper(d.log(gates[-1]))<l/2 and m.upper(d.log(gates[-1]))+(r-l)/2<b*r
        table=(gates,*table[1:])
    with patch.object(d,"fixed_shapes",lambda *a:table),patch.object(d.local,"capped_refund",lambda *a:refund):
        _,values=d.ordinary(l,r,b,cap,h,index,F("1.5"))
    if published:
        assert (b*r)<m.lower(19*d.log(10))
        gates,_,mass,mark=table
        for j,L in enumerate((l,r)):
            endpoints=[d.log(g)+(L-l)/2 for g in gates]+[I(b*L)]
            gain=I(0)
            for k,v in enumerate(endpoints):
                da=mass[k]-(mass[k+1] if k+1<len(mass) else 0)
                dc=mark[k]-(mark[k+1] if k+1<len(mark) else 0)
                term=F(".002")*da+I(F(".2238")*dc)/(v*v)
                if k<len(gates):
                    gain+=gates[k]*d.exp(-l/2)*term
                else:
                    gain+=d.exp((b-F(1,2))*L)*term
            values[j]+=m.lower(3*sigma*gain/d.local.paper.volume(cap))
    a,e,sq=map(F,d.grid.charges[index])
    if index==5:
        assert values[1]>=values[0] or e>=a
        net=min(values[0]-a,values[1]-e)-sq-F("1e-12")
    else:
        net=m.lower(d.local.paper.z.outer.mixed(l,r,values,[I(a),I(e)],sq))
    return net,values,selected


def display(v):
    return d.as_text(I(v),False,12)


def explore():
    print("Hadamard signed constant",d.as_text(verify_const(),True,12))
    with common.hermite.prices((11,37,179)):
        for index in range(6):
            data=shapes(index)
            with_old,_,sel=evaluate(index,data,F(0),F(0))
            old_const=evaluate(index,data,credit=F(".06249"))[0]
            new=evaluate(index,data)[0]
            print("original",index,len(sel),display(with_old),display(old_const),display(new),flush=True)
            current=tuple(sel)
            while len(current)>2:
                trials=[]
                for i in range(len(current)):
                    candidate=current[:i]+current[i+1:]
                    try:
                        tup=evaluate(index,candidate)
                    except (AssertionError,ValueError,IndexError):
                        continue
                    trials.append(tup)
                if not trials:
                    break
                net,value,chosen=max(trials,key=lambda t:t[0])
                print("one fewer",index,len(chosen),display(net),chosen,flush=True)
                if net<0:
                    break
                current=chosen


def report():
    print("single Hadamard constant",d.as_text(verify_const(),True,12))
    trimmed = (range(6),(0,1,2,4,5),(1,2,3,4,6,7),range(8),
               (0,1,2,3,4,5,6),(2,1,0,9,8,6,5,4,16,15,13,12))
    with common.hermite.prices((11,37,179)):
        for i,inds in enumerate(trimmed):
            rows=shapes(i)
            def three(proposal):
                return evaluate(i,proposal,credit=F(".2933"),qslope=F(".2547"))
            data=(evaluate(i,rows,F(0),F(0))[0],evaluate(i,rows,credit=F(".06249"))[0],
                  evaluate(i,rows)[0],three(rows)[0],three(tuple(rows[j] for j in inds))[0])
            assert min(data)>0
            print("row",i,len(inds),*(display(n) for n in data),flush=True)
        for inds in ((1,2,5,6,8,9,11,15,16),(1,2,5,6,8,9,10,11,15,16)):
            for i in (2,3,4):
                rows=lower.fixed_dilation(parameters(i)[4],inds)
                net,ends,actual=evaluate(i,rows,credit=F(".2933"),qslope=F(".2547"))
                assert net>0
                print("common",len(inds),i,len(actual),*[display(x) for x in (*ends,net)])
        ix=3
        seven=tuple(shapes(ix)[j] for j in (0,1,2,3,4,5,7))
        net,ends,active=evaluate(ix,seven,credit=F(".2933"),qslope=F(".2547"),
                                 published=True,move_gate=(2,F(5,4)))
        assert net>F(".000013789919")
        print("68 to 73, revised second gate",len(active),*[display(x) for x in (*ends,net)])


if __name__=="__main__":
    if "--explore" in sys.argv:
        explore()
    else:
        report()
