"""Price the manuscript's ordinary and switched weights at the six pairs of endpoints."""
from fractions import Fraction as Q
from importlib import import_module

grid = import_module('r009-low-fixed-grid')
local = grid.local
both, m = local.both, local.sieve
from bounds import I, as_text, exp, exp_times, log, log_interval


def fixed_shapes(l, r, beta, cap, head, ix,original_clipping=True):
    support_cap = 51 if l < 60 else 85
    count, limit = 0, m.upper(grid.b_log_head(head)+5*log(cap))
    prices = []
    for h, u, v, code in grid.supports[ix]:
        degrees = tuple(map(int, str(code)))
        mean, mass, mark = both.abc(h, u, v, degrees)
        prices.append(tuple(both.rounded(w) for w in (m.upper(mean), mass, mark)))
        for j,d in enumerate(degrees):
            if j>m.rank(v)-m.rank(u):break
            t=min(d,m.rank(u)-m.rank(h))
            count=max(count,1+m.rank(h)+t+j)
            limit=max(limit,m.upper(grid.b_log_head(h)+t*log(u)+j*log(v)+beta*r))
    assert count <= (11 if l<60 else 13) and m.rank(head)+5<=(11 if l<60 else 14) and limit < support_cap
    mean, mass, mark=zip(*prices)
    slope=[(l+r)*a/8+c for a,c in zip(mass,mark)]
    assert all(u<v for u,v in zip(mean,mean[1:])) and all(u>v for u,v in zip(slope,slope[1:]))
    unclipped=[both.nearest(Q(3,5)*exp(l/2)*(mean[i+1]-mean[i])/(slope[i]-slope[i+1]))
               for i in range(len(prices)-1)]
    ceiling=m.lower(exp(beta*r-(r-l)/2)).__floor__()
    assert m.upper(exp(beta*r-(r-l)/2)).__floor__()==ceiling
    gates=[min(ceiling,max(cap+i,g)) for i,g in enumerate(unclipped,1)]
    assert cap<gates[0] and gates==sorted(set(gates)) and m.upper(log(gates[-1]))<l/2
    assert m.upper(log(gates[-1]))+(r-l)/2<beta*r and m.upper(log(gates[-1]))<beta*l
    clamped=[i for i,(g,h) in enumerate(zip(unclipped,gates),1) if g!=h]
    if original_clipping:assert clamped==([5] if ix==0 else [1] if ix==5 else [])
    return gates,mean,[max(mass[i:]) for i in range(len(mass))],[max(mark[i:]) for i in range(len(mark))]


def ordinary(l,r,beta,cap,head,ix,principal_cap=Q('1.41')):
    gates,principal,mass,mark=fixed_shapes(l,r,beta,cap,head,ix)
    volume=local.paper.volume(cap)
    root,_,root_mark=both.abc(head,cap,cap,(5,))
    root_mark-=local.capped_refund(head,cap,mass[0],mark[0])
    assert root_mark>=0
    moment=m.scalar(2,cap)
    gap=m.lower(Q(1,2)+moment[0]-moment[5]-log_interval(log(cap))-Q('.261497213'))
    endpoint=m.upper(2*exp(-beta*l/2)/(beta*l))
    if beta*r>Q('18.42'):
        endpoint=max(endpoint,m.upper(Q('.12')*Q('18.42')*exp(-Q('18.42')/2)))
    if ix==5:
        endpoint=m.upper(Q('.12')*beta*l*exp(-beta*l/2))
    constant=I(principal[0]*(Q('.002584')-m.scalar(71,cap)[4]-gap)+principal[-1]*endpoint)
    all_q=log_interval(I(beta*r)/log(cap))+Q('.002584')-m.scalar(71,cap)[4]-gap+endpoint
    assert m.upper(Q(3,5)*(1+principal[-1]*all_q/(2*volume)))<principal_cap<=2
    for i,g in enumerate(gates):
        dp=principal[i+1]-principal[i]
        assert g>=157 and Q('1.51012')*g/(g-1)<Q('1.52')
        constant+=I(dp*Q('1.52'))/(g*log(g))
        if (log(g)+(r-l)/2).hi>=log(10**8).lo:constant+=dp*Q('.000222')
    values=[]
    for L in (l,r):
        knots=[log(cap),*[log(g)+(L-l)/2 for g in gates],I(beta*L)]
        harmonic=constant+sum((d*log_interval(v/u) for d,u,v in zip(principal,knots,knots[1:])),I(0))
        fee=6*exp(-L/2)*(2+I(both.sigma*root_mark)/volume)
        for i,x in enumerate(knots[1:]):
            da=mass[i]-(mass[i+1] if i<len(gates) else 0)
            dc=mark[i]-(mark[i+1] if i<len(gates) else 0)
            component=I(Q('1.002')*da)+dc*(I(1)/x+I('1.5')/(x*x))
            if i<len(gates):
                weighted=exp_times(m.upper(gates[i]*component),-l/2)
            else:
                weighted=exp_times(m.upper(component),(beta-Q(1,2))*L)
            fee+=3*both.sigma*weighted/volume
        values.append(m.lower((m.lower(root)-harmonic/2)/volume-fee))
    return gates,values


def run():
    reported=map(Q,('.00090690','.00156545','.00080715','.00027685','.00173995','.00011144'))
    with local.pricing(plain_tags=True):
        for ix,(data,cost,target) in enumerate(zip(grid.parameters,grid.charges,reported)):
            l,r,z,beta=map(Q,data[:4]);cap,head=data[4:]
            assert m.rank(m.upper(exp(z)).__floor__())==m.rank(cap)
            gates,ends=ordinary(l,r,beta,cap,head,ix)
            left,right=ends;sa,sb,sq=map(Q,cost)
            if ix==5:
                assert left<right
                net=min(left-sa,right-sb)-sq-Q('1e-12')
            elif left>=right and sb>=sa:
                net=right-sb-sq-Q('1e-12')
            elif left>=right and sb<sa:
                net=min(left-sa,right-sb)-sq-Q('1e-12')
            else:
                net=m.lower(local.paper.z.outer.mixed(l,r,ends,[I(sa),I(sb)],sq))
            print(l,r,'windows',len(gates)+1,'ordinary',*[as_text(I(v),False,12) for v in ends],
                  'switch',*[str(v) for v in cost[:2]],'net',as_text(I(net),False,12),
                  'gates',gates,flush=True)
            # Each printed ordinary endpoint is rounded down to nine places.
            assert net-Q(1,10**9)>target


if __name__=='__main__':run()
