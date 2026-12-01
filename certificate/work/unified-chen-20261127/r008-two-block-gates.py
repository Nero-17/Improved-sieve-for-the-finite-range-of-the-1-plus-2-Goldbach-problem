"""Shared formulae for successive outer-prime thresholds in the nine-row weight."""
from fractions import Fraction as F
from functools import cache
from importlib import import_module
from math import factorial

base=import_module('r008-two-block-common-proof')
cost=cache(base.costs)


@cache
def paper_prices(l,r,rows):
    """Coefficients per unit dq/(2q log q), for design only, at the slab midpoint."""
    calc=base.calc;B=calc.B;raw=calc.short.raw
    L=B(l+r)/2;Z=3*L/32;Y=B('.741')*(1-2*(-Z/2).exp()/Z)
    unit=6*B(50)/193*Z/Y*(-L/2).exp()
    output=[]
    for k,u,m,degree in rows:
        order=tuple(map(int,str(degree)))
        M=calc.short.wrapper['main_row'](k,u,m,degree,L,L)
        if m:
            _,P,Q=raw.abc(k,u,m,order)
        else:
            n=Z.exp()/Z*(1+B('1.5')/Z)-(u+1)
            theta=B('1.002')*Z.exp()-sum(raw.logs[:u],B(0))
            ug=raw.block(k,u,'g')[0];ux,ul=raw.block(k,u,'x');uh,uv=raw.block(k,u,'h')
            wg=calc.short.coarse(u,Z)[1]
            P=Q=B(0)
            for j,h in enumerate(order):
                for i in range(min(h,u-k)+1):
                    x=(ug[1] if i<h else B(0))+(wg if j+1<len(order) and i<=order[j+1] else B(0))-1
                    extra=B(max(0,x.lo),max(0,x.hi))*2
                    U=ux[i]+extra*uh[i];T=ul[i]+extra*uv[i]+calc.short.heads[k]*U/2
                    P+=U*n**j/factorial(j);Q+=T*n**j/factorial(j)
                    if j:Q+=U*theta*n**(j-1)/factorial(j-1)
            P*=2**k*calc.short.vol[k];Q*=2**k*calc.short.vol[k]
        output.append((M,P*unit,Q*unit))
    return output


def midpoint_gates(l,r,rows):
    """Apply one logarithm per adjacent pair. Both interval endpoints must round alike."""
    B=base.calc.B
    prices=paper_prices(l,r,tuple(rows))
    midpoint=B(l+r)/2
    integers=[]
    separation=F(1)
    width=F(0)
    for index,(left,right) in enumerate(zip(prices,prices[1:]),1):
        principal=right[0]-left[0]
        unmarked=left[1]-right[1]
        marked=left[2]-right[2]
        assert min(principal.lo,unmarked.lo,marked.lo)>0
        sample=midpoint*(B(3)/32+B(index)/9*(B(65)/192-B(3)/32))
        eightfold=8*(principal/(unmarked*sample+marked)).log()
        lower,upper=F(eightfold.lo),F(eightfold.hi)
        n=lower//1
        assert upper<n+1
        integers.append(n)
        separation=min(separation,lower-n,n+1-upper)
        width=max(width,upper-lower)
    return tuple(integers),separation,width


def compare(slab):
    l,r,inner,outer=slab[:4]
    # Read only the head, block ranks and degrees from the common weight.
    # These are independent of its q windows. Seed it with nine equal windows.
    sample=[(8*F(l+r,2)*(F(3,32)+F(j,9)*(F(65,192)-F(3,32))))//1 for j in range(1,9)]
    nine=base.weights(l,r,inner,outer,sample)[0]
    integers,separation,width=midpoint_gates(l,r,nine)
    nine,starts,slopes=base.weights(l,r,inner,outer,integers)
    ordinary=base.calc.ordinary(l,r,nine,starts,slopes)
    root=F(base.calc.root_credit(l,r,*base.root_plans[l]).lo) if l in base.active_rows else F(0)
    refund,_=base.fixed_refunds(l,r,nine)
    switched,square=cost(l,r)
    net=[F(o.lo)+root+refund-upper-square-F('1e-12') for o,upper in zip(ordinary,switched)]
    assert min(net)>F('0.00031468')
    return integers,net,separation,width


if __name__=='__main__':
    for slab in base.fixed:
        integers,net,separation,width=compare(slab)
        # All displayed lower bounds are rounded down, all widths rounded up.
        scale=10**9
        display=lambda n:f'{n//scale}.{n%scale:09d}'
        lower=lambda x:display((x*scale)//1)
        upper=lambda x:display(-((-x*scale)//1))
        print(*slab[:2],integers,*map(lower,net),'floor clearance',lower(separation),
              'interval width',upper(width),flush=True)
