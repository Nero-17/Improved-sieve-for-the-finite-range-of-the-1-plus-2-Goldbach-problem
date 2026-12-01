"""Evaluate the nine-row outer cutoffs and all 13 assigned rebates on one three-weight wheel."""
from fractions import Fraction as F
from importlib import import_module
from itertools import product

wheel=import_module('r008-central-inverse-wheel')
gates=import_module('r008-two-block-gates')
base=wheel.common
B=base.B


def floor_options(slab,bias):
    left,right,inner,outer=slab[:4]
    midpoint=F(left+right,2)
    samples=[midpoint*(F(3,32)+F(i,9)*(F(65,192)-F(3,32))) for i in range(1,9)]
    rows=base.weights(left,right,inner,outer,[(8*x)//1 for x in samples])[0]
    prices=gates.paper_prices(left,right,tuple(rows))
    floors=[]
    clearance=F(1)
    width=F(0)
    for x,first,last in zip(samples,prices,prices[1:]):
        principal=last[0]-first[0]
        unmarked=first[1]-last[1]
        marked=first[2]-last[2]
        assert min(principal.lo,unmarked.lo,marked.lo)>0
        eightfold=8*(principal/(unmarked*wheel.frac(x)+marked)).log()+wheel.frac(bias)
        lower,upper=F(eightfold.lo),F(eightfold.hi)
        floors.append(tuple(range(lower//1,upper//1+1)))
        clearance=min(clearance,lower-lower//1,upper//1+1-upper) if lower//1==upper//1 else F(0)
        width=max(width,upper-lower)
    return floors,clearance,width


def evaluate(slab,integers):
    left,right,inner,outer=slab[:4]
    rows,positions,slopes=base.weights(left,right,inner,outer,integers)
    ordinary=base.calc.ordinary(left,right,rows,positions,slopes)
    root=F(base.calc.root_credit(left,right,*base.root_plans[left]).lo) if left in base.active_rows else F(0)
    rebate,classes=base.fixed_refunds(left,right,rows)
    switched=tuple(map(F,wheel.switch[left]))
    square=F(base.early_sq[left]) if left<105 else F(base.calc.square(left).hi)
    return tuple(F(v.lo)+root+rebate-u-square-F('1e-12') for v,u in zip(ordinary,switched)),classes


def display(x,upper=False):
    scale=10**12
    integer= -((-x*scale)//1) if upper else (x*scale)//1
    n=abs(integer)
    return ('-' if integer<0 else '')+f'{n//scale}.{n%scale:012d}'


def run(bias=F(1,2)):
    wheel.activate()
    def forbid_positive_moment(*args):
        raise AssertionError("A positive-power wheel was requested in the three-weight run.")
    base.calc.rough=base.calc.packet.rough=forbid_positive_moment
    minimum=F(1)
    for slab in base.fixed:
        options,clearance,width=floor_options(slab,bias)
        branches=tuple(product(*options))
        if bias==F(1,2):
            assert len(branches)==1 and clearance>F('0.000268') and width<F('0.138')
        ends=[F(1),F(1)]
        for choice in branches:
            values,count=evaluate(slab,choice)
            ends=[min(a,b) for a,b in zip(ends,values)]
        charged=[v+F(sw) for v,sw in zip(ends,wheel.switch[slab[0]])]
        print(*slab[:2],'ordinary less squares/edges',*map(display,charged),
              'switch',*wheel.switch[slab[0]],'net',*map(display,ends),'floor options',options,
              'clearance',display(clearance),'width',display(width,True),
              'branches',len(branches),'rebates',count,flush=True)
        minimum=min(minimum,*ends)
    print('minimum',display(minimum),flush=True)
    assert minimum>(F('0.000193167') if bias==F(1,2) else 0)


if __name__=='__main__':
    import sys
    run(F(sys.argv[1]) if len(sys.argv)>1 else F(1,2))
