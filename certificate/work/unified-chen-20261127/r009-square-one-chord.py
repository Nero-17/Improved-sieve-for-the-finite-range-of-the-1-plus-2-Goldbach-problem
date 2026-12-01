"""Compare full hard and tapered high-prime integrals on a common denominator chord."""
from fractions import Fraction as Q
from importlib import import_module

cell = import_module('r007-head-ordinary-main')
B, point = cell.B, cell.point
a, start, c, b = Q(3,32), Q(21,80), Q(31,96), Q(65,192)


def charge(l,h,ql,qh,ramp=False):
    # levels ql,qh interpolate an effective level, so D(x)=intercept+slope*x.
    slope = (qh-ql)/(h-l)-1
    intercept = ql-l-slope*l
    baseline = (point(h*(ql-l)/(l*(qh-h)))).log()/point(intercept)
    if ramp:
        assert l>=c
        linear = (point((ql-l)/(qh-h))).log()/point(-slope)
        baseline = (point(b)*baseline-linear)/point(b-c)
    return B('1.78108')*point(a)*baseline


def evaluate(left,right):
    cell.L=left
    endpoints=(start,Q('.272'),Q('.28125'),b)
    sigma=lambda x: Q(int(cell.square_rate(x,right).lo*100000),100000)
    levels={x:sigma(x) for x in endpoints}
    hard=sum((charge(l,h,levels[l],levels[h]) for l,h in zip(endpoints,endpoints[1:])),B(0))
    x=Q(1,3)
    def value(u,l,h,ql,qh): return ql+(u-l)*(qh-ql)/(h-l)
    t=value(x,endpoints[-2],b,levels[endpoints[-2]],levels[b])
    old=hard-B('1.78107')*point(a*(b-c)/(2*x*(t-x)))
    for cuts in ((start,b),(start,Q('.28125'),b),(start,Q('.272'),b)):
        total=B(0)
        for l,h in zip(cuts,cuts[1:]):
            part=tuple(x for x in (l,c,h) if l<=x<=h)
            part=tuple(sorted(set(part)))
            for u,v in zip(part,part[1:]):
                total+=charge(u,v,value(u,l,h,levels[l],levels[h]),value(v,l,h,levels[l],levels[h]),ramp=(u>=c))
        print(left,right,cuts,'old',old.hi,'change', (total-old).hi,flush=True)


if __name__=='__main__':
    for l,h in ((108,120),(120,140),(140,155)):
        evaluate(l,h)
