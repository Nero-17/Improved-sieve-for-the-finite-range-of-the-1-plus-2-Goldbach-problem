"""Directed three-group ordinary distribution proof with common interpolation weights."""
from fractions import Fraction
from importlib import import_module

prefix = import_module('r011-ordinary-layer-prefix-review')
B, P, cosh = prefix.B, prefix.P, prefix.cosh
a, c = prefix.a, prefix.c

# Last prime, mass in millionths, common right-end weight, exponential mass.
rows = [(29, 2097, B(5)/12, 25), (53, 533, B('.42'), 60),
        (251, 474, B('.36'), None)]


def physical_weights():
    product = Fraction(1)
    reciprocal = Fraction(0)
    local = Fraction(0)
    for rank, prime in enumerate(prefix.primes, 1):
        reciprocal += Fraction(1, prime)
        if prime >= 11:
            g = Fraction(1, prime-1)
            A = 3*B('.7397')/(B('.9987')*prefix.bd(product))
            total = rank-4-2*min(1, local)
            x = A*prefix.bd(g)
            mass = prefix.bd(total)*(-A).exp()*(1-(-x).exp())/x
            yield prime, mass, A/prefix.bd(1-g), prefix.bd(reciprocal)
            local += g
        if prime > 2:
            product *= 1-Fraction(1, prime-1)


def group_constants():
    primes = list(physical_weights())
    lower = 0
    groups = []
    for upper, cap, weight, exp_cap in rows:
        block = [(m,d,j) for r,m,d,j in primes if lower < r <= upper]
        lower = upper
        d0,j0 = block[0][1:]
        d1,j1 = block[-1][1:]
        assert all(b[1].hi < v[1].lo and b[2].hi < v[2].lo for b,v in zip(block,block[1:]))
        mass = sum((m for m,d,j in block), B(0))
        mean_d = sum((m*d for m,d,j in block), B(0))/mass
        mean_j = sum((m*j for m,d,j in block), B(0))/mass
        d_weight = (mean_d-d0)/(d1-d0)
        j_weight = (mean_j-j0)/(j1-j0)
        assert (mass*10**6).hi < cap
        assert d_weight.hi < weight.lo and weight.hi < j_weight.lo
        if exp_cap is not None:
            assert sum((m*d.exp() for m,d,j in block),B(0)).hi < exp_cap
        groups.append((B(cap)/10**6,weight,exp_cap,d0,d1,j0,j1))
        print('group', upper, 'd weight upper', d_weight.hi, 'J weight lower', j_weight.lo)
    return groups


def average(x0, x1, weight):
    return (1-weight)*x0+weight*x1


def positive_one(x):
    return B(max(x.lo, 1), max(x.hi, 1))


def row_price(groups, l, h, theta, uniform=False):
    t = prefix.parameters(l, theta)
    w = (t-c)*l/3
    width = a*l
    error = B('.000222') if l==155 else 2*(-a*h/2).exp()/(a*h)
    K = (a*h).log()+B('.261498')+error
    elementary = five = triple = derivative = second = B(0)

    def D(d):
        u = t*l-d
        return B('1.002')/u*(1+1/(u-4))+1/(2*width)

    def E(d):
        return 1/((t-2*a)*l-d-4)

    for i,(mass,weight,exp_cap,d0,d1,j0,j1) in enumerate(groups):
        u = t*l-d1
        ell = u-2*width-4
        assert ell.lo > width.hi
        elementary += mass*((-u/2).exp()+((3*a-t)*l+d1).exp()*P(width)*P(width)*P(width)/6
                            +B(-4).exp()*P(ell)*P(width)*P(width)/4)
        s0,s1 = K-j0,K-j1
        assert s1.lo > 0
        if l==155:
            s0,s1 = positive_one(s0),positive_one(s1)
        coeff = mass*average(D(d0),D(d1),weight)
        def C(s):
            return cosh(s)-1-s*s/2
        five += coeff*average(C(s0),C(s1),weight)
        if uniform:
            def slope(s):
                return (s.exp()-(-s).exp())/2-s
            derivative += coeff*average(slope(s0),slope(s1),weight)
            second += coeff*average(cosh(s0)-1,cosh(s1)-1,weight)
        if i < (1 if l==108 else 2):
            triple += exp_cap*(-w).exp()*P(w)*P(w)*(3-2*(w-width).exp())/(4*ell)
        else:
            triple += mass*average(E(d0),E(d1),weight)*average(s0*s0,s1*s1,weight)*(B('1.5') if uniform else 1)/4
    single = prefix.single(l,t)
    tail = prefix.large(l,4600 if uniform else h,theta,'step')
    total = elementary+five+triple+single+tail
    slope = derivative-five
    curvature = second-3*derivative+2*five
    return [10**6*x for x in (elementary,five,triple,single,tail,total,slope,curvature)]


if __name__ == '__main__':
    groups = group_constants()
    for l,h,theta,cap in [(108,120,'.475','58.187'), (120,140,'.477','58.233'),
                          (140,155,'.477','52.958'), (155,155,'.477','46.882')]:
        out = row_price(groups,l,h,theta)
        print(l, 'millionths',*[str(x.hi)[:15] for x in out[:6]])
        assert out[5].hi < B(cap).lo
    out = row_price(groups,155,155,'.477',True)
    print('155 to 4600',*[str(x.hi)[:16] for x in out])
    assert out[5].hi < B('58.219').lo
    assert out[6].hi < B('60.291').lo and out[7].hi < B('-12').lo
