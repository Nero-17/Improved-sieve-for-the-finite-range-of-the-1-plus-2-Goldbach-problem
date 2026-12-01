"""Fixed first-row moments from the eight classes modulo 30, with three subtractions."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import prod

row = import_module('r009-low-first-sharing')
radial = import_module('r009-low-radial-moments')
old, m, outer = row.old, row.m, row.outer
I, log = old.I, old.log


def atoms(y):
    assert 0<=y<=179
    yield from (p for p in (3,5,7) if p<=y)
    for k in range(y//30+1):
        for r in (1,7,11,13,17,19,23,29):
            p = 30*k+r
            if 7<p<=y and p%7 and p not in (121,143,169):
                yield p


def volume(y):
    return prod(Q(p-2,p-1) for p in atoms(y))


def two_residues(y,weight):
    """Prime-sum identity on the first row using only residues 1 and 5 modulo 6."""
    eligible=tuple(n for n in range(5,y+1) if n%6 in (1,5))
    all_values=sum((weight(n) for n in eligible),0)
    pairs=sum((weight(d*n) for d in eligible if d*d<=y for n in eligible if d<=n<=y//d),0)
    return int(y>=3)*weight(3)+all_values-pairs+int(y>=175)*weight(175)


def switched_moments(y,top):
    data = [p for p in atoms(top) if p>y]
    sum1 = sum((Q(1,p-1) for p in data),Q(0))
    sum2 = sum((Q(1,(p-1)**2) for p in data),Q(0))
    ans = []
    for weighted in (False,True):
        head = m.unit
        for p in atoms(y):
            head = m.times(head,m.add(m.unit,m.small_jet(p,weighted,True)))
        one = m.zero
        squares = m.zero
        for p in data:
            jet = m.small_jet(p,weighted)
            one = m.add(one,jet)
            squares = m.add(squares,m.times(jet,jet))
        two = tuple((x-y)/2 for x,y in zip(m.times(one,one),squares))
        total = m.times(head,m.add(m.add(m.unit,one),two))
        ans.append((total[0]-1,total[1],total[2]))
    return 1-sum1+(sum1*sum1-sum2)/2,ans


def first():
    lo,hi,Z,beta,cap,head,top = Q('42.83'),Q(52),Q('4.45'),Q('.35'),83,13,179
    old.primes = tuple(atoms(top))
    for x in range(3,180):
        assert list(atoms(x))==sorted(atoms(x))
        # The powers of two compare every coefficient of both integer identities.
        assert sum(1<<n for n in atoms(x))==two_residues(x,lambda n:1<<n)
    old.coefficients.cache_clear()
    _,o,curvature = row.ordinary(lo,hi,Z,lo,factor=Q(5,8))
    V = volume(cap)
    main,mom = switched_moments(head,top)
    ratio = main*volume(head)/V
    gap = m.lower(Q(1,2)+sum((Q(1,p) for p in atoms(cap)),Q(0))-log(Z)-Q('.26157'))
    outer.kernel['log_moments'] = lambda p: mom
    outer.kernel['survival'] = volume
    joint=outer.kernel['pair_error'](lo,hi,beta*lo,beta*hi,Z,gap)
    mass=log(((1-2*beta)*hi+Q('.2'))/Z)+outer.kernel['rho']((1-2*beta)*lo+Q('.2'))-gap
    x=(1-2*beta-Z/hi)/beta
    collision=sum((Q(1,p*(p-1)) for p in atoms(top) if p>cap),Q(0))*(log(1+x)/(1+x/2)/(4*beta)+joint/mass)/V
    def prices(rounded=None):
        if rounded is not None:
            outer.kernel['log_moments'] = lambda p: rounded
        out=[]
        for L in (lo,hi):
            spectra=outer.kernel['spectral'](head,beta,Z/hi,base=lo,threshold=L,exact_volume=V)[0]
            main = (I(Q(radial.integral(L,beta,Z,gap).hi))+joint)*ratio
            out.append(main+collision+spectra)
        return out,outer.mixed(lo,hi,tuple(m.lower(v) for v in o),out,row.first_squares_and_ends())
    costs,net = prices()
    print('ordinary',*[old.as_text(x,False,12) for x in o],'ordinary curvature',old.as_text(curvature,True,12))
    print('ratio',old.as_text(I(ratio),True,12),'gap',old.as_text(I(gap),False,12),'collision',old.as_text(collision,True,12))
    for triplet in mom: print('switched moments',*[old.as_text(x,True,8) for x in triplet])
    print('switched',*[old.as_text(x,True,12) for x in costs],'net',old.as_text(net,False,12))
    rounded = [[I(-(-m.upper(x)//1)) for x in triplet] for triplet in mom]
    prices2,net2 = prices(rounded)
    print('ceilings',[[int(m.upper(z)) for z in g] for g in rounded], 'rounded switch',*[old.as_text(x,True,12) for x in prices2],'rounded net',old.as_text(net2,False,12))
    assert net2.lo>I(Q('.0003')).hi


if __name__=='__main__': first()
