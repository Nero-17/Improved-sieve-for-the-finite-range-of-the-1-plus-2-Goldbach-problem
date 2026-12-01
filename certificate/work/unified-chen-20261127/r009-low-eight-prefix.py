"""Six ordinary rows with the switched sieve's seven prefixes and the one at 2213."""
from fractions import Fraction as Q
from importlib import import_module
from math import isqrt
from unittest.mock import patch

d=import_module('r009-low-support-direct')
needed=(359,383,587,641,661,941,2213,2971)
middle=((7,43,359,632),(5,19,359,652),(5,13,179,652),(7,17,113,430),
        (7,11,59,430),(5,7,31,430),(5,7,17,410))
terminal=((17,359,2971,432),(13,179,2971,632),(11,113,2971,632),(7,73,2971,652),
          (7,53,2971,652),(5,43,2213,652),(5,31,2213,652),(5,29,941,652),
          (5,19,641,652),(5,17,383,652),(11,23,359,430),(11,19,179,430),
          (7,17,137,430),(7,13,83,430))

def shapes(c,shared_middle=True):
    ps=[p for p in d.local.paper.small if p<=c]
    if c<=179:
        factors=((2,1),(1,1),(Q(3,4),Q(5,8)),(Q(3,4),Q(1,3)),
                 (Q(1,2),Q(1,5)),(Q(1,2),Q(1,10)))
        def shape(a,b):
            h=max(p for p in ps if p**2<=a*a*c)
            t=max(p for p in ps if p<=b*c)
            return h,t,t,2
        return tuple(shape(a,b) for a,b in factors)
    if c==359 and not shared_middle:return middle
    if c==2971:return terminal
    h=max(p for p in ps if 5*p*p<=c);i=max(p for p in ps if p*p<=20*c)
    scale=Q(min(c,661),661)
    possible=tuple(ps)+tuple(t for t in needed if 179<t<=c)
    def inn(t):
        if scale==1:return t
        # The midpoint test determines the nearest available prime to t sqrt(scale).
        for lo,hi in zip(possible,possible[1:]):
            if (lo+hi)**2>=4*t*t*scale:return lo
        return possible[-1]
    def far(t):return c if not t else min(possible,key=lambda p:(abs(p-t*scale),p))
    return ((h,i,c,632),*((a,inn(b),far(t),degree) for a,b,t,degree in
             ((7,53,0,632),(5,23,0,652),(5,13,359,652),(7,19,179,430),
              (7,13,89,430),(5,11,53,430),(5,13,31,410))))


published_cuts=(11,37,179)
reported=tuple(map(Q,('.00088267','.00152904','.00136522','.00004377','.00027352','.00015037')))


def audit_inputs():
    ps=[n for n in range(181,2972,2) if all(n%j for j in range(3,isqrt(n)+1,2))]
    for x in needed:
        n,a,b=d.local.paper.paper_moments[x]
        sub=[p for p in ps if p<=x]
        assert len(sub)==n
        assert a<=10**8*sum(Q(1,p) for p in sub)<=a+2
        assert b<=10**10*sum(Q(1,p*p) for p in sub)<=b+3


def audit_switch():
    from contextlib import redirect_stdout
    from io import StringIO
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent/'r009-low-common-switch'))
    seven=set(needed)-{2213}
    paper=d.local.paper; table={k:paper.paper_moments[k] for k in seven}
    prefix=paper.paper_prefix;seen=set()
    def checked(x,j):
        if x>179:
            assert x in seven
            seen.add(x)
        return prefix(x,j)
    with patch.dict(paper.paper_moments,table,clear=True),patch.object(paper,'paper_prefix',checked):
        v=import_module('verify')
        v.common.remote_harmonic=v.common.abel_moments
        with redirect_stdout(StringIO()):v.run()
    assert seen==seven
    print('Switched prefix reads',sorted(seen),flush=True)


def verify(cuts=published_cuts,shared_middle=True):
    rows=[shapes(line[4],shared_middle) for line in d.grid.parameters]
    price=d.local.paper
    original=d.fixed_shapes
    raw={k:price.paper_moments[k] for k in needed}
    with patch.dict(price.paper_moments,raw,clear=True),patch.object(d.grid,'supports',rows):
        pricing=d.local.pricing(plain_tags=True) if cuts is None else import_module('r009-low-hermite-prices').prices(cuts)
        with pricing,patch.object(d,'fixed_shapes',lambda *args:original(*args,original_clipping=False)):
            for j,(data,bill) in enumerate(zip(d.grid.parameters,d.grid.charges)):
                l,r,z,b=map(Q,data[:4]);cap,h=data[4:]
                assert d.m.rank(d.m.upper(d.exp(z)).__floor__())==d.m.rank(cap)
                g,v=d.ordinary(l,r,b,cap,h,j,Q('1.416') if cuts==published_cuts else Q(2))
                a,e,sq=map(Q,bill)
                vol=price.volume(cap)
                square=(Q(9,64)*min(Q('.00208'),d.m.upper(d.I('1.52')/(d.exp(z)*z)))+
                        12*d.exp(-3*l/10)+Q('.22')*d.exp(-l/5))/vol
                assert d.m.upper(square)<sq
                if j==5:
                    assert v[1]>v[0]
                    net=min(v[0]-a,v[1]-e)-sq-Q('1e-12')
                elif v[1]<=v[0] and a<=e:net=v[1]-e-sq-Q('1e-12')
                elif v[1]<=v[0] and a>e:net=min(v[0]-a,v[1]-e)-sq-Q('1e-12')
                else:net=d.m.lower(price.z.outer.mixed(l,r,v,[d.I(a),d.I(e)],sq))
                print(l,'count',len(rows[j]),'O',*[d.as_text(d.I(x),False,12) for x in v],
                      'net',d.as_text(d.I(net),False,12),'gates',g,flush=True)
                if cuts==published_cuts and shared_middle:
                    printed=tuple(Q((x*10**9).__floor__(),10**9) for x in v)
                    if j in (0,1,3):
                        t=(r-l)/8
                        slope=d.I(t*(e-a)/(printed[1]-printed[0]))/(d.exp(t)-1)
                        assert d.m.lower(slope)>{0:Q('1.883'),1:Q('1.185'),3:Q('2.847')}[j]
                    if j==2:assert printed[1]>printed[0] and e<a
                    if j==4:assert printed[1]<printed[0] and e>a
                    if j==5:assert printed[0]-a<printed[1]-e
                    chosen=0 if j in (2,5) else 1
                    assert printed[chosen]-(a,e)[chosen]-sq-Q('1e-12')>reported[j]
                if cuts is None:assert net>Q('.00004022')


if __name__=='__main__':
    import sys
    if '--check-switch' in sys.argv:
        audit_switch()
        raise SystemExit
    audit_inputs()
    opts=[v for v in sys.argv if v.startswith('--cuts=')]
    verify(tuple(map(int,opts[0][7:].split(','))) if opts else published_cuts,'--seven' not in sys.argv)
