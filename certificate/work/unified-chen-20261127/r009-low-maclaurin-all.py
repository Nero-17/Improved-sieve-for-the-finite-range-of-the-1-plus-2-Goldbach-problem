"""Uniform upper-window spectral pricing on all six lower intervals."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from importlib import import_module
from io import StringIO
from math import prod
from unittest.mock import patch

src=import_module('r009-low-window-seven')
E,b,m,I=src.env,src.b,src.m,src.I
main=E.ordinary
original=b.abc
first_params=((F('42.83'),F(52),F('4.45'),F(5,8),F('.187435792000'),F('.188716364117'),F('.002249586')),
              (F(52),F(60),F('5.19'),F(1),F('.177005166968'),F('.180555767591'),F('.001766029')))


def early(params,all_credit=False):
    lo,hi,z,factor,sw_a,sw_b,sq=params
    old=main.z.old
    old.primes=main.small
    def coefficient(h,t,j):
        p,a,c=b.abc(h,t,t,(j,))
        return (m.lower(p) if j==5 else m.upper(p)),a,I(c)
    with patch.object(old,'coefficients',coefficient):
        c,ends,_=main.z.low.ordinary(lo,hi,z,lo,factor=factor)
        if lo==52 or all_credit:
            h=max(p for p in main.small if p*p<=4*c)
            _,a,mark=coefficient(h,c,2)
            raw=(a*b.log(prod(p for p in main.small if p<=c))+mark*m.rank(c))/2
            rf=I(min(m.lower(raw),m.lower(coefficient(7,c,5)[2])))
            ends=[v+6*old.slope*b.exp(-L/2)*rf/main.volume(c) for L,v in zip((lo,hi),ends)]
    n=main.z.outer.mixed(lo,hi,[m.lower(w) for w in ends],[I(sw_a),I(sw_b)],sq)
    return ends,n


def middle(range_data,refund=False):
    l,r,Z,beta,cap,h,c0,c1,sq=range_data
    params=(F(l),F(r),F(Z),F(beta),cap)
    with patch.object(b,'choose_menu',E.menu):
        o=b.ordinary(*params,h)
        if refund:
            nd=m.rank(cap)-len(main.small)
            logsum=b.log(prod(main.small))+nd*b.log(F(nd)/m.upper(main.moment(cap,1)-main.moment(179,1)))
            _,_,_,prices=E.menu(*params)
            a=max(p[1] for p in prices);c=max(p[2] for p in prices)
            credit=(a*logsum+c*m.rank(cap))/2
            credit=I(min(m.lower(credit),b.abc(h,cap,cap,(5,))[2]))
            o=[w+6*b.sigma*b.exp(-t/2)*credit/main.volume(cap) for t,w in zip(params[:2],o)]
    n=main.z.outer.mixed(F(l),F(r),[m.lower(w) for w in o],[I(F(c0)),I(F(c1))],F(sq))
    return o,n


def run(also_root=False,extra_refund=False,ends_only=False):
    E.initialize()
    def coefficient(h,i,j,d):
        if d==(5,) and not also_root:return original(h,i,j,d)
        with patch.object(m,'marked',src.maclaurin):
            return original.__wrapped__(h,i,j,d)
    with patch.object(b,'abc',coefficient):
        for row in first_params:
            ends,n=early(row,extra_refund)
            print(row[0],*[main.as_text(o,False,12) for o in ends],main.as_text(n,False,12),flush=True)
        for row in E.middle_ranges:
            try:ends,n=middle(row,extra_refund)
            except AssertionError:
                print(row[0],'extra refund exceeds the root mark',flush=True)
                ends,n=middle(row,False)
            print(row[0],*[main.as_text(o,False,12) for o in ends],main.as_text(n,False,12),flush=True)
        E.last(E.last_template(),True)


def six():
    from unittest.mock import patch
    E.initialize()
    sh=((5,37,359,(6,5,2)),(5,17,359,(6,5,2)),(11,17,167,(4,3,0)),
        (7,13,89,(4,3,0)),(5,11,41,(4,3,0)),(5,5,17,(4,1,0)))
    def abc(*args):
        with patch.object(m,'marked',src.maclaurin):return original.__wrapped__(*args)
    l,r=F(60),F(68)
    with patch.object(b,'abc',abc):
        prices=[tuple(b.rounded(z) for z in (m.upper(p),a,c)) for p,a,c in (abc(*u) for u in sh)]
        speed,gates,active,v=E.envelope(sh,prices,l,r,F('.3525'),359)
        assert tuple(active)==sh
        with patch.object(b,'choose_menu',lambda *args:(speed,gates,active,v)):
            o=b.ordinary(l,r,F('5.89'),F('.3525'),359,7)
        count=m.rank(359)-40
        theta=b.log(prod(main.small))+count*b.log(F(count)/m.upper(main.moment(359,1)-main.moment(179,1)))
        _,a,c=prices[0]
        assert all(a>=x[1] and c>=x[2] for x in prices)
        rf=(a*theta+c*m.rank(359))/2
        assert m.upper(rf)<abc(7,359,359,(5,))[2]
        o=[z+6*b.sigma*b.exp(-t/2)*rf/main.volume(359) for t,z in zip((l,r),o)]
        sw=(F('.169483038409'),F('.161153197053'))
        ends=[m.lower(z)-x-F('.000857828')-F('1e-12') for z,x in zip(o,sw)]
        assert m.lower(o[0])>m.upper(o[1]) and min(ends)>F('.00068996210')
        print('six windows',gates,'ordinary',*[main.as_text(z,False,12) for z in o],
              'net',*[main.as_text(I(z),False,12) for z in ends],flush=True)


if __name__=='__main__':
    import sys
    if '--six' in sys.argv:six()
    else:run('--root' in sys.argv,'--credit' in sys.argv)
