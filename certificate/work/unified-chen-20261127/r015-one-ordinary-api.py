"""Directed early R015 ordinary and switched APIs; all endpoints are closed."""
from fractions import Fraction
from functools import cache
from importlib import import_module
from pathlib import Path
import json

from decimal import Decimal


def rational(x):return Fraction(str(x))


@cache
def ordinary(left,right,bins=96):
    """Ordinary budget before its positive missing-outer-prime refund."""
    l,r=rational(left),rational(right)
    if not rational('42.83')<=l<=r<=65:
        raise ValueError('The early ordinary API accepts 42.83 <= left <= right <= 65.')
    if l<50<r:
        return min(ordinary(l,50,bins),ordinary(50,r,bins))
    if r<=50:
        mod=import_module('r015-one-ordinary-positive')
        return mod.ref.box(l,r,bins,alternate=mod.ordinary)[0].lo
    # The high ledger keeps exactly the original 1.46 radius and its ramp.
    mod=import_module('r015-one-square-band-budget')
    sp,_=mod.band.price(l,r)
    return mod.price(l,r,Fraction('1.46'),sp)[-1].lo


@cache
def switched(left,right):
    """Original high long-prime ramp at the single rational moving radius."""
    l,r=rational(left),rational(right)
    spectra=import_module('r015-one-switch-large')
    ramp=import_module('r015-one-ramp')
    lo,hi,s=spectra.rational_radius(l,r)
    p=ramp.price(l,r,lo,hi)
    return (p.principal+sum((x*y for x,y in zip(s.base,p.spectral_factors)),ramp.B(0))).hi


def verify(record):
    data=json.loads(Path(record).read_text(encoding='utf-8'))
    last=rational(data['range'][0])
    for row in data['rows']:
        l,r=rational(row['left']),rational(row['right'])
        assert l==last and r>l
        price=ordinary(l,r,data['bins'])
        print(l,r,price,flush=True)
        assert price>Decimal(row['ordinary_lower'])
        last=r
    assert last==rational(data['range'][1])


if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('left',nargs='?')
    p.add_argument('right',nargs='?')
    p.add_argument('--bins',type=int,default=96)
    p.add_argument('--switched', action='store_true')
    p.add_argument('--verify')
    args=p.parse_args()
    if args.verify:
        verify(args.verify)
    else:
        value=ordinary(args.left,args.right,args.bins)
        print('ordinary lower before missing-prime refund:',value,flush=True)
        if args.switched:
            charge=switched(args.left,args.right)
            print('switched upper after matching refund:',charge,'net:',value-charge,flush=True)
