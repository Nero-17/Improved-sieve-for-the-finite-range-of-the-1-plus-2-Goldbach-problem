"""Direct R014 ordinary bounds on closed rational subintervals of [65,90]."""
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from functools import lru_cache
from importlib import import_module
from math import ceil, floor
from pathlib import Path
import json
import sys
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'unified-chen-20261127'))
square=import_module('r015-one-square-tight')
middle=square.main_dp
B,I=square.B,square.Q


def as_fraction(x): return F(str(x))


def gross_secant_saving(l,h,cells):
    """Reviewed fixed-support chord from nov30-bottleneck.py, on this box."""
    _,vh,(slots,records),_,_=square.ledger_data(l,h)
    from bisect import bisect_right
    total=B(0)
    for start,end in ((square.d,square.c),(square.c,square.b)):
        for j in range(cells):
            u=start+(end-start)*j/cells
            v=start+(end-start)*(j+1)/cells
            ru,rv=square.real_radius(l,u),square.real_radius(l,v)
            s,n,*_=records[bisect_right(slots,square.ar.integer(rv))-1]
            left=B(3)/(16*vh*(s-n/ru))
            right=B(3)/(16*vh*(s-n/rv))
            integral,_=square.ramp_integral(u,v)
            mean=F(1) if v<=square.c else (square.b-(u+v)/2)/(square.b-square.c)
            mass=(I(v)*integral-I((v-u)*mean))/I(v-u)
            assert mass.lo>0 and right.lo>left.hi
            total+=(right-left)*mass
    return total


def terminal_cost(l,h):
    """Two terminal charges of wide.price(), with no auxiliary level evaluation."""
    L=I(l)
    _,twice,*_=square.ep.harmonic(l)
    volume=square.sq.data(h)[-1]
    a,c,b=map(I,(square.a,square.c,square.b))
    radius=square.real_radius(h,square.d)
    squares=(B(9)/64*twice+12*(-3*L/10).exp()+B('.22')*(-L/5).exp())/volume
    restore=36*L/volume*((-L/2).exp()+(-3*L/4).exp()+(L+1)*(-L).exp()
                            +B('1.5')*(-c*L).exp()/(c*L))
    restore+=B('1.5')*L/volume*((b-1)*L).exp()*(radius+2)
    return squares+(1+1/(2*a))*restore


def _direct(l,h,grid,windows,strata,cells):
    assert square.real_radius(h,square.d).hi<I(square.d*l).exp().lo
    assert (15*square.beta*square.beta/I(l)).hi<1
    assert I(square.a*h).exp().hi<7000   # prime table in sq.data()
    # The finite-level 10^8 crossing is paid in middle.main and in the
    # piecewise harmonic_width of the high-square ledger, independently.
    high=square.high_price(l,h,cells)[0]-gross_secant_saving(l,h,cells)
    root,low=middle.main(l,h,grid,windows,strata)
    spectrum=square.wide.band.price(l,h,4)[0]
    # Each of these estimates bounds the same nonnegative conductor fee.
    # If the optional enclosing box fails, the actual-box bound still suffices.
    spectrum_source='actual box'
    try:
        enclosing=middle.conductor_charge(floor(l),ceil(h),True)
    except (AssertionError, ValueError, ArithmeticError):
        pass
    else:
        if enclosing.hi < spectrum.hi:
            spectrum=B(enclosing.hi)
            spectrum_source='enclosing integer box'
    terminal=terminal_cost(l,h)
    return root-low-high-spectrum-terminal,{
        'high_square_upper':str(high.hi),'root_less_low_lower':str((root-low).lo),
        'conductor_upper':str(spectrum.hi),'conductor_source':spectrum_source,
        'terminal_upper':str(terminal.hi)}


def lower(x):
    with localcontext() as ctx:
        ctx.rounding=ROUND_FLOOR
        return str(x.quantize(Decimal('0.000000000001')))


@lru_cache(maxsize=256)
def _price(l,h,grid,windows,strata,cells):
    if not 65<=l<=h<=90: raise ValueError('expected 65 <= left <= right <= 90')
    if min(grid,windows,strata,cells)<1: raise ValueError('grid sizes must be positive')
    try:
        value,extra=_direct(l,h,grid,windows,strata,cells)
        method='actual-box high square and secant'
    except (AssertionError,ValueError,ArithmeticError) as exc:
        tb=traceback.extract_tb(exc.__traceback__)[-1]
        value=middle.certified_subbox(l,h,grid=grid,windows=windows,classes=strata,cell_spectrum=True)
        method='original middle.certified_subbox fallback'
        extra={'failed_check':f'{Path(tb.filename).name}:{tb.lineno}: {type(exc).__name__}: {exc}',
               'fallback_interior_boundaries':[str(n) for n in range(floor(l)+1,ceil(h)) if l<n<h]}
    return {'left':str(l),'right':str(h),'method':method,'ordinary_lower':lower(value.lo),**extra}


def price(left,right,grid=128,windows=80,strata=4,cells=24):
    """Return directed ordinary price and method. The missing-prime refund is additional."""
    return dict(_price(as_fraction(left),as_fraction(right),grid,windows,strata,cells))


def ordinary(left,right,**settings):
    """Decimal lower bound, rounded down at 12 decimal places."""
    return Decimal(price(left,right,**settings)['ordinary_lower'])


if __name__=='__main__':
    for arg in sys.argv[1:]:
        print(json.dumps(price(*arg.split(','))),flush=True)
