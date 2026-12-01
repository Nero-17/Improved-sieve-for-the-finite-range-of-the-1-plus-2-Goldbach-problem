"""Use the largest accepted Rosser prime in the existing conductor estimates."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module

old = import_module("r007-switch")
main_bounds = import_module("r007-cut")
cube = import_module("r006-cube")
four = import_module("r006-four")
outer = old.outer
cached_caps = cache(outer.caps)
q, eu, rt, disp = old.q, old.eu, old.rt, old.disp


def frozen_geometry(L, end, a, b, caps):
    eta = q(".0125")
    alpha, beta = a-eta/L, b-eta/L
    first, last = (1+alpha)/2, 1-beta
    collision=(1+beta)/2
    cuts={first,last}|{1-h for h in caps if first<1-h<last}
    if first<collision<last:
        cuts.add(collision)
    points=sorted(cuts)
    err_q = q(".24")*L*alpha*eu(-L*alpha/2)
    err_r = q(".24")*L*beta*eu(-L*beta/2)
    total = Q(0)
    for l,u in zip(points,points[1:]):
        area = old.log_measure(l,u,alpha)
        one_log = old.lu((1-l)/(1-u))
        def pair(j):
            return ((area+err_q*one_log)/(j*L-1/beta)
                    +err_r*(old.lu((2*u-1)/alpha)+err_q)*(u-l))
        def one(k):
            rate = k*end-1/beta
            a0 = old.lower(old.exp(-rate*(1-u-beta)))
            a1 = eu(-rate*(1-l-beta))
            credit = max(Q(0),a0-a1)/(rate*(1-l))
            return (one_log-credit)/(k*L-1/beta)+err_r*(u-l)
        weight=L*(rt(pair(3)*one(5))+rt(pair(5)*one(3)))/4
        # Two orderings of qr are possible only in this final slice.
        if l>=collision:
            weight*=rt(2)
        cap = next(val for h,val in sorted(caps.items()) if h>=1-l)
        total+=cap*weight
    return total


def low_head_ratio(L, smooth_L, a):
    # Preserve the D^{-1/2} in the provisional full-modulus conductor cutoff.
    # Only the wheel's additive errors need to discard this gain.
    F = q('.8')*old.lower(old.exp((1-a)*L/4))
    head = max(sum(w*rt(Q(1,d)) for d,w in cube.head_mix(mask)) for mask in range(8))
    small = import_module('r006-small')
    total_labels = small.old.blk-2
    coarse = q('.065')*smooth_L*(total_labels*(Q(16,77)+40000/F)+Q(48,210)+9/F)
    full_product = q('1.78108')*q('.158')*smooth_L*(1+cube.rho(q('.158')*smooth_L))
    log251 = old.lower(old.log(251))
    product251 = q('.56147')*(1+cube.rho(log251))/log251
    small_rate = (Q(16,77)*head+8*251/F)*Q(16,77)
    wheel19 = Q(16,77)*Q(12,13)*Q(16,17)*Q(18,19)
    large_rate = min(Q(16,77)*head+40000/F,wheel19*head+320000/F)*product251
    # There are fifty primes between 11 and 251 inclusive. Distinct odd
    # integers p_i >= 11+2i give sum(1/sqrt(p_i)) < 7.43 by one integral.
    assert rt(Q(1,11))+rt(Q(109))-cube.rl(11)<q('7.43')
    assert small_rate>=large_rate and total_labels>36
    sharp = full_product*(total_labels*large_rate+36*(small_rate-large_rate))
    sharp += q('.065')*smooth_L*(Q(48,210)*head+9/F)
    return min(Q(1),sharp/coarse)


def effective_caps(L, level, a, b, intermediate=None, end=None):
    scale, product, volume = q(".99976182"), q(".74098774"), q(".74048097")
    if L<120:
        B = main_bounds.Bound
        lo = B(L.numerator)/L.denominator
        alpha = B(a.numerator)/a.denominator
        s_error = main_bounds.published_bounds(B(".158")*lo)[0]
        a_error = main_bounds.published_bounds(alpha*lo)[0]
        scale = Q((1-s_error-B(".000221635")).lo)
        product = Q((B(".741")*(1-s_error)).lo)
        volume = Q((B(".741")*(1-a_error)).lo)
        assert scale>q(".996") and product>q(".7397")
    physical = level/scale
    smooth_L = physical*L/(3*q(".158"))
    high = (1-b)/2
    assert 80<=smooth_L<=L and q(".3475")*smooth_L<=high*L
    # The old auxiliary prime-density formulas only use .158 times their
    # argument and the capacity theta times that argument. Keep the latter.
    base, _, rows, _ = cached_caps(smooth_L, physical*L/smooth_L, scale,
                                  moving=True, full_g=True, balanced=True,
                                  smooth=True, label_product=product)
    factor = rt(Q(2,3))
    tail = base-sum(min(2*m,factor*al) for m,al,iv,d0 in rows)
    assert tail>=0

    def envelope(h):
        z = eu((h-physical)*L)/2
        coeff = {}
        for D in (1,3,5,7,15,21,35,105):
            coeff[D] = tail+sum(min(2*m,factor*al+
                                  min(2*m,rt(8*d0)*z*iv/D,rt(8*d0*z*iv*m/D)))
                                for m,al,iv,d0 in rows)
        return max(sum(w*coeff[d] for d,w in cube.head_mix(mask)) for mask in range(8))

    top=max(q('.45375'),(1-a)/2)+q('.0125')/L
    caps = {h:envelope(h) for h in (q(".4"),q(".42"),q(".435"),q(".445"),top)}
    if end is None:
        geom, fee, _ = old.half_triangle(L,a,b,physical,volume,caps)
    else:
        assert a+3*b>1 and a-q('.0125')/L<=1-2*(b-q('.0125')/L)
        geom=frozen_geometry(L,end,a,b,dict.fromkeys(caps,Q(1)))
        base_norm = 6*a/volume*q("2.5")*L**2*(1+1/L)
        fee=frozen_geometry(L,end,a,b,caps)*base_norm*eu((physical-Q(1,2))*L)
    mellin_cut = intermediate if intermediate is not None else high
    low, middle = old.mellin(L,a,b,level,mellin_cut)
    low *= smooth_L/L*low_head_ratio(L,smooth_L,a)
    # Four.mass uses only the cutoff, level and prime-product endpoint.
    middle *= four.mass(smooth_L,level*L/smooth_L,mellin_cut*L/smooth_L)/four.mass(L,level,mellin_cut)
    strip = Q(0)
    if intermediate is not None:
        r = q(".72")
        eta = q(".0125")
        assert eu(((1-a)/2-2*intermediate)*L+eta/2)<r*r
        # Both columns are supported on odd integers in a fixed mod-Dg class.
        first = (1+a-eta/L)/2
        last = 1-b+eta/L
        points = sorted({first,last,2*intermediate,(2*intermediate+last)/2,
                         *[1-h for h in caps if first<1-h<last]})
        assert points[0]==first and points[-1]==last
        widths = {1-l:rt(1+eu((u-2*intermediate)*L)/(4*r*r))
                  for l,u in zip(points,points[1:])}
        weighted_geom=frozen_geometry(L,L if end is None else end,a,b,widths)
        cap = four.mass(smooth_L,level*L/smooth_L,high*L/smooth_L)
        norm = 6*a/volume*q("2.5")*L**2*(1+1/L)
        strip = four.util.up(four.util.old.exp_times(2*weighted_geom*norm*cap,-L/2))
    return geom,low,middle,strip,fee,low+middle+strip+fee


def uniform_total(level, left=120, right=140, cut=".31", details=False):
    start, end, intermediate = map(q,(left,right,cut))
    a,b = Q(3,32),Q(65,192)
    _,low,middle,strip,high,_ = effective_caps(start,level,a,b,intermediate,end)
    theta = level/q(".996")
    top = max(level/q(".996"),q(".45375")+q(".0125")/start)
    rates = [Q(1,2)-(1-a)/4-6/start, Q(1,2)-theta-3/start,
             Q(1,2)-theta-(1-b+q(".0125")/start-2*intermediate)/2-2/start,
             Q(1,2)-top-Q(7,2)/start]
    assert min(rates)>0
    # For fixed left endpoint the main bound has the form A-B/L.
    main = main_bounds.main_bound
    theta_main = main_bounds.Bound(level.numerator)/level.denominator
    at_left = main(left,left,theta_main,".0125")[-1]
    at_right = main(left,right,theta_main,".0125")[-1]
    # The tangent at the left endpoint is an upper bound on the full interval.
    tangent_right = at_left+(at_right-at_left)*int(end)/int(start)
    to_q = lambda v: Q(v.hi)
    left = to_q(at_left)+low+middle+strip+high
    right = to_q(tangent_right)+sum(v*eu(-r*(end-start))
                                     for r,v in zip(rates,[low,middle,strip,high]))
    if details:
        return [to_q(at_left),low,middle,strip,high,left,to_q(tangent_right),right]
    return [left,right,max(left,right)]


if __name__ == "__main__":
    for level in map(q,(".399",".44",".45")):
        for end, cut in ((None,None),(None,q(".31")),(q(140),q(".31"))):
            values = effective_caps(q(120),level,Q(3,32),Q(65,192),cut,end)
            print(level,end,cut,*map(disp,values),flush=True)
        print("uniform",level,*map(disp,uniform_total(level)),flush=True)
