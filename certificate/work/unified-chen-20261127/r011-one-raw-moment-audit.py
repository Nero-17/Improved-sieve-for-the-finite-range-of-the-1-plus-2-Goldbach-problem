"""Count and first mass only, with an independent gate and endpoint replay."""
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from unittest.mock import patch

sieve632 = import_module("r011-switch-632-audit")
switch = sieve632.audit
low = import_module("r011-low-single-family-audit")
ordinary = low.common
check = low.review
center = import_module("r011-central-shared-family")
m,loc = ordinary.m,ordinary.loc
from bounds import I,as_text,exp,log,log_interval

table = {
    179:(0,0), 359:(31,12004069), 383:(35,13069594), 587:(66,19569626),
    641:(75,21037582), 661:(80,21803833), 941:(119,26686692),
    2213:(289,38230909), 2971:(388,42072492),
}
small = switch.small
B = switch.B
lo,hi = m.lower,m.upper


@cache
def raw(n,j):
    if n <= 179:
        return I(sum((Q(1,p**j) for p in small if p<=n),Q(0)))
    assert j in (0,1), (n,j)
    rank,first = table[n]
    if j == 0:
        return I(40+rank)
    return raw(179,1)+loc.bounds(Q(first,10**8),Q(first+2,10**8))


@cache
def moments(x,y):
    n = 0
    atom = square = I(0)
    for p in small:
        if x < p <= y:
            g = Q(1,p-1)
            n += 1
            atom += g
            square += g*g
    if y <= 179 or x==y:
        return n,atom,square
    for a,b in pairwise(sorted({max(x,179),y,*(p for p in table if x<p<y)})):
        count = table[b][0]-table[a][0]
        mass = raw(b,1)-raw(a,1)
        ab = Q(1,a+1)*Q(1,b)
        qmin = lo(mass)**2/count
        qmax = (Q(1,a+1)+Q(1,b))*hi(mass)-count*ab
        second = loc.bounds(qmin,qmax)
        fac = loc.bounds(Q(b,b-1),Q(a+1,a))
        n += count
        atom += mass+fac*second
        square += fac*fac*second
    return n,atom,square


@cache
def switch_block(a,b):
    assert a<b
    n = switch.count(b)-switch.count(a)
    h = switch.harmonic(b)-switch.harmonic(a)
    assert n.lo > 0 and h.lo>0
    ab = 1/(B(a+1)*b)
    lower = h*h/B(n.hi)
    upper = (1/B(a+1)+1/B(b))*h-B(n.lo)*ab
    return n,h,B(lower.lo,upper.hi)


@cache
def switch_volume(c):
    v = B(1)
    for p in small:
        if p<=c:
            v *= 1-1/B(p-1)
    if c>179:
        first = switch.harmonic(c)-switch.harmonic(179)
        second = sum((switch_block(a,b)[2] for a,b in switch.pieces(179,c)),B(0))
        v *= (-first-B("1.52")*second).exp()
    return v


def select(cap,l,r,beta,is_central,raw_price):
    """All pairwise half-line intersections, with the predecessor only in the low range."""
    shapes = check.independent_shapes(cap)
    points = {}
    for h,i,t,digits in shapes:
        P,A,C = raw_price(h,i,t,tuple(map(int,str(digits))))
        q = tuple(map(ordinary.d.both.rounded,(hi(P),A,C)))
        points[q] = (h,i,t,digits)
    keys = list(points)
    hull = low.lines(keys,l,r)
    zmin = Q(300,193)*cap*exp(-l/2)
    zmax = Q(300,193)*exp((beta-Q(1,2))*r)
    assert all(not (lo(zmin)<=x<=hi(zmin) or lo(zmax)<=x<=hi(zmax)) for x,_,_ in hull)
    ia = max(i for i,(x,_,_) in enumerate(hull) if x<lo(zmin))
    ib = max(i for i,(x,_,_) in enumerate(hull) if x<lo(zmax))
    order = [keys[idx] for _,_,idx in hull[max(0,ia-(0 if is_central else 1)):ib+1]]
    if is_central:
        result = order
    else:
        result = [(p,max(z[1] for z in order[i:]),max(z[2] for z in order[i:]))
                  for i,(p,_,_) in enumerate(order)]
    support = [points[k] for k in order]
    return result,support


def derive(l,r,cap,head,beta,is_central,points):
    sigma6 = Q(300,193)
    xar = Q(3,32)
    u = Q(31,96)
    w = log(cap)
    vtop = I(beta*r-(r-l)/2)
    spectrum = ordinary.physical_spectrum(m.marked,"1")
    def price(h,i,t,ds):
        if t<=2971:
            return ordinary.d.both.abc(h,i,t,ds)
        return ordinary.physical_mean(h,i,t,ds,center.c0.s.large_mass(t)),*spectrum(h,i,t,ds)
    menu,shapes = select(cap,l,r,beta,is_central,price)
    p0,a0,c0 = menu[0]
    pm,am,cm = menu[-1]
    assert all(p0<=p<=pm and a>=am and c>=cm for p,a,c in menu)
    offset = l/2-log(sigma6)
    bands = []
    for start,stop,index in low.lines(menu,l,r):
        xx = check.maxbox(w,log(start)+offset) if start else w
        yy = check.minbox(vtop,log(stop)+offset) if stop else vtop
        if yy.hi<=xx.lo:
            continue
        assert yy.lo>xx.hi
        bands.append((xx,yy,*menu[index]))
    assert bands[0][0]==w and bands[-1][1]==vtop
    assert all(a[1]==b[0] for a,b in pairwise(bands))
    root,_,star = price(head,cap,cap,(5,))
    rc = lambda t: Q(".12")*t*exp(-t/2)
    maximum = check.maxbox
    ex = check.exponential
    if is_central:
        main_gap = I("1.52")/(cap*w)
        end_err = rc(beta*l)
        theta = I(cap)-Q("1.95")*ex(w/2)
        V = I(".742")/w
    else:
        dat = m.scalar(2,cap)
        main_gap = Q(".002584")-m.scalar(71,cap)[4]-lo(Q(1,2)+dat[0]-dat[5]-log_interval(w)-Q(".261497213"))
        end_err = 2*exp(-beta*l/2)/(beta*l)
        if beta*r>Q("18.42"):
            end_err = maximum(end_err,rc(Q("18.42")))
        if cap==2971:
            end_err = rc(beta*l)
        theta = log(2)+2*loc.capped_refund(head,cap,Q(1),Q(0))
        V = loc.paper.volume(cap)
    g = lambda t: I(1)/t+w/(w-2)/(t*t)
    residue = maximum(I(0),2*I(star)-a0*theta-c0*(theta/w+I(cap)/(w*(w-2))))
    factor_count = m.rank(head)+5
    logbound = ordinary.d.grid.b_log_head(head)+5*w
    for h,i,t,digits in shapes:
        for j,d in enumerate(map(int,str(digits))):
            if t<=2971 and j>m.rank(t)-m.rank(i):
                continue
            dd = min(d,m.rank(i)-m.rank(h))
            factor_count = max(factor_count,1+m.rank(h)+j+dd)
            logbound = maximum(logbound,ordinary.d.grid.b_log_head(h)+dd*log(i)+j*log(t)+beta*r)
    assert factor_count<=16 and hi(logbound)<(100 if is_central else 128)
    if is_central:
        kappa = I(2)/(ex(w/2)*w)
        Vlower = I(".74100596")*ex(-kappa)/w
        ramp_start = u*r-(r-l)/2
        assert I(ramp_start).lo>w.hi
        active_on_ramp = min([pm]+[p for _,top,p,_,_ in bands if hi(top)>=ramp_start])
        refund = active_on_ramp*(1-u*log(beta/u)/(beta-u))-p0*(rc(beta*l)+rc(u*l))
        width = (beta-u)*l
        refund += check.times_exp(sigma6*(I(am)+I(cm)/(beta*r))*(1-(1-exp(-width))/width),(beta-Q(1,2))*r)
        pole = Q(3,5)*(1+(pm*(log_interval(I(beta*r)/w)+main_gap+end_err)
                         +p0*(maximum(I(0),log_interval(I(xar*r)/w))+kappa+main_gap))/(2*Vlower))
        square = (Q(9,64)*main_gap+12*exp(Q("-.3")*l)+Q(".22")*exp(Q("-.2")*l)
                 +I(3*l)/(4*(exp(u*l)-1)))/Vlower+I("1e-8")
        assert square.hi<I(".00007").lo and pole.hi<I(2).lo
    else:
        pole = Q(3,5)*(1+pm*(log_interval(I(beta*r)/w)+main_gap+end_err)/(2*V))
        assert pole.hi<I(2).lo
    values = []
    for L in points:
        delta = (L-l)/2
        cost = p0*(log_interval(I(beta*L)/w)+main_gap+end_err)
        for a,b,p,A,C in bands:
            A1,A2 = ex(a),ex(b)
            wd = b-a
            left = (A2-(wd+1)*A1)/wd
            right = ((wd-1)*A2+A1)/wd
            assert min(left.lo,right.lo)>0
            cost += I(p-p0)/(1-I(1)/A1)*log_interval((b+delta)/(a+delta))
            cost += check.times_exp(sigma6*((A-am)*(A2-A1)+(C-cm)*(left/(a+delta)+right/(b+delta))),-l/2)
        cost += check.times_exp(sigma6*cap*(a0-am+(c0-cm)*g(w+delta)),-l/2)
        cost += check.times_exp(sigma6*(am+cm*g(I(beta*L))),(beta-Q(1,2))*L)
        cost += I(pm-p0)/(1-ex(-vtop))*log_interval(I(beta*L)/(vtop+delta))
        cost += check.times_exp(sigma6*residue,-L/2)
        amount = (root-cost/2)/V-12*exp(-L/2)
        assert amount.lo>0
        if is_central:
            extra = p0*(maximum(I(0),log_interval(I(xar*L)/w))+kappa+main_gap)
            extra += check.times_exp(sigma6*(a0+c0*(1/(xar*L)+Q(3,2)/(xar*L)**2)),(xar-Q(1,2))*L)
            amount = ((amount-I(".000070000001"))*V+(refund-extra)/2)*(xar*L)/Q(".742")
        values.append(lo(amount))
    return values,len(shapes),len(bands)


def split_audit():
    all_low = []
    for j,row in enumerate(switch.rows):
        l,r,z,b = map(Q,row[:4])
        cap = row[4]
        heads = ((7,),(7,),(7,),(17,),(23,),(13,23))[j]
        values = []
        for h in heads:
            endpoints = (l,r) if cap!=2971 else (l,Q(85),r)
            vals,n,bands = derive(l,r,cap,h,b,False,endpoints)
            print("ordinary",l,h,*[float(v) for v in vals],n,bands,flush=True)
            values.append(vals)
        if j<5:
            all_low.append(values[0])
        else:
            a,z = values[0][0],values[1][-1]
            assert min(values[0][1],values[1][1])>Q(".2015")
            assert values[1][1]>z
            all_low.extend(((a,Q(".2015")),(z,z)))
    ends = tuple(map(Q,("90","94","98.5","102","105","108")))
    central_nets = []
    for l,r in pairwise(ends):
        raw_cap = exp(Q(3,32)*(l+Q(5,12)*(r-l)))
        cap = lo(raw_cap).__floor__()
        assert cap==hi(raw_cap).__floor__()
        val,shapes,bands = derive(l,r,cap,23 if l<98 else 29,Q(65,192),True,(l,r))
        frozen = (Q(".2089453831"),Q(".2039548907")) if l<105 else (Q(".2014851661"),Q(".2010825331"))
        domain = (90,105) if l<105 else (105,108)
        fee = [frozen[0]+(frozen[1]-frozen[0])*(x-domain[0])/(domain[1]-domain[0]) for x in (l,r)]
        net = min(x-y for x,y in zip(val,fee))
        central_nets.append(net)
        print("central",l,r,cap,*[float(v) for v in val],float(net),shapes,bands,flush=True)
    assert min(central_nets)>Q(".00005715")
    return all_low


if __name__=="__main__":
    # No stored square can be accessed, even via hidden helper functions.
    poisoned = {k:(n,a,None) for k,(n,a) in table.items() if k>179}
    assert not any(f.cache_info().currsize for f in (ordinary.small_products,loc.volume,loc.scalar,switch.coeff,switch.shifted))
    with ExitStack() as stack:
        stack.enter_context(patch.object(loc.paper,"paper_moments",poisoned))
        stack.enter_context(patch.object(loc.paper,"paper_prefix",raw))
        stack.enter_context(patch.object(loc,"moments",moments))
        stack.enter_context(patch.object(switch,"paper",table))
        stack.enter_context(patch.object(switch,"block",switch_block))
        stack.enter_context(patch.object(switch,"volume",switch_volume))
        stack.enter_context(ordinary.pricing(kind="compact",marks="tanall"))
        stack.enter_context(patch.object(center.c0.s,"rank_bounds",
                                lambda t:center.review.alternative_rank(t,"dusart","prefix")))
        lower = split_audit()
        thresholds = (".00216866",".00533528",".00094191",".00750970",".00080645",".00153948",".00146")
        supports = ((13,179),(22,661),(45,2213),(83,2971),(118,8000),(179,32768),(359,65536))
        for j,(running,(m0,t),(a,b)) in enumerate(zip(thresholds,supports,lower)):
            idx = min(j,5)
            data = switch.rows[idx]
            l,r = map(Q,data[:2]) if j<5 else (Q(80),Q(85)) if j==5 else (Q(85),Q(90))
            charge = (B(9)/64*switch.arithmetic.smaller(B(".00208"),B("1.52")/(B(data[2]).exp()*B(data[2])))
                      +12*(-3*switch.rational(l)/10).exp()+B(".22")*(-switch.rational(l)/5).exp())/switch_volume(data[4])
            assert charge.hi<B(data[7]).lo
            net = sieve632.run(idx,l,r,m0,t,B(switch.rational(a).lo),B(switch.rational(b).lo),True)
            assert net>B(running).hi
