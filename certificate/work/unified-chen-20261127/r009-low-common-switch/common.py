"""Test common physical switched sieves with the printed eighteen reciprocal prefixes."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
low = import_module('r009-low-two-moments')
raw_table = import_module('r009-ordinary-log-product')
one, I, m, log, logi = low.one, low.I, low.m, low.log, low.logi
base, kernel = one.base, one.base.outer.kernel
unit, zero = m.unit, m.zero
lo, hi = m.lower, m.upper
small = tuple(low.small)
first = Q('42.83')
rows = {
    first:(52,'4.45','.35',83,'.190159832622','.191429293458','.002249586'),
    52:(60,'5.19','.35',179,'.179066836828','.183884429562','.001766029'),
    60:(68,'5.89','.3525',359,'.171950422185','.173150511398','.000857828'),
    68:(73,'6.5','.3525',661,'.168852574127','.171716727891','.000461775'),
    73:(80,'6.85','.3475',941,'.179610159440','.181447396030','.000324532'),
}


@cache
def raw(c, degree):
    return raw_table.paper_prefix(c, degree)


@cache
def volume(c):
    return low.volume(c)


@cache
def finite(a, b):
    """Directed bounds for mass, square, collision, and two positive factors."""
    if a==b:
        return (I(0),I(0),I(0),([unit,zero,zero],[unit,zero,zero]))
    assert a<b<=2971
    g = sum((Q(1,p-1) for p in small if a<p<=b),Q(0))
    sg = sum((Q(1,(p-1)**2) for p in small if a<p<=b),Q(0))
    coll = sum((Q(1,p*(p-1)) for p in small if a<p<=b),Q(0))
    jets = [list(exact_marks(a,min(b,179),2,j)) for j in (0,1)]
    if b<=179:
        return I(g),I(sg),I(coll),jets
    left=max(a,179)
    # The single cut at 661 is already a physical endpoint of the ordinary sieve.
    cuts=(left,661,b) if left<661<b else (left,b)
    for l,r in zip(cuts,cuts[1:]):
        n=int(lo(raw(r,0)-raw(l,0)))
        s,t=(raw(r,k)-raw(l,k) for k in (1,2))
        shift=one.box(1+Q(1,r-1),1+Q(1,l))
        g+=s+shift*t
        sg+=shift*shift*t
        coll+=(1+Q(1,l))*t
        A=l+1
        h=1-Q(A,r)
        if n<=1:
            theta=n*log(r)
        else:
            theta=n*log(A)+n-A*s+(log(Q(r,A))-h)/(h*h)*(n-2*A*s+A*A*t)
        for j in (0,1):
            jets[j]=one.multiply(jets[j],low.positive(l,r,n,n,theta,s,None,2,j),2)
    return I(g),I(sg),I(coll),jets


@cache
def exact_marks(a,b,degree,weighted):
    v=[unit]+[zero]*degree
    for p in small:
        if a<p<=b:
            atom=m.small_jet(p,weighted)
            for j in range(degree,0,-1):
                v[j]=m.add(v[j],m.times(v[j-1],atom))
    return tuple(v)


@cache
def head_jet(h,weighted):
    res=unit
    for p in small:
        if p<=h:
            res=m.times(res,m.add(unit,m.small_jet(p,weighted,True)))
    return res


@cache
def published(t):
    return one.paper.count_limits(t)


def abel_moments(c,t,dc,order=4):
    """A shared logarithmic polynomial enclosure for both remote reciprocal sums."""
    x,y=log(c),log(t)
    step=log(Q(t,c))
    endpoint=I(2)/(m.root(t)*y)
    first=logi(y/x)-dc+one.box(0,hi(endpoint))
    moment=I(Q(t,c)-1)
    area=moment/y
    power,denominator=I(1),y
    for k in range(1,order):
        power*=step
        denominator*=y
        moment=Q(t,c)*power-k*moment
        area+=moment/denominator
    area/=t
    remainder=(Q(1,c)-Q(1,t))*prod([step/y]*order)/x
    tail=I(4)/(3*c*m.root(c)*x)*(1-Q(c,t)*m.root(Q(c,t)))
    return first,one.box(lo(area-dc/c),hi(area+remainder-dc/c+endpoint/t+tail))


remote_harmonic=None


@cache
def remote(c,t):
    """Remote piece, with the R009 harmonic bounds and the log secant."""
    dc=Q(1,2)+raw(c,1)-logi(log(c))-one.B1
    x,y=log(c),log(t)
    w=Q(1,c)-Q(1,t)
    harm=logi(y/x)-dc+one.box(0,hi(I(2)/(m.root(t)*y)))
    sqlo=w*(I(1)/x+I(1)/y)/2-dc/c
    sqhi=I(w)/log(Q(2*c*t,c+t))+I(2)/(t*m.root(t)*y)-dc/c+I(4)/(3*c*m.root(c)*x)
    sq=one.box(lo(sqlo),hi(sqhi))
    if remote_harmonic is not None:
        harm,sq=remote_harmonic(c,t,dc)
    nlo,nhi=(k-int(lo(raw(c,0)))-1 for k in published(t))
    assert nlo>0
    theta=nhi*y+(x-y)*(harm.lower()-Q(nhi,t))/w
    g=one.box(lo(harm+sq),hi(harm+sq*(1+Q(1,c))))
    sg=sq*one.box((1+Q(1,t-1))**2,(1+Q(1,c))**2)
    jets=[low.positive(c,t,nlo,nhi,theta,harm,None,2,j) for j in (0,1)]
    return g,sg,sq*(1+Q(1,c)),jets


@cache
def tail_data(a,t):
    if t<=2971:
        return finite(a,t)
    g,gs,coll,jets=finite(a,2971)
    d,ds,cc,mark=remote(2971,t)
    return g+d,gs+ds,coll+cc,[one.multiply(js,ms,2) for js,ms in zip(jets,mark)]


@cache
def scalar(l,left=None,right=None):
    """Principal and six spectral coefficients, with one collision multiplier."""
    r,Z,beta,c,oa,ob,charge=rows[l]
    left,right=Q(l if left is None else left),Q(r if right is None else right)
    Z,beta=Q(Z),Q(beta)
    v=lo(volume(c))
    gap=lo(Q(1,2)+raw(c,1)-log(Z)-Q('.26157'))
    joint=kernel['pair_error'](left,right,beta*left,beta*right,Z,gap)
    qmass=log(((1-2*beta)*right+Q('.2'))/Z)+kernel['rho']((1-2*beta)*left+Q('.2'))-gap
    t=(1-2*beta-Z/right)/beta
    collision=(log(1+t)/(1+t/2)/(4*beta)+joint/qmass)/v
    principal=[]
    coefficients=[]
    original_mom,original_v=kernel.get('log_moments'),kernel.get('survival')
    kernel['survival']=lambda p:Q(1)
    try:
        for L in (left,right):
            radial=base.first.radial.integral(L,beta,Z,gap)
            principal.append((I(Q(radial.hi))+joint)/v)
            weights=[]
            for j in range(6):
                test=tuple(tuple(I(int(3*k+i==j)) for i in range(3)) for k in range(2))
                kernel['log_moments']=lambda p:test
                weights.append(kernel['spectral'](13,beta,Z/right,base=left,threshold=L,exact_volume=v)[0])
            coefficients.append(tuple(weights))
    finally:
        for key,value in (('log_moments',original_mom),('survival',original_v)):
            if value is None:
                kernel.pop(key,None)
            else:
                kernel[key]=value
    return principal,coefficients,collision


@cache
def physical(h,mid,t,double=None):
    """Exact head, four inner terms, and two outer marks with total degree <=4."""
    double=mid if double is None else double
    assert h<=double<=mid<=179 and mid<=t
    inn=low.inner(h,mid)
    alt=[sum(((-1)**k*inn[k] for k in range(j+1)),I(0)) for j in range(5)]
    g,sg,_,outer=tail_data(mid,t)
    short=low.inner(h,double)
    pair=short[0]-short[1]+short[2]
    if (alt[3]-hi(g)*pair).lo<=0 or (inn[1]+g).hi>=I(2).lo:
        raise ValueError("monotonicity")
    total=lo(g)
    vh=prod(Q(p-2,p-1) for p in small if p<=h)
    principal=vh*(alt[4]-total*alt[3]+(total*total-lo(sg))*pair/2)
    marks=[]
    for w in (0,1):
        internal=exact_marks(h,mid,4,w)
        v=zero
        for j in range(3):
            allowed=exact_marks(h,double,2,w) if j==2 else internal[:5-j]
            for atom in allowed:
                v=m.add(v,m.times(atom,outer[w][j]))
        v=m.times(head_jet(h,w),v)
        marks.extend(vh*x for x in (v[0]-1,v[1],v[2]))
    return principal,marks


@cache
def trunc(h,c,k,weighted):
    result=zero
    for z in exact_marks(h,c,k,weighted):
        result=m.add(result,z)
    return result


@cache
def alpha(h,c,k):
    return sum(((-1)**j*a for j,a in enumerate(low.inner(h,c)[:k+1])),I(0))


@cache
def physical_pair(h,mid,t,cut,ds):
    assert h<=ds[2]<=ds[1]<=ds[0]<=mid<cut<t and cut<=2971
    gx,sx,_,mx=finite(mid,cut)
    gy,sy,_,my=tail_data(cut,t)
    if (low.inner(h,mid)[1]+gx+gy).hi>=I(2).lo:
        raise ValueError("mass")
    vh=prod(Q(p-2,p-1) for p in small if p<=h)
    assert alpha(h,mid,3).lo>0 and all(alpha(h,d,2).lo>0 for d in ds)
    outer=(I((hi(gx)**2-lo(sx))/2),I(hi(gx)*hi(gy)),I((hi(gy)**2-lo(sy))/2))
    base=alpha(h,mid,4)-alpha(h,mid,3)*lo(gx+gy)
    principal=vh*(base+sum((alpha(h,d,2)*g for d,g in zip(ds,outer)),I(0)))
    marks=[]
    for w in (0,1):
        jx,jy=mx[w],my[w]
        z=trunc(h,mid,4,w)
        z=m.add(z,m.times(trunc(h,mid,3,w),m.add(jx[1],jy[1])))
        for dd,op in zip(ds,(jx[2],m.times(jx[1],jy[1]),jy[2])):
            z=m.add(z,m.times(trunc(h,dd,2,w),op))
        v=m.times(head_jet(h,w),z)
        marks.extend(vh*s for s in (v[0]-1,v[1],v[2]))
    return principal,marks


@cache
def root_six(h,stop):
    assert stop<=179
    e=[I(1)]+[I(0)]*6
    vh=prod(Q(p-2,p-1) for p in small if p<=h)
    for p in small:
        if h<p<=stop:
            for j in range(6,0,-1):
                e[j]+=e[j-1]/(p-1)
    jets=[]
    for w in (0,1):
        ew=exact_marks(h,stop,6,w)
        jets.extend(vh*x for x in m.times(head_jet(h,w),m.add(ew[5],ew[6])))
    return vh*(e[6]-e[5]),jets


def price(l,h,mid,t,left=None,right=None,double=None,six=False):
    l=Q(l)
    r,Z,beta,c,oa,ob,charge=rows[l]
    left,right=Q(l if left is None else left),Q(r if right is None else right)
    assert c<=t<lo(base.exp(Q('.158')*left)) and mid<=c
    if isinstance(double,tuple):
        cut,ds=double
        p,z=physical_pair(h,mid,t,cut,ds)
    else:
        p,z=physical(h,mid,t,double)
    if six:
        correction,jets=root_six(h,mid)
        p+=correction
        z=[a+b for a,b in zip(z,jets)]
    main,spectral,penalty=scalar(l,left,right)
    collision=penalty*hi(tail_data(c,t)[2])
    ordinary=[Q(oa)+(Q(ob)-Q(oa))*(x-l)/(r-l) for x in (left,right)]
    total=[]
    values=[]
    for q,k in zip(main,spectral):
        cost=p*q
        assert hi(cost*base.exp(right/(Q(Z)*(c-1))))<Q(1,2)
        fee=sum((x*y for x,y in zip(k,z)),I(0))
        values.append(tuple(map(hi,(cost,fee,collision))))
        total.append(cost+fee+collision)
    net=base.outer.mixed(left,right,ordinary,total,Q(charge))
    return net,tuple(values)


