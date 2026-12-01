"""Four central low rows with small and large switched columns fed from one prefix table."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import prod

paper = import_module('r009-low-published-counts')
base, m, I = paper.source, paper.source.m, paper.I
log, logi, Interval = base.log, base.log_interval, base.Interval
B1 = Interval(I('.261497210').lo, I('.261497213').hi)
small = base.local_odds(71)
printed = {
    83:(22,'.0389045','.0005059','73.97'),
    109:(28,'.0991819','.0011144','101.64'),
    179:(40,'.1818012','.0016938','161.58'),
    359:(71,'.3023280','.0021820','334.37'),
    661:(120,'.4005284','.0023852','639.68'),
    941:(159,'.4494188','.0024471','900.50'),
}
one_jet, zero_jet = m.unit, m.zero
rows = import_module('r009-low-smooth-count').rows


def box(lo,hi):
    return Interval(I(lo).lo,I(hi).hi)


def upper(a):
    return m.upper(a)


def lower(a):
    return m.lower(a)


@cache
def count(c):
    if c<=71: return sum(p<=c for p in small)
    if c==113: return count(109)+1
    return printed[c][0]


@cache
def prefix(c,k):
    if c<=71:
        return sum((log(p) for p in small if p<=c),I(0)) if k==0 else I(0)
    if c==113:
        return prefix(109,k)+(log(113) if k==0 else I(Q(1,112**k)))
    index=3 if k==0 else k
    floor=Q(printed[c][index])
    return box(floor,floor+(Q(1,100) if k==0 else Q(1,10**7)))


def odd_block(l,r,j):
    if r<=l: return I(0)
    head=sum((Q(1,(p-1)**j) for p in small if l<p<=r),Q(0))
    if r<=71: return I(head)
    return I(head)+prefix(r,j)-prefix(max(l,71),j)


@cache
def ordinary_harmonic(c):
    if c<=71:
        return I(Q(1,2)+sum(Q(1,p) for p in small if p<=c))
    one,two = odd_block(71,c,1),odd_block(71,c,2)
    return ordinary_harmonic(71)+one-box(lower(two)/(1+Q(1,72)),upper(two))


def volume(c):
    head = prod(Q(p-2,p-1) for p in small if p<=c)
    if c<=71: return I(head)
    one,two=odd_block(71,c,1),odd_block(71,c,2)
    return I(head)*base.exp(lower(-one-two/2-two/(3*71)))


def upper_theta(t,prime_count):
    return I(min(t,upper(I(902)+(prime_count-160)*log(t))))


def remote(c,t):
    dc = ordinary_harmonic(c)-logi(log(c))-B1
    x,y=log(c), log(t)
    w=Q(1,c)-Q(1,t)
    mu = logi(y/x)-dc+box(0,upper(I(2)/(m.root(t)*y)))
    m2lo = w*(I(1)/x+I(1)/y)/2-dc/c
    m2hi = I(w)/log(Q(2*c*t,c+t))+I(2)/(t*m.root(t)*y)-dc/c+I(4)/(3*c*m.root(c)*x)
    mu2 = Interval(m2lo.lo,m2hi.hi)
    lo,hi=paper.count_limits(t)
    nlo,nhi=lo-count(c)-1,hi-count(c)-1
    theta_c = prefix(c,0)+log(2)
    theta_t = upper_theta(t,hi)
    k=theta_t-theta_c
    jets=[positive_block(c,t,nlo,nhi,k,mu,lower(mu+mu2),2,weighted)[1:]
          for weighted in (0,1)]
    return lower(mu+mu2),upper(mu+(1+Q(1,c))*mu2),lower(mu2),upper(mu2)*(1+Q(1,c)),jets


def multiply(left,right,degree):
    ans=[]
    for j in range(degree+1):
        v=zero_jet
        for i in range(j+1):
            v=m.add(v,m.times(left[i],right[j-i]))
        ans.append(v)
    return ans


def positive_block(l,r,nlo,nhi,theta,harmonic,g,degree,weighted):
    x,y=log(l),log(r)
    if weighted:
        factor=lambda p: Q((p-2)*(2*p-3),(p-1)**2)
        avg=upper(harmonic)/nhi
        v=-logi(I(avg))
        j0=nhi*m.root(factor(r)*avg)
        mark=(j0,j0*v,j0*v*v)
        diag=factor(l)*lower(harmonic)
    else:
        mark=(I(nhi)-g,theta-g*x,(x+y)*theta-nlo*x*y-g*x*x)
        diag=nlo*(1-Q(1,l))**2
    out=[one_jet]
    for j in range(1,degree+1):
        out.append(tuple(v/j for v in m.times(out[j-1],mark)))
        if j==2:
            out[j]=tuple(v-d/2 for v,d in zip(out[j],(I(diag),2*x*diag,4*x*x*diag)))
    return out


def marks(l,r,degree,weighted):
    acc=[one_jet]+[zero_jet]*degree
    for p in small:
        if l<p<=r:
            jet=m.small_jet(p,weighted)
            for j in range(degree,0,-1): acc[j]=m.add(acc[j],m.times(acc[j-1],jet))
    if r<=71: return acc
    l=max(71,l)
    # 83 is the physical ordinary cutoff in the first row.
    ends=(l,83,r) if l<83<r and r==179 else (l,r)
    for left,right in zip(ends,ends[1:]):
        n=count(right)-count(left)
        if not n: continue
        marks_above=positive_block(left,right,n,n,prefix(right,0)-prefix(left,0),
                    ordinary_harmonic(right)-ordinary_harmonic(left),
                    lower(odd_block(left,right,1)),degree,weighted)
        acc=multiply(acc,marks_above,degree)
    return acc


def principal_coefficients(head,middle):
    powers=[I(0)]
    for k in range(1,5):
        if k<=2:
            powers.append(odd_block(head,middle,k))
        else:
            short=sum(Q(1,(p-1)**k) for p in small if head<p<=middle)
            long=odd_block(71,middle,2)*box(Q(1,(middle-1)**(k-2)),Q(1,72**(k-2)))
            powers.append(I(short)+long)
    vals=[I(1)]
    for n in range(1,5):
        vals.append(sum(((-1)**(j-1)*powers[j]*vals[n-j] for j in range(1,n+1)),I(0))/n)
    return vals


def calculate(row,ordinary):
    l,r,s,b,cap,head,top,middle=row
    l,r,Z,beta=map(Q,(l,r,s,b))
    g0,g1,remote_square,coll,jets=remote(cap,top)
    local=odd_block(middle or head,cap,1)
    g,gu=lower(local)+g0,upper(local)+g1
    W=lower(odd_block(middle or head,cap,2))+remote_square
    v=lower(volume(cap))
    vh=prod(Q(p-2,p-1) for p in small if p<=head)
    gap=lower(ordinary_harmonic(cap)-log(Z)-I('.26157'))
    if middle:
        inn=principal_coefficients(head,middle)
        alt=[sum(((-1)**i*inn[i] for i in range(j+1)),I(0)) for j in range(5)]
        assert (alt[3]-gu*alt[2]).lo>0 and (odd_block(head,middle,1)+gu).hi<I(2).lo
        ratio=vh/v*(alt[4]-g*alt[3]+(g*g-W)*alt[2]/2)
    else:
        assert gu<1
        ratio=vh/v*(1-g+(g*g-W)/2)
    moments=[]
    for weighted in (0,1):
        h=one_jet
        for p in small:
            if p<=head: h=m.times(h,m.add(one_jet,m.small_jet(p,weighted,True)))
        mark=marks(middle or head,cap,2,weighted)
        extend=multiply(mark,[one_jet,*jets[weighted]],2)
        inside=marks(head,middle,4,weighted) if middle else [one_jet]
        total=zero_jet
        for j in range(3):
            for inner in inside[:5-j]:
                total=m.add(total,m.times(extend[j],inner))
        total=m.times(h,total)
        moments.append((total[0]-1,total[1],total[2]))
    outer=base.outer
    outer.kernel['log_moments']=lambda p:moments
    outer.kernel['survival']=lambda p:vh
    joint=outer.kernel['pair_error'](l,r,beta*l,beta*r,Z,gap)
    qmass=log(((1-2*beta)*r+Q('.2'))/Z)+outer.kernel['rho']((1-2*beta)*l+Q('.2'))-gap
    t=(1-2*beta-Z/r)/beta
    collision=coll*(log(1+t)/(1+t/2)/(4*beta)+joint/qmass)/v
    sw=[]
    for L in (l,r):
        raw=base.first.radial.integral(L,beta,Z,gap)
        fee=outer.kernel['spectral'](head,beta,Z/r,base=l,threshold=L,exact_volume=v)[0]
        sw.append(ratio*(I(Q(raw.hi))+joint)+collision+fee)
    charge={52:'.001766029',60:'.000857828',68:'.000461775',73:'.000324532'}[l]
    net=outer.mixed(l,r,[Q(x) for x in ordinary],sw,Q(charge))
    print('row',l,'upper switch',*[base.as_text(v,True,12) for v in sw],
          'net',base.as_text(net,False,12),flush=True)
    return net


def first_row(ordinary=('.190012197351','.191375821977')):
    l,r,Z,beta=Q('42.83'),Q(52),Q('4.45'),Q('.35')
    head,cap,top=13,83,179
    g=odd_block(head,top,1)
    assert upper(g)<1
    vol=lower(volume(cap))
    vh=prod(Q(p-2,p-1) for p in small if p<=head)
    ratio=vh/vol*(1-lower(g)+(lower(g)**2-lower(odd_block(head,top,2)))/2)
    gap=lower(ordinary_harmonic(cap)-log(Z)-I('.26157'))
    jets=[]
    for weighted in (0,1):
        h=one_jet
        for p in small:
            if p<=head: h=m.times(h,m.add(one_jet,m.small_jet(p,weighted,True)))
        mom=zero_jet
        for v in marks(head,top,2,weighted): mom=m.add(mom,v)
        mom=m.times(h,mom)
        jets.append((mom[0]-1,mom[1],mom[2]))
    outer=base.outer
    outer.kernel['log_moments']=lambda p:jets
    outer.kernel['survival']=lambda p:vh
    joint=outer.kernel['pair_error'](l,r,beta*l,beta*r,Z,gap)
    qmass=log(((1-2*beta)*r+Q('.2'))/Z)+outer.kernel['rho']((1-2*beta)*l+Q('.2'))-gap
    t=(1-2*beta-Z/r)/beta
    coll=upper(odd_block(cap,top,2))*(log(1+t)/(1+t/2)/(4*beta)+joint/qmass)/vol
    sw=[]
    for L in (l,r):
        raw=base.first.radial.integral(L,beta,Z,gap)
        fee=outer.kernel['spectral'](head,beta,Z/r,base=l,threshold=L,exact_volume=vol)[0]
        sw.append(ratio*(I(Q(raw.hi))+joint)+coll+fee)
    net=outer.mixed(l,r,[Q(x) for x in ordinary],sw,Q('.002249586'))
    print('first upper switch',*[base.as_text(v,True,12) for v in sw],
          'net',base.as_text(net,False,12),flush=True)
    return net


if __name__=='__main__':
    # These six physical factors and all local moments above 71 come from the printed table.
    assert (prefix(941,0)+log(2)).hi < I(902).lo
    first_row()
    ordinary = {52:('.178963519148','.183840319171'),60:('.171888021776','.173117240057'),
                68:('.168849072715','.171713379113'),73:('.179613029225','.181451681277')}
    for row in rows:
        calculate(row,ordinary[row[0]])
