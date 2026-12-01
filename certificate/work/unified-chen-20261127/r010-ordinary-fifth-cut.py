"""Directed full ordinary distribution and pointwise allowances with the marked split at 1/5."""
from fractions import Fraction as Q
from importlib import import_module

source=import_module('r009-headless-levels')
replay=source.replay
odd=replay.odd
B=source.B
point=source.pt
a=Q(3,32)
d=Q(1,5)
c=Q(31,96)
b=Q(65,192)
P=replay.prime_ratio


def switches(L):
    """The 26-page version's printed Poisson price at the 105 freeze."""
    L=B(L)
    x=L-105
    main=B('.167336480')*(B('.276471425')*L-B('1.37506364'))/(B(19)*L/80-B('1.46376105'))+B('1e-58')
    low=B('.000488148')*(-B('.1144331446')*x).exp()
    share=B('.848726926')
    high=B('.003857738')*(-B('.0116630161')*x).exp()*((share+(1-share)*(-B('.0777388346')*x).exp()).log()/2).exp()
    return main+low+high


def low_principal(theta):
    """The three-node lower bound at 21/80 plus the exact removed late interval."""
    q=Q(theta)
    original={Q('.475'):'.40657457920650',Q('.477'):'.40937378689639'}
    ref=Q(21,80)
    assert q-3*a<d<ref<q
    return B(original[q])+B('3.562144835')*point(a/(2*q))*point(ref*(q-d)/(d*(q-ref))).log()


def upper_min(x,y):
    return B(min(x.lo,y.lo),min(x.hi,y.hi))


def costs(l,h,theta,high=False,propagate=False):
    width=point(a*l)
    cutoff=point(d*l)
    theta=B(theta)
    if high:
        k,Y=B('.9987'),B('.7397')
    else:
        k,Y=map(point,odd.ordinary.publication.published(l,h,a))
    t=theta/k
    w=(t-point(d))*l/3
    ep=2*(-w/2).exp()/w
    if high or propagate: ep=B(max(B('.000445').hi,ep.hi))
    spectrum=[B(0) for _ in range(5)]
    early=[B(0) for _ in range(3)]
    curvature=B(0)
    pair_slope=B(0)
    harmonic=(B('.000222') if high else 2*(-point(a*h)/2).exp()/point(a*h))
    for mass,loss,J in odd.masses():
        U=t*l-loss
        ell=U-2*width-4
        assert ell.lo>width.hi
        S=point(a*h).log()+B('.261498')+harmonic-J
        cosh_tail=odd.cosh(S)-1-S*S/2
        D=B('1.002')/U*(1+1/(U-4))+1/(2*width)
        early[0]+=mass*D*cosh_tail
        early[1]+=mass*D*(odd.sinh(S)-S)
        early[2]+=mass*D*(odd.cosh(S)-1)
        curvature+=mass*D*(3*(-S).exp()-B('.75'))
        spectrum[0]+=mass*((width-t*l+loss).exp()*P(width)+
            (3*width-t*l+loss).exp()*P(width)*P(width)*P(width)/6+(-U/2).exp()+
            B('1.002')/U*(1+1/(U-4))*cosh_tail)
        spectrum[1]+=mass*((point(d)-t)*l+loss).exp()*P(cutoff)/2
        spectrum[2]+=mass*cosh_tail/(2*width)
        if cutoff.hi>ell.lo:
            total=(loss+2*width-3*w).exp()*P(width)*P(width)/2
            if w.lo<width.hi:
                assert w.hi<width.lo
                b0,bhalf,b2=[odd.upper_exp_harmonic(w,width,j,ep) for j in (0,'.5',2)]
                f=(loss-w).exp()
                sharp=f*(P(w)*P(w)/2+P(w)*b2)+upper_min(b0*b0,f*bhalf*bhalf)/2
                total=upper_min(total,sharp)
            if (not propagate or not high) and (S*S/2).hi<=total.hi:
                total=S*S/2
                pair_slope+=mass*(2*S-S*S)/(4*ell)
            spectrum[3]+=mass*total/(2*ell)
        if ell.hi>width.lo:
            v=upper_min(ell,cutoff)
            spectrum[4]+=mass*(v+2*width-U).exp()*P(v)*P(width)*P(width)/4
    nu=theta-3*point(a)
    kap=point(a)*B('.0013').exp()/B(251).log()
    lift=1-1/(kap*h)
    nonprime=kap/2*lift*lift*(B('1.002')/nu*(1+1/(nu*l-4))+1/(2*point(a)))
    large_single=P(nu*l)*((P(cutoff)/P(nu*l)).log()/6-(theta-point(d))*l/6).exp()
    tail=replay.cutoff_mass(1)*(nonprime+P(width)*((point(a)-nu)*l).exp()/2+(-nu*l/2).exp())
    tail+=replay.cutoff_mass('.5')*large_single/2
    K=B('.600001')+B(50)/193*(t*l+B(105).log()/2)
    pref=15*width/Y*(K-B(200)/193)*((t-B('.5'))*l).exp()
    sec=15*width/Y*K*(64*((2*point(a)-B('.5'))*l).exp()+(-B(l)/2).exp()+((point(d)-B('.5'))*l).exp())
    sec+=48*width/Y*((3*l*l+30*l+50)*((t-1)*l).exp()+B(l)/4*((t+point(b)-1)*l).exp())
    sec+=40*width*l/Y*B(-l).exp()
    slope=replay.cutoff_mass(1)*nonprime*2/(kap*h-1)+pair_slope
    return [pref*x for x in spectrum],pref*tail,sec,(pref,early,spectrum,tail,t,slope,curvature)


def allowances(l,theta):
    width=point(a*l)
    cutoff=point(d*l)
    theta=point(Q(theta))
    epsilon=B('.12')*cutoff*(-cutoff/2).exp()
    reciprocal=lambda v:1/(v.exp()-1)
    # This maximum of F is exact only on the first branch at the upper endpoint,
    # here (theta-d)/a<3 for the levels displayed.
    assert ((theta-point(d))/point(a)).hi<3
    low=B('1.78108')*point(a)/(theta-point(d))*(B('.000222')+epsilon+reciprocal(width))
    other=B('1.5')/B('.70')*reciprocal(width)+B('2.25')*width/(B('.70')*B('.2'))*(-B(l)/5).exp()
    other+=6*width*(l+1)/B('.70')*(-3*B(l)/10).exp()
    other+=3*width*l/B('1.40')*(reciprocal(point(c*l))+(-B(l)/2).exp())+B('1e-8')
    R=B('1.46')*((B('.25')-point(d)/2)*l).exp()/(B(l).log()/2).exp()
    square_restore=B('1.5')*width*l/B('.70')*((point(b)-1)*l).exp()*(R+2)
    return low,2*epsilon+reciprocal(cutoff),other,square_restore


def polynomial(l,r,theta):
    parts,tail,secondary,data=costs(l,l,theta,high=l>=155,propagate=True)
    pref,early,spectrum,raw_tail,t,tail_slope,curvature=data
    c0=sum(parts,B(0))+tail
    c1=pref*(early[1]-early[0]+tail_slope)
    c2=pref*B(max(0,curvature.hi))/2
    decay=B(l)*(B('.5')-t)
    assert decay.lo>2 and c1.lo>=0 and c2.hi>=0
    w=point(Q(r-l,l))
    right=(1+w)*(1+w)*(-decay*w).exp()*(c0+c1*w+c2*w*w)+secondary
    return c0,c1,c2,decay,right,secondary


def high_bill_budget(l,r,theta):
    c0,c1,c2,rate,right,secondary=polynomial(l,r,theta)
    w=point(Q(r-l,l))
    if l<155:
        # The coefficient of v^j in the logarithmic derivative times its denominator.
        coeff=[(2-rate)*c0+c1,(3-rate)*c1+2*c2-rate*c0,(4-rate)*c2-rate*c1,-rate*c2]
        lower=coeff[0]
        power=B(1)
        for term in coeff[1:]:
            power*=w
            lower+=B(min(0,term.lo))*power
        assert lower.lo>0
        price=right
    else:
        assert c2.hi<B('1e-38').lo and r<=4600
        q=rate-2
        loc=1/q-c0/c1
        assert loc.lo>0
        price=c1/q*(-q*loc).exp()+secondary+B('1e-35')
    low,unit,ends,rest=allowances(l,theta)
    principal=low_principal(theta)
    sw=switches(l)
    available=principal-price-sw-low-ends-rest
    atleft=principal-c0-secondary-sw-low-ends-rest
    if l<155:
        # The score charged by the sum of two convex functions is at most the
        # larger endpoint value. The marked-switch square-root factor is log-convex.
        slope=c1/c0
        assert (c0*slope*slope/2-c2).lo>0
        right_convex=c0*((2+slope-rate)*w).exp()+secondary+switches(r)
        left_convex=c0+secondary+sw
        paired=principal-B(max(left_convex.hi,right_convex.hi))-low-ends-rest
    else:
        paired=available
    print('high bill ceiling',l,r,'G',float(principal.lo),'uniform spectrum',float(price.hi),
          'switch',float(sw.hi),'uniform high mark budget',float(available.lo),
          'left high mark budget',float(atleft.lo),'paired budget',float(paired.lo))
    return available


def one_level():
    # Global label comes from taking the weaker of the bounded-z labels and
    # the high-z bound. Keep the exact original k(108), and reduce Y to .7397.
    parts,tail,sec,data=costs(108,108,'.475',propagate=True)
    p,early,spectrum,rt,t,tail_slope,curvature=data
    k,Y=odd.ordinary.publication.published(108,108,a)
    ratio=point(Y)/B('.7397')
    c0=(sum(parts,B(0))+tail)*ratio
    c1=p*(early[1]-early[0]+tail_slope)*ratio
    c2=p*curvature*ratio/2
    assert (108*(B('.5')-t)).lo>B('2.62437').hi
    assert k<Q('.9987') and (sec*ratio).hi<B('.00003438').lo
    assert all(x.hi<B(y).lo for x,y in zip((c0,c1,c2),('.005602','.011391','.006101')))
    for _,_,J in odd.masses():
        width=point(108*a)
        S=width.log()+B('.261498')+2*(-width/2).exp()/width-J
        # d²[(S+log r)^2/r]/dr² = (2u²-6u+2)/r³. For u>=2 its first
        # derivative is nonpositive, so the initial tangent covers all r>=1.
        assert S.lo>Q('.4') and S.hi<2
    def polysum(f,g):
        return [(f[j] if j<len(f) else 0)+(g[j] if j<len(g) else 0)
                for j in range(max(len(f),len(g)))]
    def times(f,g):
        ans=[Q(0)]*(len(f)+len(g)-1)
        for j,x in enumerate(f):
            for k,y in enumerate(g):
                ans[j+k]+=x*y
        return ans
    rate=Q('2.62437')
    U=times([1,2,1],list(map(Q,('.005602','.011391','.006101'))))
    def weighted_derivative(f):
        return polysum([j*f[j] for j in range(1,len(f))],[-rate*v for v in f])
    du=weighted_derivative(U)
    ddu=weighted_derivative(du)
    assert ddu[0]<0 and ddu[1]<0 and ddu[2]<0 and sum(ddu[1:])<0 and min(ddu[3:])>0
    assert min(du[:2])>0 and max(du[2:])<0 and sum(du[:3])<0
    def tang(t,L):
        v=Q(t,108)-1
        at=sum(x*v**j for j,x in enumerate(U))
        der=sum(x*v**j for j,x in enumerate(du))
        return point(at+Q(L-t,108)*der)*point(-rate*v).exp()+B('.00003438')
    esmall=max((tang(116,l)+switches(l)).hi for l in (108,141))
    peak=B(max(tang(Q('166.5'),l).hi for l in (108,216)))
    elarge=(peak+switches(141)).hi
    pair=B(max(esmall,elarge))
    low,variation,rest,restore=allowances(108,'.475')
    main=low_principal('.475')
    limit=main-pair-low-rest-restore
    assert limit.lo>B('.38577006278').hi
    print('one common level, early/late switched plus spectral ceilings',float(esmall),
          float(elarge),'global square budget',float(limit.lo))


if __name__=='__main__':
    for l,h,theta in ((108,108,'.475'),(108,120,'.475'),(120,120,'.477'),
                     (120,140,'.477'),(140,140,'.477'),(140,155,'.477'),(155,155,'.477')):
        parts,tail,secondary,data=costs(l,h,theta,high=l>=155)
        low,unit,endpoint,restore=allowances(l,theta)
        print((l,h), 'five small groups:',*[float(j.hi) for j in parts],
              'tail',float(tail.hi),'secondary',float(secondary.hi),'total',float((sum(parts,B(0))+tail+secondary).hi),
              'low Abel',float(low.hi),'high harmonic bound',float(unit.hi),'other',float(endpoint.hi),'restore',float(restore.hi))
    for l,r,t,sw in ((108,120,'.475','.2010825331'),(120,140,'.477','.1999833825'),
                     (140,155,'.477','.1989117171'),(155,4600,'.477','.1983405011')):
        assert B(sw).lo-B('1e-8').hi<switches(l).lo<switches(l).hi<B(sw).lo
        high_bill_budget(l,r,t)
    one_level()
