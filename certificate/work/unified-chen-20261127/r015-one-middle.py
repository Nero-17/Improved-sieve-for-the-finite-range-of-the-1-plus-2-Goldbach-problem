"""All finite last primes in the ordinary Rosser/Selberg rule on 65 <= log N <= 90."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from decimal import Decimal, ROUND_FLOOR
from pathlib import Path
import json
from math import comb
from sys import argv
from unittest.mock import patch

paper=import_module('fewer-high-from-90')
square=import_module('fewer-high-square-review')
src,root=paper.src,paper.rosser
B,I=src.B,src.I
a,d,c,b,theta=map(Q,('3/32','21/80','31/96','65/192','.475'))
alpha=I(Q(50,193))


@cache
def ln(n):
    return B(n).log()


@cache
def last_rows(cap):
    primes=src.primes(cap)
    density=B(1); local=B(0); rows=[]
    for idx,p in enumerate(primes):
        if p>7:
            g=1/B(p-1)
            A=3*B('.7397')/(B('.9987')*density)
            mult=idx-3-2*src.mn(B(1),local)
            x=A*g
            weight=mult*(-A).exp()*(1-(-x).exp())/x
            rows.append((idx,p,A,A/(1-g),mult,weight))
            local+=g
        if p>2:density*=1-1/B(p-1)
    return rows


@cache
def square_level(l,h,x0=d,x1=b):
    lo,hi=(I(a*l)).exp(),(I(a*h)).exp()
    low=square.radius(l,I(x1)); high=square.radius(h,I(x0))
    cap=square.integer(high); z=square.integer(lo)
    pp,U,greatest=square.factor_table(max(cap,square.integer(hi)))
    Y,k,_,_,_=square.jump_products(pp,l,h)
    k=k-B('1e-15')
    factor=B('3.562144835')*Y/(B(3)/8)
    val,_,_,_=square.support_extrema(U,greatest,z,low,high,factor)
    _,absorb,_,_=square.support_extrema(U,greatest,cap,low,high,factor)
    C=B((2*B('1.46').log()+val).lo)
    level=src.mn(B('.5')+(C-ln(l))/l, B('.5')+(C-ln(h))/h)
    stationary=(C+1).exp()
    if stationary.lo<=h and stationary.hi>=l:
        level=src.mn(level,B('.5')-1/stationary)
    # Allow the larger support until h for M/R and the smaller support at l for Z.
    assert (24*B('1.46')*B('1.46')*B(25)/193*absorb).hi<1
    assert (B(15)*B('1.46')*B('1.46')/l).hi<1 and high.hi<I(d*l).exp().lo
    assert (B('.6')/(I(d*l).exp()-1)+(3*h*h+30*h+50+B(h)*(high+2)/4)*I(-l/2).exp()).hi < B(1).lo/16
    return Y,k,level


def marked_integral(l,h,count):
    total=B(0)
    for left,right in ((d,c),(c,b)):
        for i in range(count):
            x=left+(right-left)*Q(i,count); y=left+(right-left)*Q(i+1,count)
            _,_,lev=square_level(l,h,x,y)
            u,v=I(x),I(y)
            reciprocal=(v*(lev-u)/(u*(lev-v))).log()
            if left==d:value=reciprocal/lev
            else:value=(I(b)*reciprocal/lev-((lev-u)/(lev-v)).log())/I(b-c)
            total+=B('1.78108')*I(a)*value
    return total


def minimum_discrepancy(l,h):
    zl,zh=I(a*l),I(a*h)
    left,right=int(zl.exp().lo),int(zh.exp().hi)
    before=B(0); minimum=B(1)
    for p in src.primes(right):
        if p>left:
            minimum=src.mn(minimum,before-ln(p).log()-B('.261497214'))
        before+=1/B(p)
    minimum=src.mn(minimum,before-zh.log()-B('.261497214'))
    return src.mx(B(0),minimum)


def endpoint_harmonic(l,h):
    zl=I(a*l); minimum=minimum_discrepancy(l,h)
    # Superlevels below 1/2 include every marked prime from z to exp(dL).
    # The discrepancy of this common left end is counted with a favorable sign.
    mean=minimum+B('.000222')
    end=I(d*l); cross=8*ln(10)
    rho=B('.12')*end*(-end/2).exp()
    below=2*(-end/2).exp()/end
    lowerr=B('.000222'); uppererr=rho
    if I(d*h).hi<cross.lo:lowerr=B(0);uppererr=below
    elif end.hi<cross.lo:uppererr=src.mx(B('.000222'),below)
    M=B('1.78108')*I(a/(theta-d))
    # Save .000222 only once on the levels below 1/2.
    rebate=(mean-B('.000222')+lowerr)/2+M*(B('.000222')-lowerr+rho-uppererr+
            1/(zl.exp()-1)-B('1.52')/(zl*zl.exp()))
    return rebate


def missing_derivative(l,h,Y):
    # At each real level the upper Rosser main coefficient is at least one.
    # Thus the combined two-cell upper majorant may be summed on all q,
    # including those dividing N, before separating F and its derivative.
    tau=B(33)/40*(B(5)/16)*I(a)/Y
    scaled=B('3.56216')*I(a*a/(theta-d)**2)
    refund=3*scaled/(16*tau*h*(I(a*l).exp()-1)*I(a))
    assert (1-3*scaled/8).lo>0
    return refund


def spectrum(l,h,theta0,b0,*args,**kwargs):
    Y,k,_=square_level(l,h)
    assert (Y/k).lo>(B('.7397')/B('.9987')).hi
    t=I(theta0)/k; zl=I(a*l); zh=I(a*h); dl=I(d*l)
    pl=src.primes(int(zl.exp().lo)); primes=src.primes(int(zh.exp().hi))
    rr=last_rows(int(zh.exp().hi))
    P=src.P
    assert (t*l+ln(105)).hi<I(Q(3,5)*l).lo and zl.lo>B('4.6').hi
    sums=[B(0)]*(len(primes)+1)
    for j in range(len(primes)-1,-1,-1):sums[j]=sums[j+1]+1/B(primes[j])
    parts=[B(0) for _ in range(4)]
    w=(t-I(d))*l/3
    for idx,r,A,dr,mult,weight in rr:
        n=len(primes)-idx-1
        U=t*l-dr
        assert U.lo>4
        threshold=src.mx(U-2*zl-4,zl)
        # Single prime p <= z, or a mark q > z with half weight.
        marked=src.mn((-(t-I(d))*l).exp()*P(dl),(-A).exp()*P(src.mx(zl,t*l-A)))
        if (t*h-A).hi<zl.lo:marked=B(0)
        marked=src.mx(B(0),marked-len(pl)*(-t*h).exp())
        parts[3]+=mult*(n*(-t*l).exp()+marked/2)
        if n<2:continue
        # At least four small factors, or five for the unmarked term.
        first_four=sum((ln(x) for x in primes[idx+1:idx+5]),B(0))
        lower_five=n>=5 and (first_four+ln(primes[idx+5])).lo<(t*h-A).hi
        upper_five=n>=4 and (first_four+zl).lo<(t*h-A).hi
        if lower_five or upper_five:
            S=sums[idx+1]
            part=(B('1.002')/U*(1+1/(U-4))+1/(2*zl))*(src.prefix.cosh(S)-1-S*S/2)
            parts[1]+=weight*part
            parts[0]+=weight*(-U/2).exp()
        # Count lower triples using both their cardinality and their least product.
        if n>=3 and sum((ln(x) for x in primes[idx+1:idx+4]),B(0)).lo < (t*h-A).hi:
            parts[0]+=weight*comb(n,3)*(-U).exp()
        # Small marked triples below exp(ell) occur only if ell > aL.
        if ((t-3*I(a))*h-dr-4).hi>0:
            parts[0]+=weight*B(-4).exp()*P(threshold)*P(zl)*P(zl)/4
        # The smallest allowed small primes are p,s, the larger one is primal at the first test.
        if (ln(primes[idx+1])+ln(primes[idx+2])+zl).lo >= (t*h-A).hi or (3*ln(primes[idx+2])+zl).lo >= (t*h).hi:continue
        pair=(dr-w).exp()*P(w)*P(w)*(3-2*(w-zl).exp())
        pairterm=src.mn(pair,sums[idx+1]*sums[idx+1])/(4*threshold)
        if r<=251:
            pairterm=src.mn(pairterm,root.pair_blocks(r,dr,w,threshold,h,paper.cuts,True,t*l,dl))
        parts[2]+=weight*pairterm
    # Separate uniform upper bound for the positive spectral prefactor.
    # Price the originally pruned sequence on each supported character.
    # This decreases from 65; the terms are powers of L times decaying exponentials.
    eta=(3*l*l+30*l+50+I(l/4)*(I(b*l).exp()+I(Q('.119')*l).exp()+2))*I(-l/2).exp()
    assert eta.hi<B('.001').lo
    D=lambda L:B('.601001')+alpha*(t*L+ln(105)/2)-4*alpha-B('.6575')
    derivative=1/I(l)+alpha*t/D(l)+t-B('.5')
    price=15*zl/Y*D(l)*((t-B('.5'))*l).exp()
    if derivative.hi>0:price*=(src.mx(B(0),derivative)*I(h-l)).exp()
    eps=2*(-zl/2).exp()/zl
    K=D(h)+4*alpha+B('.6575')
    rest=15*zh/Y*K*(64*((2*I(a)-B('.5'))*l).exp()+I(-l/2).exp()+((I(d)-B('.5'))*l).exp())
    # The original sequence's actual restoration is included in 50 L^2 exp(-cL).
    # Keep the small unmarked secondary term as an additional allowance.
    rest+=48*zh/Y*(3*h*h+30*h+50)*((t-1)*l).exp()
    rest+=40*zh*h/Y*I(-l).exp()
    return Y,eps,[*(price*j for j in parts),B(0),rest]


@cache
def box(l,h,verbose=False):
    left,right=Q(l),Q(h)
    if left.denominator!=1 or right.denominator!=1 or not 65<=left<=right<=90:
        raise ValueError("box needs integer endpoints in [65,90]; use certified_subbox for rational endpoints")
    l,h=int(left),int(right)
    Y,k,sigma=square_level(l,h)
    # The original scalar proof's rough endpoint bound remains valid in this range.
    x=I(l); coarse=(36*I(a)/B('.70')*((-(B('.5')-I(c))*x).exp()+(-(B('.75')-I(c))*x).exp()+
          (x+1)*(-(1-I(c))*x).exp()+1/(1-(-I(c)*x).exp()))+
           3*I(a)/(2*B('.70'))*(B('1.46')*(-(B('.75')-I(b)+I(d)/2-I(c))*x).exp()/(x.log()/2).exp()
                                      +2*(-(1-I(b)-I(c))*x).exp()))*(1+1/(2*I(a)))
    assert coarse.hi<50
    with patch.object(root,'spectrum',spectrum):
        ordinary,bare,gain,terms=root.bridge(l,h,sigma=Q(sigma.lo),exact_labels=True)
    harmonic=endpoint_harmonic(l,h)
    # The old proof charges a positive part of its gain. All rows used here
    # have positive original gain, so the full removed derivative fee accrues.
    assert gain.lo>0
    ordinary+=harmonic+missing_derivative(l,h,Y)
    if verbose:
        print(float(l),float(h),'level,ordinary,bare,gain',*[round(float(v.lo),10) for v in (sigma,ordinary,bare,gain)],
              'Abel recovery',round(float(harmonic.lo),10),'fees',*[round(float(v.hi),10) for v in terms],flush=True)
    return ordinary


def unit_certificate():
    name='r015-one-middle-ordinary.json'
    unit=Decimal('0.000000000001')
    rows=[{'left':l,'right':l+1,'ordinary_lower':str(box(l,l+1).lo.quantize(unit,rounding=ROUND_FLOOR))}
          for l in range(65,90)]
    result={'normalization':'(N/6)*V_N(N^(3/32))',
            'physical_parameters':{'a':'3/32','theta':'19/40','d':'21/80','c':'31/96','b':'65/192','radius_multiplier':'73/50'},
            'hypothesis':'Dirichlet GRH as in the main manuscript',
            'quantity':'complete ordinary lower bound on each closed interval, before the switched price',
            'missing_prime_refund':'additional 1/2 * sum 1/(q-1) over q|N with N^(3/32)<q<=N^(21/80)',
            'deletion':'the normalized all-prime coefficients also price the virtual deletion by projection to the principal characters at missing primes',
            'rounding':'downward to 12 decimal places from the directed arithmetic lower endpoint',
            'source':'r015-one-middle.py:box(left,right)',
            'replay':'python -B r015-one-middle.py --json',
            'refined_source':'r015-one-middle-main.py:certified_subbox(left,right)',
            'rows':rows}
    out=Path(__file__).with_name(name)
    out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    assert json.loads(out.read_text(encoding='utf-8'))==result
    print(name,len(rows),'rows; least ordinary lower bound',min(Decimal(v['ordinary_lower']) for v in rows),flush=True)


if __name__=='__main__':
    if '--json' in argv:
        unit_certificate()
    else:
        for item in argv[1:] or ('65,65','70,70','75,75','80,80','85,85','90,90'):
            box(*item.split(','),verbose=True)
