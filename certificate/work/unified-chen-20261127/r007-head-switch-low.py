"""Lowest Mellin cost for the unsmoothed switched Selberg square."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod, isqrt

sel=import_module('r007-cut-selberg')
helper=import_module('r007-cut-support')
q,eu,rt=helper.q,helper.eu,helper.rt
ln,down=helper.cube.ln,helper.old.lower


def lowest(left,right,wheel_last=29,bonferroni=False,*,rho='.215',shift='0'):
    L,H=Q(left),Q(right)
    a,rho,shift=Q(3,32),Q(rho),Q(shift)
    c=(1-a)/4
    alpha=q('.8')
    radial=down(helper.old.exp(rho*L+shift))
    Y=q('.741')*(1-2*eu(-a*L/2)/(a*L))
    Z=q('.23614')*(rho*L+shift+q('2.4543'))-q('5.128')/radial
    delta=Q(8,35)
    harmonic=delta*(rho*L+max(0,shift)+q('2.547'))+Q(106,35)/radial
    half=q('.55')
    double=2*delta*harmonic+2*delta*half+half**2
    min_u=alpha*down(helper.old.exp((c-rho/2)*L-shift/2))/rt(105)
    density=delta+Q(53,35)/min_u
    pset=[p for p in range(11,254) if all(p%d for d in range(2,isqrt(p)+1))]
    # Euler product tail bounded by all odd integers above 251.
    rsum=prod(1+Q(1,p-2)/helper.cube.rl(p) for p in pset)*eu(Q(253,251)/helper.cube.rl(251))
    pprod=1
    nconst=Q(1)
    for p in pset:
        if pprod*p>eu(H):break
        pprod*=p
        nconst*=Q(p-1,p-2)
    nconst*=eu(1/(a*(down(helper.old.exp(a*L))-2)))
    collision=1/(1-1/(down(helper.old.exp(a*L-q('.0125')))-2))**2
    norm=6*a*L**2/Y*q('2.5')/Z**2*alpha*eu((c+rho/2-Q(1,2))*L+shift/2)
    Dset=[1,3,5,7,15,21,35,105]
    terms={d:sel.price(L,(c+rho/2)*L+ln(alpha)+(ln(d)+max(0,shift))/2)/helper.cube.rl(d) for d in Dset}
    full_head=max(sum(weight*terms[d] for d,weight in helper.cube.head_mix(mask)) for mask in range(8))
    print(left,right,'P,D',float(full_head),'norm',float(norm),'N',float(nconst),'r',float(rsum),
          'double',float(double),'u',float(density),'cost',helper.disp(norm*nconst*collision*rsum*double*density*full_head))

    C=Q(53,35)
    # Split the j harmonic sum at J, where the two caps on u meet at jv=R.
    # Only the common exponent varies with L; the chosen bounds grow at
    # most linearly in L after removal of F sqrt(R).
    Fmin=alpha*down(helper.old.exp(c*L))
    rone=prod(1+Q(1,p*(p-2)) for p in pset)*eu(Q(1,2*251))
    chosen=[p for p in pset if p<=wheel_last]
    smallN=prod(Q(p-1,p-2) for p in chosen)
    netwheel=delta*prod(1+Q(1,p*(p-2)) for p in chosen)
    abswheel=C*2**len(chosen)*smallN
    tailN=Q(1)
    ppd=1
    if bonferroni:
        # Take the first k actual prime divisors of N above seven.
        k=len(chosen)
        s1=sum(Q(1,p) for p in chosen)
        s2=sum(Q(1,p*p) for p in chosen)
        s3=sum(Q(1,p**3) for p in chosen)
        triple=(s1**3-3*s1*s2+2*s3)/6
        netwheel+=delta*smallN*triple
        abswheel=C*(1+k+k*(k-1)//2)*smallN
        ppd=prod(chosen)
    for p in pset:
        if p<=wheel_last:continue
        if ppd*p>eu(H):break
        ppd*=p
        tailN*=Q(p-1,p-2)
    tailN*=eu(1/(a*(down(helper.old.exp(a*L))-2)))
    # prod_{p|r}p/(p-2) for r<=R is extremal on the smallest primes.
    pprod=1
    crude=Q(1)
    for p in pset:
        if pprod*p>eu(rho*H+shift):break
        pprod*=p
        crude*=Q(p,p-2)
    rplain=crude*harmonic
    co={}
    ranked={}
    for d in Dset:
        rootd=rt(d)
        assert 3*rho/2>c>rho/2
        Jlo=down(helper.old.exp((3*rho/2-c)*L+3*shift/2))*helper.cube.rl(d)/alpha
        Jhi=eu((3*rho/2-c)*L+3*shift/2)*rootd/alpha
        assert Jlo>=1
        harmJ=delta*(ln(Jhi)+max(0,-3*shift/2)+q('2.547'))+2*C/Jlo
        residual=rt(eu(rho*L+shift))*rootd/Fmin
        smallcoef=2*delta*harmJ*rsum+half*(2*delta*rt(Jhi)+half)/helper.cube.rl(radial)*rplain
        largecoef=delta*(delta+2*C/Jlo)*rsum+C*harmonic*residual*rone
        roundcoef=residual*(delta*harmonic+C*(delta+C))*rone
        co[d]=netwheel*(smallcoef+largecoef)+abswheel*roundcoef
        # In the ranked split only, both directions must satisfy the low cut.
        # r=1 carries most of the mass.  All r>1 keep the preceding bound.
        rootR=helper.cube.rl(radial)
        old_small_one=2*delta*harmJ+half*(2*delta*rt(Jhi)+half)/rootR
        ranked_small_one=(9*delta**2+q('1.20')*delta*eu(-down(helper.old.log(Jlo))/3)
                          +2*half*(2*delta*rt(Jhi)+half)/rootR+6*C*residual)
        small_rows=(Q(3,2)*delta+C*Jhi/radial)*residual
        ranked[d]=co[d]+netwheel*(ranked_small_one-old_small_one)+(4*abswheel+2*smallN)*small_rows
    comb=max(sum(weight*terms[d]*co[d] for d,weight in helper.cube.head_mix(mask)) for mask in range(8))
    print('fixed axis',left,right,'tailN',float(tailN),'cost',helper.disp(norm*tailN*collision*comb))
    comb=max(sum(weight*terms[d]*ranked[d] for d,weight in helper.cube.head_mix(mask)) for mask in range(8))
    print('ranked axis',left,right,'cost',helper.disp(norm*tailN*collision*comb))


if __name__=='__main__':
    lowest(105,105)
    lowest(105,120)
    for left,right in [(105,105),(105,120)]:
        lowest(left,right,73,True)
        lowest(left,right,47,True)
