"""Single-character Mellin diagnostic for a switched Selberg square."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod

old = import_module('r007-cut-support')
small = import_module('r006-small')
q, eu, rt, disp = old.q,old.eu,old.rt,old.disp


def adaptive_wheel(L, exponent):
    # The first fourteen actual prime divisors of N above 7 in the wheel.
    ps=[n for n in range(11,601) if all(n%i for i in range(2,int(n**.5)+1))]
    top=eu(Q(L)); k=14; result=Q(1)
    prime_rat=lambda p:Q(p-1,p-2)
    def gain(p):
        v=Q(p-1,p)
        return prime_rat(p)*v*(rt(v) if exponent==Q(3,2) else Q(1))
    for i,p in enumerate(ps):
        if i<k-1 or p>251:continue
        room=prod(ps[:k-1])*p
        base=prod(gain(x) for x in ps[i+1-k:i+1])
        for pp in ps[i+1:]:
            if room*pp>top:break
            room*=pp;base*=prime_rat(pp)
        result=max(result,base)
    n=1;count=0
    for p in ps:
        if p>251:
            if n*p>top/prod(ps[:k]):break
            count+=1;n*=p
    if exponent==Q(3,2):
        # For all q>251, log(gain(q)) is at most -.48/(q-2).
        # Gain on the smaller primes is at least as strong as at the 14th.
        large=eu(max(Q(0),count-k*Q('.48'))/249)
        result=max(result,large)
    else:
        result*=prod(prime_rat(p)*Q(p-1,p) for p in ps[:k])
        result=max(result,eu(Q(count,249))*prod(prime_rat(p)*Q(p-1,p) for p in ps[:k]))
    return result


def outer_cost(L, extra_wheel=False, right=None,rad=Q('.215'),intercept=Q(0)):
    L=Q(L)
    right=L if right is None else Q(right)
    a,b,eta=Q(3,32),Q(65,192),q('.0125')
    ell=lambda t:Q(rad)*t+Q(intercept)
    R=old.old.lower(old.old.exp(ell(L)))
    Z=q('.23614')*(ell(L)+q('2.4543'))-q('5.128')/R
    lower_lambda=q('.72')**2*old.old.lower(old.old.exp(min((1-b)*t-3*ell(t) for t in (L,right))))
    primes=[n for n in range(11,509) if all(n%i for i in range(2,int(n**.5)+1))]
    # In the density of squarefree Fourier coefficients first drop the
    # squarefree constraint, then expand product(1+1/(p-2)) over divisors.
    assert Q(8,35)*prod(1+Q(1,p*(p-2)) for p in primes)*eu(Q(1,2*507))<q('.237')
    def local_product(size,initial=7):
        active=[p for p in primes if p>initial]
        n,i=1,0
        while n*active[i]<=size:
            n*=active[i];i+=1
        return prod(Q(p-1,p-2) for p in active[:i])
    K=local_product(eu(ell(right)))
    loc=[p for p in primes if p<=61] if extra_wheel else []
    Ncorr=adaptive_wheel(right,Q(3,2)) if extra_wheel else local_product(eu(right))
    Ncorrection=Ncorr*eu(1/(a*(old.old.lower(old.old.exp(a*L))-2)))
    E=100*(2**len(loc))/prod(Q(p-1,p) for p in loc) if loc else Q(100)
    assert Q(105)/lower_lambda<121
    first,last=(1+a-eta/L)/2,1-b+eta/L
    edges=[first+(last-first)*i/8 for i in range(9)]
    def point(l,u,D):
        if lower_lambda>=D:return Q(0)
        A=eu(max(u*t-3*ell(t) for t in (L,right)))
        S=eu(max((1-l)*t-2*ell(t) for t in (L,right)))
        start=lower_lambda/D
        ys=[start+(1-start)*i/8 for i in range(9)]
        sum_cost=Q(0)
        for lo,hi in zip(ys,ys[1:]):
            f=old.cube.rl(lower_lambda/(D*hi))
            den=2*old.cube.rl(D*lower_lambda*lo)
            long=K*(2-f+A/den)
            short=(q('.237')*(1-f)+E/R)*(1+S/den)
            C=rt(long*short)
            sum_cost+=(q('.237')*(hi-lo)+E/R)*C
        return sum_cost
    Dset=(1,3,5,7,15,21,35,105)
    total={}
    for D in Dset:
        caps={1-l:point(l,u,D) for l,u in zip(edges,edges[1:])}
        total[D]=old.frozen_geometry(L,right,a,b,caps)
    price=max(sum(w*total[d] for d,w in old.cube.head_mix(mask)) for mask in range(8))
    volume=min(q('.73990315'),q('.741')*(1-2*eu(-a*L/2)/(a*L)))
    norm=6*a*L**2/volume*(1+1/L)*q('2.5')*eu(2*ell(L)-L/2)/Z**2
    return K,Ncorrection,norm,price,norm*price*Ncorrection


def price(L, log_conductor):
    a,b,eta=Q(3,32),Q(65,192),q('.0125')
    j=(1-a)/2
    windows=((a,1-2*b+2*eta/L),(b,j+eta/(2*L)),(j+3*eta/(2*L),1-a-b+2*eta/L))
    cols=[small.column(x,y,L,eta,7) for x,y in windows]
    answer=Q(0)
    for weight,idx in [(Q(1,4),(0,1,1)),(Q(1,2),(0,1,2))]:
        pol=[1]
        for i in idx:
            c,d=cols[i]
            pol=[u*(c+d*log_conductor)+v*d for u,v in zip(pol+[0],[0]+pol)]
        answer+=weight*sum(v*m for v,m in zip(pol,map(q,('.255','.511','1.15','5.54'))))
    return answer


if __name__=='__main__':
    L,a=Q(105),Q(3,32)
    Y=q('.73990315')
    for l in (16,17,18,20,22,23):
        Z=q('.75566')*(l+q('1.1784'))-q('.5')-133*eu(-l)
        mrate=q('.5')+eu(-l)
        per=6*a*L**2/Y*eu(-L/2)*price(L,2*l)
        fees=per*eu(2*l)*mrate**2/Z**2
        print(l,'Z',float(Z),'three',float(price(L,2*l)),'whole norm fee',disp(fees))
    print('full-head outer at 105',*[disp(x) for x in outer_cost(105,True)])
