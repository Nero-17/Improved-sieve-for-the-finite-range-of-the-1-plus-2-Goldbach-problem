"""Two positive corrections to the full square-free Selberg denominator."""
from fractions import Fraction as Q
from importlib import import_module

cell=import_module('r007-head-ordinary-main')
B,pt=cell.B,cell.point
primes=(11,13,17,19,23,29,31,37,41,43)
def minimum(*args):
    return B(min(x.lo for x in args),min(x.hi for x in args))
def maximum(*args):
    return B(max(x.lo for x in args),max(x.hi for x in args))


def gain(r):
    # Every d divides 7.  R>=r throughout this q-window.
    assert r.lo>=7*primes[-1]
    Hgain=B(0)
    for d,weight in [(1,Q(1)),(7,Q(1,5))]:
        value=B(0)
        for i,p in enumerate(primes):
            v=r/(d*p*p)
            lead=B(8)/35*B(p).log()
            base=minimum(B(1),pt(sum(Q(1,vp) for vp in primes if vp<=p)),
                         lead-B(106)/(35*11))
            diff=maximum(lead-B(106)/(35*v),base)
            value+=pt(Q(p-1,p*p*(p-2)))*diff
            for pp in primes[i+1:]:
                value-=(1+B(p).log())/(p*p*pp*pp)
        Hgain+=pt(weight)*value
    removed=B(0)
    with_seven=(7,)+primes
    for i,p in enumerate(with_seven):
        removed+=maximum(B(0),B(4)/(15*p*p)-B(14)/(15*r))
        for pp in with_seven[i+1:]:
            removed-=pt(Q(1,p*p*pp*pp))
    return Hgain,maximum(B(0),removed)


def ordinary(left,right):
    cell.L=left
    a=cell.a
    knots=[Q('.2625'),Q('.272'),Q('.28125'),cell.b]
    original={x:Q(int(cell.square_rate(x,right).lo*100000),100000) for x in knots}
    y=B('.741')*(1-2*(-pt(a*left)/2).exp()/pt(a*left)) if left<120 else B('.740')
    improvement=B(0)
    def cost(l,h,t0,t1):
        m=(t1-t0)/(h-l)
        v=t0-m*l
        return cell.eg*pt(a/v)*pt(h*(t0-l)/(l*(t1-h))).log()
    for l,h in zip(knots,knots[1:]):
        logr=B('1.42').log()+(B('.25')-pt(h)/2)*left-B(left).log()/2
        hgain,removed=gain(logr.exp())
        delta=2*B('1.78107')*y*(hgain+removed)/(B('.375')*right)
        shift=Q(int(delta.lo*10**9),10**9)
        diff=cost(l,h,original[l],original[h])-cost(l,h,original[l]+shift,original[h]+shift)
        print('  ',str(l),str(h),'R>=',int(logr.exp().lo),'two terms',str(hgain.lo)[:12],str(removed.lo)[:12],
              'theta increment',str(float(shift)),'half cost gain',str(diff.lo)[:12])
        improvement+=diff
    print(left,right,'ordinary gain',improvement.lo)


def optimistic_ceiling(L,panels=128):
    # A one-point upper bound on what replacing only the old Z can save.
    # The full Selberg support is more favorable than the sieved support.
    cell.L=L
    a=cell.a
    knots=[Q('.2625'),Q('.272'),Q('.28125'),cell.b]
    original={x:Q(int(cell.square_rate(x,L).lo*100000),100000) for x in knots}
    logr=lambda x: B('1.42').log()+(B('.25')-pt(x)/2)*L-B(L).log()/2
    maximum=int(logr(knots[0]).exp().hi)+1
    weights=[1]*(maximum+1)
    for p in range(2,maximum+1):
        # Every earlier prime factor sets a multiple to zero or a multiple
        # of at least five.  Therefore a fresh value of one identifies a prime.
        if weights[p]!=1:
            continue
        for n in range(p,maximum+1,p):
            weights[n]=0 if p<=5 else weights[n]*(p-2)
        if p>5:
            for n in range(p*p,maximum+1,p*p):
                weights[n]=0
    unit=10**14
    counts=[0]*(maximum+1)
    sums=[0]*(maximum+1)
    for n in range(1,maximum+1):
        w=weights[n]
        counts[n]=counts[n-1]+bool(w)
        sums[n]=sums[n-1]+((unit+w-1)//w if w else 0)
    y=B('.741')*(1-2*(-pt(a*L)/2).exp()/pt(a*L))
    old=B(0)
    best=B(0)
    for l,h in zip(knots,knots[1:]):
        m=(original[h]-original[l])/(h-l)
        v=original[l]-m*l
        old+=cell.eg*pt(a/v)*pt(h*(original[l]-l)/(l*(original[h]-h))).log()
        for j in range(panels):
            left=l+(h-l)*j/panels
            right=l+(h-l)*(j+1)/panels
            radius=logr(left).exp()
            size=int(radius.hi)
            assert int(radius.lo)==size
            Z=B(sums[size])/unit-B(counts[size])/radius
            best+=pt(a)*B('.375')*L*pt(right/left).log()/(2*y*Z)
    print(L,'optimistic upper bound on continuous saving by Z only', (old-best).hi)


if __name__=='__main__':
    for l,h in ((100,100),(105,105),(100,120),(105,120),(120,140)):
        ordinary(l,h)
    optimistic_ceiling(100)
    optimistic_ceiling(105)
