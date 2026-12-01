"""Q248. Rebuild each of the four closed-interval Rosser certificates."""
from bisect import bisect_right
from fractions import Fraction as Q
from importlib import import_module

labels=import_module('fewer-high-actual-labels')
square=import_module('fewer-high-square-strip')
rosser=import_module('fewer-high-rosser-bridge')
upper=import_module('unify-high-20261129-logconcave')
src=rosser.src
B,I=src.B,src.I
cuts=(59,179,383,941,2213,5500)
rows=((90,92,'.48667478','.00086379'),(92,96,'.48644260','.00144005'),
      (96,102,'.48533','.00144848'),(102,108,'.48535','.00020145'))


def support_counts(l,h):
    cap=int(I(Q(3*h,32)).exp().hi)
    atoms=src.primes(cap)
    gate=int(I(Q(3*l,32)).exp().lo)
    def radius(L,x):
        return B('1.46')*(I((Q(1,4)-x/2)*L)-B(L).log()/2).exp()
    low=radius(l,Q(65,192))
    top=radius(h,Q(21,80))
    # The late two rows use the analytic denominator and never scan to top.
    if l<96:
        terms=src.divisors(int(top.hi),int(top.hi))
        inside=sum(1 for d,u in terms if d>low.lo)
    else:
        inside=0
    boxes=sum((1+sum(r<p<atoms[-1] for p in cuts))*(2+sum(r<p<atoms[-1] for p in cuts))//2
              for r in atoms if 11<=r<=251) if l<102 else 0
    return (gate,cap,atoms[-1],len(atoms),len(atoms)-bisect_right(atoms,gate),
            int(top.hi),inside,boxes)


def main():
    square.small_radii()
    square.scalar()
    for l,h,sigma,margin in rows:
        measured=l<96
        if measured:
            Y,k=labels.labels(l,h)
            level=labels.square(l,h)
            assert level.lo>B(sigma).hi
        else:
            eps=2*(-I(Q(3*l,32))/2).exp()/I(Q(3*l,32))
            Y=B('.741')*(1-eps);k=1-eps-B('.000221635')
        ordinary,bare,head,charges=rosser.bridge(l,h,sigma=Q(sigma),
            pairs=cuts if l<102 else (),half_single=l<102,tempered=l<102,exact_labels=measured)
        switched=upper.switch(l,'90-pure')
        difference=ordinary-switched
        assert difference.lo>B(margin).hi
        print(f'[{l},{h}], sigma',sigma,'Y/k',Y.lo,k.lo,flush=True)
        print('ordinary/switched/net',ordinary.lo,switched.hi,difference.lo,flush=True)
        print('bare/finite head',bare.lo,head.lo,'six upper',*[x.hi for x in charges],flush=True)
        print('support',*support_counts(l,h),flush=True)


if __name__=='__main__':
    main()
