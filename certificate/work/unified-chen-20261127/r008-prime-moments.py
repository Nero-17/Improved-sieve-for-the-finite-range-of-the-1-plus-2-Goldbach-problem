"""Rational certificates for reciprocal prime moments from power sums of degree at most four.

All large endpoints are physical cutoffs. Only the primes at most 53 enter the
signed divisor formula. No list of the primes in the intervals is computed.
"""
from functools import cache
from fractions import Fraction as Q
from math import comb, isqrt

small=tuple(n for n in range(2,54) if all(n%p for p in range(2,isqrt(n)+1)))
thresholds={1:3,2:5,3:7,4:11,5:13,6:17,7:19,8:23,9:29,10:31,11:37,
            12:41,13:43,14:47,15:53,17:61,22:83,36:157,46:211,58:277,
            75:383,96:509,157:929,201:1231,329:2213,421:2917}
wheel_divisors=[(1,1)]
for p in (2,3,5,7,11,13):
    wheel_divisors += [(p*d,-sign) for d,sign in wheel_divisors]


@cache
def powers(x):
    """Vector of sums of n^j for 1 <= n <= x, j <= 4."""
    t=x*(x+1)//2
    return x,t,t*(2*x+1)//3,t*t,t*(2*x+1)*(3*x*x+3*x-1)//15


@cache
def wheel(x):
    result=[0]*5
    for d,sign in wheel_divisors:
        if d>x:continue
        for j,s in enumerate(powers(x//d)):
            result[j]+=sign*d**j*s
    return tuple(result)


@cache
def rough(x):
    """Power sums of primes above 53, including the unit for differencing."""
    assert 53<=x<=2917
    result=list(wheel(x))
    # 17^3>2917. Every composite surviving the wheel is a semiprime;
    # its least prime p is one of ten numbers between 17 and 53.
    for p in small:
        if 13<p<=isqrt(x):
            for j,(before,after) in enumerate(zip(wheel(p-1),wheel(x//p))):
                result[j]-=p**j*(after-before)
    for j in range(5):
        result[j]-=sum(p**j for p in small if 13<p)
    return tuple(result)


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def times(p,q):
    result=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            result[i+j]+=x*y
    return result


@cache
def moments(left,right):
    """Bound sum of 1/(p-1), and of its square, for left < p <= right."""
    if left==right:return (Q(0),)*4
    if right-1>Q(3,2)*left:
        cut=3*left//2+1
        return plus(moments(left,cut),moments(cut,right))
    counts=tuple(b-a for a,b in zip(rough(left),rough(right)))
    if counts[0]==0:return (Q(0),)*4
    # Let t=p-1. Its range is [left,right-1].
    A,B=left,right-1
    if A==B:
        n=counts[0]
        return Q(n,A),Q(n,A),Q(n,A*A),Q(n,A*A)
    # Evaluate polynomials in t=p-1 with integer moments.
    sums=[sum(comb(j,i)*(-1)**(j-i)*counts[i] for i in range(j+1)) for j in range(5)]
    center=Q(A+B,2)
    # P(t)=(1-T5((A+B-2t)/(B-A))/T5((A+B)/(B-A)))/t.
    axis=[Q(A+B,B-A),Q(-2,B-A)]
    cheb0,cheb1=[Q(1)],axis
    for k in range(2,6):
        v=[2*x for x in times(axis,cheb1)]
        for i,x in enumerate(cheb0):v[i]-=x
        cheb0,cheb1=cheb1,v
    coeff=[-x/cheb1[0] for x in cheb1[1:]]
    first=sum(x*y for x,y in zip(coeff,sums))
    err=1/cheb1[0]
    # Q4(t)=sum_{j=0}^4 (j+1)(1-t/center)^j / center^2.
    base=[Q(1),-1/center]; power=[Q(1)]; second=Q(0)
    for j in range(5):
        second+=(j+1)*sum(x*y for x,y in zip(power,sums))/center**2
        power=times(power,base)
    radius=Q(B-A,A+B)
    err2=(6+5*radius)*radius**5
    return first/(1+err),first/(1-err),second/(1+err2),second/(1-err2)


@cache
def portion(left,right):
    """Split first at fixed endpoints so the log upper sum only needs counts."""
    assert 53<=left<=right<=2917
    cuts=sorted({left,right}|{p for p in thresholds.values() if left<p<right})
    total=(Q(0),)*4
    for l,r in zip(cuts,cuts[1:]):
        total=plus(total,moments(l,r))
    return total




def rank(x):
    return rough(x)[0]+len(small)-2 if x>=53 else sum(2<p<=x for p in small)


@cache
def positive_packet(left,right):
    """Use a common positive polynomial remainder for reciprocal moments."""
    if left==right:return (Q(0),)*4
    internal=[p for p in (*thresholds.values(),125) if left<p<right]
    if internal:
        cut=min(internal)
        return plus(positive_packet(left,cut),positive_packet(cut,right))
    a,b=left,right-1
    c=[y-x for x,y in zip(rough(left),rough(right))]
    n=c[0]
    if not n:return (Q(0),)*4
    m=[sum(comb(j,i)*(-1)**(j-i)*c[i] for i in range(j+1)) for j in range(5)]
    if n*m[2]==m[1]**2:
        t=Q(m[1],n)
        return n/t,n/t,n/t**2,n/t**2
    D=Q(6,a*a+4*a*b+b*b)
    C=(a+b)*D
    q=[1,-C,D]
    error=times(q,q)
    total=sum(v*u for v,u in zip(error,m))
    first=-sum(v*u for v,u in zip(error[1:],m))
    second=-sum(v*u for v,u in zip(times([1,2*C],error)[2:],m))
    assert total>=0 and C>0
    return first+total/b,first+total/a,second+(1+2*C*b)*total/b**2,second+(1+2*C*a)*total/a**2


if __name__=='__main__':
    assert all(rank(x)==i for i,x in thresholds.items())
    for a,b in ((53,509),(53,2917),(509,2917)):
        print(a,b,*(float(z) for z in portion(a,b)))
