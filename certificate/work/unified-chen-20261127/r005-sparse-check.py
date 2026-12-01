from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "our-proof-chen-source" / "certificate"))
from bounds import I, SCALE, Interval, as_text, exp, exp_times, log


def rat(x):
    return Q(str(x))


def top(i):
    return Q(i.hi, SCALE)


def bot(i):
    return Q(i.lo, SCALE)


def sqrt_top(x):
    assert x >= 0
    return Q(isqrt(x.numerator*SCALE**2//x.denominator)+1, SCALE)


def label_groups():
    primes = [i for i in range(2,252) if all(i % n for n in range(2,isqrt(i)+1))]
    starts = [11,13,17,19,23,47,109,151]
    ends = [11,13,17,19,43,107,149,251]
    ans = [[r,None,Q(0),Q(0)] for r in starts]
    v = Q(1)
    for idx,p in enumerate(primes):
        if p == 2:
            continue
        if p >= 11:
            group = next(j for j in range(8) if p <= ends[j])
            row = ans[group]
            g = Q(1,p-1)
            k = 3*rat(".7397")/(rat(".99889")*v)
            if row[1] is None:
                row[1] = k
            row[2] = max(row[2],k/(1-g))
            mean = sum((I(Q(1,2) if j in (0,4) else 1)*exp(-k/(1-g*j/4))
                        for j in range(5)),I(0))/4
            row[3] += top(mean)*(idx-3)
        v *= Q(p-2,p-1)
    return ans


def density(t,de,C):
    U,h,a = rat(".158")*201, rat("5.5"), Q(20)
    mu = U-rat("1.50")
    var = rat("1.01624")*(U**2+1)/2
    tail = top(exp_times(61*(1+t/2), U-t/2))
    sig = rat(".00136")*((mu+a)**2+var)+tail
    wheel_error = top(exp_times(C*(rat("1.01624")+a*top(exp(-U)))**2, 2*U-t))
    return ((de+rat(".0014"))*top(exp(-h))/2+C*top(exp(-t))
            +(de*((mu-a)**2+var)+sig+wheel_error)/(2*(t-h-a)**2))


def boxgeom(params,box,cap):
    M,b,J,K,U,V = params
    a,A,d,D,c,C,m,w = [
        (b,J,b,J,M,b,2,Q(1,4)), (b,J,J,K,M,b,1,Q(1,2)),
        (b,U,b,U,b,U,2,Q(1,6)), (b,U,U,V,b,U,1,Q(1,2))][box]
    start,end,L = a+d,min(cap,1-c),Q(200)
    def half(x):
        return max(Q(0),x)**2/2
    def area(t):
        return half(t-a-d)-half(t-A-d)-half(t-a-D)+half(t-A-D)
    def smallest_xy(t):
        x1,x2 = max(a,t-D), min(A,t-d)
        return min(x1*(t-x1),x2*(t-x2))
    ev = top(exp_times(rat(".24")*c*L,-c*L/2))
    result = Q(0)
    left = start
    while left < end:
        right = min(left+Q(1,40),end)
        active = (area(right)-area(left))/smallest_xy(left)
        boundary = min(A-a,D-d)/(3*L*a*d) if left>start else 0
        pair = active+boundary+rat(".0000001")
        y0,y1 = 1-right,1-left
        slo,shi = max(c,y0),min(C,y1)
        one = top(log(shi/slo))+ev if shi>=slo else 0
        if y0>c:
            one += top(exp_times(1/(5*L*c)+2*ev,-5*L*max(0,y0-C)))
        result += sqrt_top(m*pair*one)
        left = right
    return w*result


def row_cost(theta,params):
    theta = rat(theta)
    params = list(map(rat,params))
    eta = rat(".99889")
    def cap(cost):
        return 2*theta/eta-2*(cost+bot(log(3)))/201
    def geom(x):
        return sum(boxgeom(params,i,x) for i in range(4))
    one,many = Q(0),Q(0)
    de = Q(48,210)
    for r,minimum,maximum,mass in label_groups():
        if r<=19:
            de *= 1-Q(1,r)
        error = 8 if r==11 else 16 if r==13 else 32 if r==17 else 64
        d = min(rat(".053"),density(theta*200/eta-maximum,de,error))
        c = cap(minimum)
        one += mass*sqrt_top(d)*geom(c)
        # The smaller bound e>r is available. This formula uses e>=r.
        many += (mass*(top(exp(Q(1,2*(r-2))))-1)*sqrt_top(rat(".053"))
                 *geom(c-2*bot(log(r))/201))
    for mass,minimum,d,r in [
            (rat(".00022817"),3*bot(log(251)),rat(".053"),251),
            (Q(1,5000),bot(log(5000)),rat(".123"),11)]:
        c = cap(minimum)
        one += mass*sqrt_top(d)*geom(c)
        many += (mass*(top(exp(Q(1,2*(r-2))))-1)*sqrt_top(d)
                 *geom(c-2*bot(log(r))/201))
    # All three a<=.1. 6a/.7397 <= .6/.7397.
    factor = (top(exp_times(Q(6,10)/rat(".7397")*Q(5,2)*200**2*Q(201,200),
                            (theta/eta-Q(1,2))*200))*sqrt_top(Q(19,135)))
    for val in [one,many,one+many]:
        print(as_text(I(val*factor),upper=True,places=11),end=" ")
    print()


if __name__=="__main__":
    for theta,params in [
        (".466",[".1",".30",".45",".60",".35",".40"]),
        (".460",[".0925",".305",".45375",".6025",".3475",".39"]),
        (".462",[".09",".305",".455",".605",".3475",".39"])]:
        row_cost(theta,params)
