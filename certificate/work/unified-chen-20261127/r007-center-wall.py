"""Directed integral of the finite-head improvement on the common central band."""
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'our-proof-chen-source'/'certificate'))
from bounds import I, SCALE, exp, log, as_text


def ordinary_gain(left, right, exact_two=False, jensen=False, tangent_at=None, include17=False):
    assert 80 <= left <= right
    a, cut, normal = map(Q, ['.09375','.2625','.481'])
    turn = normal-3*a
    s_first, s_last = (normal-a)/a, (normal-cut)/a
    head = Q(5,16)
    volume = I('.740') if left>=120 else I('.741')*(1-2*exp(-a*left/2)/(a*left))
    T = head*a*right/Q(volume.lo,SCALE)
    if exact_two:
        T*=Q(33,40)
        if include17:
            T*=Q(15,16)
        assert T>=1
    tangent_factor=Q(1) if tangent_at is None else Q(right*(2*tangent_at-right),tangent_at**2)
    t = s_first-3
    v = t/(2+t)
    integral = sum(Q(2,n)*sum(Q(1,j) for j in range(1,n,2))*v**n for n in range(2,11))
    integral += v**11/(1-v)
    low = a/turn*(Q('3.56214')/3-Q('3.56216')*(1+integral)/s_first)
    root_gain = I(0)
    if jensen:
        ordinary=import_module('r007-head-ordinary-main')
        b=ordinary.B
        f_end=ordinary.root(normal)
        upper_start=2*ordinary.eg/ordinary.point(s_first)*(1+ordinary.integral_I(s_first-3))
        mass=ordinary.point(a)*(2*ordinary.eg/3-upper_start)
        moment=ordinary.point(a)*(ordinary.point(turn)*2*ordinary.eg/3-ordinary.point(a)*upper_start
                 -ordinary.point(a)*(ordinary.point(s_first+1)*f_end-2*ordinary.eg*b(3).log()))
        assert mass.lo>0 and moment.lo>0
        low=Q((mass*mass/moment).lo)
        root_derivative=(upper_start-f_end)/ordinary.point(s_first+1)
        root_value=Q('.36')*tangent_factor*Q(root_derivative.lo)/T-Q('.000014')*T*T
        if tangent_at is not None:
            assert root_value>0
        root_gain=I(max(Q(0),root_value))
    def primitive(x):
        return log(x/(normal-x))/normal**2+Q(1,1)/(normal*(normal-x))
    high = Q('3.56214')*a**2*(primitive(cut)-primitive(turn))
    # On the entire window h is increasing in log q.
    # Up to 8 log 10 the harmonic error is positive and at most 2 exp(-v/2)/v.
    # Beyond this point both signed errors have absolute value at most .000222.
    harmerr = I('.000865') if left>=120 else I('.000222') + max(
        I('.000222'), 2*exp(-a*left/2)/(a*left), key=lambda item:item.hi)
    missing = I(1)/(a*(exp(a*left)-1))
    upper_harm = log(cut/a)+harmerr+I(1)/(exp(a*left)-1)
    gain = Q('.36')*tangent_factor/(2*T)*(low+high-(harmerr+missing)*Q('3.56216')/s_last**2)
    gain -= Q('.000014')*T**2*upper_harm/2
    return gain+root_gain


def verify(left, right):
    gain = ordinary_gain(left, right)
    switch,head=Q('.45'),Q(5,16)
    Ts = head*Q('.158')*right/Q('.740')
    ss = switch/Q('.158')
    reduction = Q('.36')/(ss*Ts)-Q('.000014')*Ts**2*ss/Q('3.56214')
    old_bound, other = Q('.179547953'), Q('.005044134')+Q('.00000002')
    new_switch = old_bound - reduction*(old_bound-other)
    print(left,right,as_text(gain,False,10),as_text(I(reduction),False,10),
          as_text(I(new_switch),True,10))
    if (left,right)==(120,125):
        assert gain.lo > I('.0074').hi
        assert new_switch < Q('.1771')
        print('net',as_text(I('.17123658')+gain-new_switch,False,10))


if __name__ == '__main__':
    verify(120,125)
    verify(120,140)
    verify(140,155)
    for left in (100,105):
        print('ordinary finite-head gain',left,120,as_text(ordinary_gain(left,120),False,10))
        print('two primes, Jensen and root',left,120,as_text(ordinary_gain(left,120,True,True),False,10))
        print('three primes, Jensen and root',left,120,
              as_text(ordinary_gain(left,120,True,True,include17=True),False,10))
