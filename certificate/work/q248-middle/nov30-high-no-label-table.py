"""A single high L row with analytic ordinary labels and no pairs above 4603."""
from importlib import import_module
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
common=import_module("nov30-high-one-range-probe")
B=common.B
a=common.a


def square():
    l,h=90,108
    wheel=import_module("nov30-small-square-wheel-review")
    assert min(wheel.small_lower(r) for r in (220,835))>wheel.F("2.4516")
    assert max(wheel.mass_upper(r) for r in (220,835))<wheel.F(".15063")
    eps=2*(-90*a/2).exp()/(90*a)
    k=B("3.562144835")*B(".741")*(1-eps)/(B(3)/8)
    k108=B("3.562144835")*B(".741")*(1-2*(-108*a/2).exp()/(108*a))/(B(3)/8)
    slope=B(".28376892310")
    sign=k*slope-2
    assert sign.hi<0 and k.lo>B("6.96779").hi
    shift=B(".57721566490")+B(2).log()+B(3).log()/2+B(5).log()/4
    beta=B("1.46")
    assert (slope*(B(835).log()+shift)-B(".258493")).lo>B("2.28").hi
    want=B(".485645")
    assert (B(l).log()-2*beta.log()-(B(".5")-want)*l).hi<B("2.4516").lo
    assert (1/B(l)-(B(".5")-want)).hi<0
    assert k.lo>B("7.0142").hi
    def m(L):
        return B(L)*(B(1)/4-common.d/2)+beta.log()-B(L).log()/2
    W=lambda L:m(L)-a*L
    q=lambda w:w-1+(-w).exp()
    v=(q(W(h))-q(W(l)))/(h-l)
    u=q(W(l))-l*v
    assert u.hi<0 and W(l).lo>0 and W(h).hi<B(7).log().lo
    assert (B(1)/40-1/(2*B(h))).hi < (a/2*(W(l).exp()-1)).lo
    rmin=beta*(B(l)*(B(1)/4-B(65)/384)-B(l).log()/2).exp()
    assert rmin.lo>220 and (a*l).exp().lo>835
    values=[]
    for L in (l,h):
        loss=((v+u*(2/B(99)-B(L)/99**2))/a
              +eps*(1-(-W(l)).exp())+1/((90*a).exp()-2))
        # The chord of m (with its negative multiplier), and the tangent to
        # -log L, both give affine minorants for the cross-multiplied surplus.
        gain=(k108-k)*(L-l)/(h-l)*B("2.28")
        level=(B(".5")+(sign*m(L)+k*(slope*shift-B(".258493"))+gain+2*beta.log()
                       -B(99).log()-B(L-99)/99-k*loss)/L)
        values.append(level)
    assert min(v.lo for v in values)>want.hi
    return values


def check():
    for z in square():
        print("analytic square level",z.lo)
    assert (108*a).exp().hi<10**8
    # Constrain the data source so an accidental table above 4603 is detected.
    orig=common.rs.harmonic_table
    from unittest.mock import patch
    def limited(h):
        assert h==90
        p,H=orig(h)
        assert p[-1]==4603
        return p,H
    with patch.object(common.rs,"harmonic_table",side_effect=limited):
        common.state.cache_clear()
        for L,price in [(90,".00005020548787"),(108,".00011223861450")]:
            ordinary=common.certificate(L,94,94,True,90,".485645",True,3)[0]
            t=B(L)-90
            new_two=(common.f.switched(B(L),2)+B(".000046381")
                     +B(".000296")*(-B(".0141")*t).exp()-B(".000654")*(-B(".105")*t).exp())
            assert (ordinary-new_two).lo>B(price).hi
            print(L,"two exponentials, no extra ordinary saving",ordinary.lo,new_two.hi,
                  (ordinary-new_two).lo)
        for L,price in [(90,".0003285003"),(108,".0003307870")]:
            ordinary,switched,charges=common.certificate(L,95,96,True,90,".48559003",True,3)
            gap=ordinary-switched
            assert gap.lo>B(price).hi
            print(L,"ordinary",ordinary.lo,"switched",switched.hi,"net",gap.lo)
        base=common.certificate(90,93,93,True,90,".48559003",True,3)[2][2]
        assert base.lo>B(".001").hi
        for L in (90,108):
            ordinary=common.certificate(L,93,93,True,90,".48559003",True,3)[0]
            t=B(L)-90
            old_three=common.f.switched(B(L),3)+B(".000046381")
            new_two=(common.f.switched(B(L),2)+B(".000046381")
                     +B(".000296")*(-B(".0141")*t).exp()-B(".000654")*(-B(".105")*t).exp())
            saved=B(".001")*(1-B(90)/L)
            assert (ordinary-old_three).lo>B(".00002861").hi
            assert (ordinary+saved-new_two).lo>B(".00001060").hi
            print(L,"three exponentials",(ordinary-old_three).lo,
                  "two exponentials",(ordinary+saved-new_two).lo)


if __name__=="__main__":
    check()
