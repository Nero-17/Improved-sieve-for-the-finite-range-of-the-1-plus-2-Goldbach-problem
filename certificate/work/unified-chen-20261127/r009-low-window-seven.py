"""Seven physical upper weights; a common binomial bound for both absolute spectra."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import comb,prod
from unittest.mock import patch

s=import_module('r009-low-window-sparse')
env,b,m,I=s.env,s.b,s.m,s.I
rows=((7,53,359,(6,5,2)),(5,23,359,(6,5,2)),(5,13,313,(6,5,2)),
      (11,17,167,(4,3,0)),(7,13,89,(4,3,0)),(5,11,41,(4,3,0)),(5,5,19,(4,1,0)))


@cache
def maclaurin(h,i,J,w,k):
    """Value and first derivative at zero for ordinary local products."""
    assert not w and k in (1,2)
    n=m.rank(i)-m.rank(h)
    if not n:return [m.unit]+[m.zero]*J
    power=Q(1)-k*m.scalar(h,i)[0]/n
    tags=sum(((1-Q(1,p-1))*b.log(p) for p in env.ordinary.small if h<p<=i),I(0))
    if i>179:
        _,part,_=env.ordinary.local(max(179,h),i)
        tags+=part
    out=[m.unit]
    for j in range(1,J+1):
        out.append((I(comb(n,j)*power**j),comb(n,j)*Q(j,n)*power**(j-1)*tags,I(0))
                   if j<=n else m.zero)
    return out


def check(rough=True,automatic=True,show=True,geometry=False):
    original=b.abc
    def abc(h,i,j,d):
        if d==(5,) or not rough:return original(h,i,j,d)
        with patch.object(m,'marked',maclaurin):
            return original.__wrapped__(h,i,j,d)
    with patch.object(b,'abc',abc):
        s.rows=rows
        s.prices=[tuple(b.rounded(y) for y in (m.upper(p),a,c)) for p,a,c in (abc(*r) for r in rows)]
        if automatic:
            speed,gates,active,_=env.envelope(rows,s.prices,s.l,s.r,s.beta,s.cap)
            assert tuple(active)==rows
        else:
            speed=Q('.48')
            gates=([3000,60000,300000,2000000,20000000,150000000] if geometry else
                   [2700,56000,330000,2100000,18000000,150000000])
        o,net=s.verify(tuple(range(7)),gates,speed)
        n=m.rank(359);count=n-40
        theta=b.log(prod(env.ordinary.small))+count*b.log(Q(count)/m.upper(env.ordinary.moment(359,1)-env.ordinary.moment(179,1)))
        _,a,c=s.prices[0]
        refund=(a*theta+c*n)/2
        assert m.upper(refund)<abc(7,359,359,(5,))[2]
        o=[w+6*b.sigma*b.exp(-t/2)*refund/env.ordinary.volume(359) for t,w in zip((s.l,s.r),o)]
        net2=env.ordinary.z.outer.mixed(s.l,s.r,[m.lower(w) for w in o],[I(w) for w in s.sw],s.square)
        if show:print('Maclaurin',rough,'envelope',automatic,'gates',gates,'ordinary',
                      *[env.ordinary.as_text(w,False,12) for w in o],
                      'net before / after refund',env.ordinary.as_text(net,False,12),
                      env.ordinary.as_text(net2,False,12),flush=True)
        return o,net2


if __name__=='__main__':
    for rough in (False,True):
        for automatic in (False,True):check(rough,automatic)
