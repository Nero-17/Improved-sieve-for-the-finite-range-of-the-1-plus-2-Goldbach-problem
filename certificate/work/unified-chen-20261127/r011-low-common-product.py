"""The frozen ordinary menus with one small-prime product and a collision bound."""
from fractions import Fraction as Q
from importlib import import_module
from functools import cache
from math import comb,factorial
from contextlib import ExitStack,contextmanager
from unittest.mock import patch
import sys

windows=import_module('r010-unified-window')
review=import_module('r010-unified-window-review')
d=windows.core
loc=d.local
m=d.m
I=d.I
lower=m.lower
upper=m.upper


@cache
def small_products(lo,hi,k,degree):
    # k=0 is the principal polynomial, k=1,2 are absolute-character jets.
    val=[m.unit]+[m.zero]*degree
    for p in loc.paper.small:
        if not lo<p<=min(179,hi):continue
        g=Q(1,p-1)
        atom=(I(g),I(0),I(0)) if k==0 else (I(1-k*g),(1-g)*d.log(p),I(0))
        for j in range(degree,0,-1):
            val[j]=m.add(val[j],m.times(val[j-1],atom))
    return val


def pr(x,j):
    z=I(1)
    for _ in range(j):z*=x
    return z


def physical_mean(head,inner,outer,orders,top_tail,drift=None):
    assert drift is None
    if len(orders)==1:
        small=[w[0] for w in small_products(head,179,0,5)]
        coef=[sum(((-1)**(i+j)*small[i] for i in range(6-j)),I(0)) for j in range(6)]
        s=179
    else:
        u=m.signed(head,inner,max(orders))
        small=[w[0] for w in small_products(inner,179,0,len(orders)-1)]
        cuts=[sum(((-1)**i*u[i] for i in range(deg+1)),I(0)) for deg in orders]
        coef=[sum(((-1)**(i+j)*small[i]*cuts[i+j] for i in range(len(orders)-j)),I(0))
              for j in range(len(orders))]
        s=max(179,inner)
    _,Sk,Qk=loc.moments(s,2971)
    A,B=top_tail
    S=Sk+loc.bounds(A,B)
    P=Qk+loc.bounds(0,B/2971)
    half=Q(1,2)*(upper(S)+lower(S))
    series=[coef[j]/factorial(j) for j in range(len(coef))]
    loss=I(0)
    for j in range(2,len(coef)):
        series[j-2]-=coef[j]*comb(j,2)*P/factorial(j)
        if j>=3:
            cap=comb(comb(j,2),2)*upper(P)*upper(S)**(j-3)/(s*factorial(j))
            loss+=coef[j]*loc.bounds(0,cap)
    center=sum((x*half**j for j,x in enumerate(series)),I(0))
    derivative=I(0)
    for j in range(len(series)-1,0,-1):derivative=derivative*S+j*series[j]
    if '--horner' in sys.argv:
        independent=I(0)
        for x in reversed(series):independent=independent*S+x
        return m.volume(head)*(independent+loss)
    return m.volume(head)*(center+derivative*(S-half)+loss)


def physical_spectrum(small,theta_mode):
    @cache
    def block(lo,hi,k):
        if hi<=2971:return small(lo,hi,7,False,k),m.scalar(lo,hi)[1]
        x=max(179,lo)
        n=review.central.s.rank_bounds(hi)[1]-m.rank(x)
        Plo,Phi=review.central.s.large_mass(hi)
        S=loc.moments(x,2971)[1]
        v=1-k*(lower(S)+Plo)/n
        W=I(hi)-d.log(2)-review.central.s.theta_lower(x)
        smallpart=small_products(lo,179,k,7)
        remote=[m.unit]+[(I(comb(n,j)*v**j),comb(n,j)*Q(j,n)*v**(j-1)*W,I(0)) for j in range(1,8)]
        jets=[tuple(sum(z,I(0)) for z in zip(*(m.times(smallpart[j-i],remote[i]) for i in range(j+1))))
              for j in range(8)]
        return jets,m.scalar(lo,2971)[1]+Phi

    @cache
    def form(head,inner,outer,orders):
        groups=[]
        for k in (2,1):
            h,s=block(head,inner,k)
            t,u=(block(inner,outer,k) if inner!=outer else ([m.unit]+[m.zero]*7,0))
            groups.append((h,t))
        acc=m.zero
        for j,deg in enumerate(orders):
            for i in range(deg+1):
                weight=2*max(0,int(i<deg)*s+int(j+1<len(orders) and i<=orders[j+1])*u-1)
                acc=m.add(acc,m.add(m.times(groups[0][0][i],groups[0][1][j]),
                                     m.coeff(weight,m.times(groups[1][0][i],groups[1][1][j]))))
        V=2**m.rank(head)*m.volume(head)
        return upper(V*acc[0]),upper(V*(acc[1]+acc[0]*d.log(loc.small_prefix(m.rank(head))[3])/2))
    return form


def remote_mark(lo,hi,mu,style):
    if style=='flat':return (loc.paper.ranks(hi)-loc.paper.ranks(lo))*d.log(hi)
    if style=='one':return loc.upper_logsum(lo,hi)-mu*d.log(lo+1)
    if style.startswith(('chord','flat','tan')):
        cuts=() if style in ('chord','tan') else ((661,) if style.endswith('661') else windows.prefixes)
        points=sorted({lo,hi,*(p for p in cuts if lo<p<hi)})
        total=I(0)
        for x,y in zip(points,points[1:]):
            n=loc.paper.ranks(y)-loc.paper.ranks(x)
            if not n:continue
            if n==1 or style.startswith('flat'):total+=n*d.log(y);continue
            r=Q(x+1,y)
            s=loc.paper.paper_prefix(y,1)-loc.paper.paper_prefix(x,1)
            if style.startswith('tan'):total+=n*(d.log(y)+r)-(x+1)*s
            else:total+=n*d.log(x+1)+d.log(1/r)*(n-(x+1)*s)/(1-r)
        return total
    return loc.tagged_sum(lo,hi,False)


@contextmanager
def pricing(_cuts=(),*,kind='double',marks='one'):
    @cache
    def column(lo,hi,k,degree):
        finite=small_products(lo,hi,k,degree)
        lo=max(179,lo)
        if hi<=lo:return finite
        n,S,P=loc.moments(lo,hi)
        assert n>0
        tail=[m.unit]
        for j in range(1,degree+1):
            if j>n:
                tail.append(m.zero);continue
            if k==0:
                v=pr(S,j)
                sub=comb(j,2)*pr(S,j-2)*P if j>=2 else I(0)
                top=v if kind=='single' and j>=3 else v-sub
                if kind=='compact' and j>=3:
                    top+=comb(comb(j,2),2)*pr(S,j-3)*P/lo
                if kind=='double':
                    if j>=3:top+=3*comb(j,3)*pr(S,j-3)*P/lo
                    if j>=4:top+=3*comb(j,4)*pr(S,j-4)*P*P
                ce=loc.bounds(max(Q(),lower(v-sub))/factorial(j),upper(top)/factorial(j))
                tail.append((ce,I(0),I(0)))
            else:
                mean=1-k*lower(S)/n
                mass=comb(n,j)*mean**j
                mark=comb(n,j)*Q(j,n)*mean**(j-1)*remote_mark(lo,hi,S,marks)
                tail.append((I(mass),mark,I(0)))
        return [tuple(sum(v,I(0)) for v in zip(*(m.times(finite[j-i],tail[i]) for i in range(j+1))))
                for j in range(degree+1)]
    with loc.pricing(),ExitStack() as stack:
        stack.enter_context(patch.object(m,'signed',lambda lo,hi,J:[x[0] for x in column(lo,hi,0,J)]))
        stack.enter_context(patch.object(m,'marked',lambda lo,hi,J,weighted,k:column(lo,hi,k,J)))
        yield


def lower_rows(method):
    selected=windows.lower
    rows=[selected.shapes(v[4]) for v in d.grid.parameters]
    old=d.fixed_shapes
    with method(),patch.object(d.grid,'supports',rows),patch.object(d,'fixed_shapes',lambda *a:old(*a,original_clipping=False)):
        for j in range(5):
            l,r,z,b=map(Q,d.grid.parameters[j][:4])
            c,h=d.grid.parameters[j][4:]
            gates,ends=d.ordinary(l,r,b,c,h,j,Q('1.416'))
            sw1,sw2,sq=map(Q,d.grid.charges[j])
            if j==2:
                assert ends[0]<ends[1] and sw1>sw2
                net=ends[0]-sw1-sq-Q('1e-12')
            elif j==4:
                assert ends[0]>ends[1] and sw1<sw2
                net=ends[1]-sw2-sq-Q('1e-12')
            else:
                net=lower(loc.paper.z.outer.mixed(l,r,ends,[I(sw1),I(sw2)],sq))
            print(l,r,'ends',*[float(x) for x in ends], 'net',float(net),'smallest gate',gates[0])
    with patch.object(windows.hermite,'prices',method):
        n,sh=windows.low(windows.three_rules(),out=True,early=1)
        if '--central' in sys.argv:
            def switched(l,L):
                if l<105:return Q('.2089453831')+(Q('.2039548907')-Q('.2089453831'))*(L-90)/15
                return Q('.2014851661')+(Q('.2010825331')-Q('.2014851661'))*(L-105)/3
            with ExitStack() as s:
                s.enter_context(patch.object(review.central,'sw',switched))
                if '--pool' in sys.argv:
                    s.enter_context(patch.object(review.central,'dep_mean',physical_mean))
                if '--all-spectra' in sys.argv:
                    s.enter_context(patch.object(review,'spectral_prices',physical_spectrum))
                return review.run('central', 'dusart','prefix','1','--details' in sys.argv,'prefix','1',windows.three_rules())


if __name__=='__main__':
    if len(sys.argv)==1:
        sys.argv.extend(('--tanall','--central','--pool','--all-spectra','--details'))
    kind='single' if '--single' in sys.argv else ('double' if '--two' in sys.argv else 'compact')
    tags=[v[2:] for v in sys.argv if v[2:] in ('flat','split','chord','chord661','chordall','flat661','flatall','tan','tan661','tanall')]
    marks=tags[0] if tags else 'one'
    values=lower_rows(lambda *args:pricing(kind=kind,marks=marks))
    if kind=='compact' and marks=='tanall' and {'--central','--pool','--all-spectra'}<=set(sys.argv):
        expected=map(Q,('.002520548104','.002934462074','.003159427951',
                        '.002581787128','.001177873053','.000807432086'))
        assert all(value>bound for value,bound in zip(values,expected,strict=True))
