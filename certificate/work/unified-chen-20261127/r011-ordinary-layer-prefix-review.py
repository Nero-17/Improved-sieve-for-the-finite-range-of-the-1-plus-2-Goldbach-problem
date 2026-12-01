"""Reordered counts of single primes and marked triples in the ordinary Rosser distribution."""
from fractions import Fraction as Q
from math import isqrt
from importlib import import_module

B=import_module('r005-center-ramp-check').Bound
def bd(x):return B(x.numerator)/x.denominator if isinstance(x,Q) else B(x)
def smallest(x,y):return B(min(x.lo,y.lo),min(x.hi,y.hi))
def P(x):return (1+B('1.2762')/x)/x
def cosh(x):return (x.exp()+(-x).exp())/2
a,c=B(3)/32,B(21)/80
primes=[p for p in range(2,252) if all(p%j for j in range(2,isqrt(p)+1))]
bins=(11,13,17,19,23,31,43,67,107,167,251)
printed=[(B(m)/1000000,B(d),B(j)) for m,d,j in (
    ('584.42','7.901','1.26709'),('488.68','8.619','1.34402'),
    ('367.93','9.194','1.40284'),('279.49','9.734','1.45547'),
    ('210.49','10.198','1.49895'),('299.94','10.940','1.53343'),
    ('278.46','11.823','1.59272'),('246.23','12.947','1.66164'),
    ('193.09','14.378','1.74286'),('96.15','15.588','1.84094'),
    ('58.16','16.760','1.91740'))]


def groups(cuts):
    product,seen,recip=Q(1),Q(0),Q(0)
    group=[];out=[]
    for rank,p in enumerate(primes,1):
        recip+=Q(1,p)
        if p>=11:
            g=Q(1,p-1)
            A=3*B('.7397')/(B('.9987')*bd(product))
            M=rank-4-2*min(1,seen)
            m=bd(M)*(-A).exp()*(1-(-A*bd(g)).exp())/(A*bd(g))
            group.append((m,A/bd(1-g),recip));seen+=g
            if p in cuts:
                out.append((sum((x[0] for x in group),B(0)),B(max(x[1].hi for x in group)),bd(group[0][2])))
                group=[]
        if p>2:product*=1-Q(1,p-1)
    assert not group
    return out


def parameters(l,theta):
    k=B('.9987') if l==155 else 1-2*(-a*l/2).exp()/(a*l)-B('.000221635')
    return B(theta)/k


def single(l,t):
    w=(t-c)*l/3
    return 3*(-w).exp()*P(w)*(P(w)+(-w).exp())*((-c*l/6).exp()+P(c*l/2))/2


def large(l,h,theta,sharper=False):
    v=B(251).log();nu=B(theta)-3*a; kappa=a*B('.0013').exp()/v
    # f(x)=1/[x^2 log^2 x]. Partial summation against theta.
    ratio=B(1)
    if sharper=='step':
        ratio=1-B(-1).exp()*(1-(v/(v+1))*(v/(v+1)))
    elif sharper:
        ratio=1-(1-(v/(v+2))*(v/(v+2)))*(1-B(-2).exp())/2
    W=(1+B('1.2762')/v)*(B('1.002')*(1+ratio)-B(232)/251)/(251*v*v)
    square=B(1) if h is None else 1-1/(kappa*h)
    return W*((-nu*l/2).exp()+kappa*square*square/2*(B('1.002')/nu*(1+1/(nu*l-4))+1/(2*a)))


def pieces(l,h,theta,weights,forever=False,threshold=None):
    t=parameters(l,theta)
    w=(t-c)*l/3; v=a*l
    assert w.hi<v.lo and (3*(t-c)/3-2*a).lo>0
    delta=B('.000222') if l==155 else 2*(-a*h/2).exp()/(a*h)
    parts=[B(0) for _ in range(3)]
    for i,(m,d,j) in enumerate(weights):
        U=t*l-d;ell=U-2*v-4
        S=(a*h).log()+B('.261498')+delta-j
        assert (ell-v).lo>0 and S.lo>0
        root=((3*a-t)*l+d).exp()*P(v)*P(v)*P(v)/6
        low=B(-4).exp()*P(ell)*P(v)*P(v)/4
        parts[0]+=m*(root+low+(-U/2).exp())
        parts[1]+=m*(B('1.002')/U*(1+1/(U-4))+1/(2*v))*(cosh(S)-1-S*S/2)
        triangle=(d-w).exp()*P(w)*P(w)*(3-2*(w-v).exp())
        pair=S*S*(B('1.5') if forever else 1)
        limit=smallest(pair,triangle) if threshold is None else (triangle if primes[i+4]<=threshold else pair)
        parts[2]+=m*limit/(4*ell)
    return parts


def print_rows():
    exact=groups(bins)
    for (m,d,j),(mb,db,jb) in zip(exact,printed):
        assert m.hi < mb.lo and d.hi < db.lo and j.lo>jb.hi
    for l,h,theta,cap in ((108,120,'.475','59.142655'),(120,140,'.477','59.044084'),
                          (140,155,'.477','53.530787'),(155,155,'.477','50.393545')):
        t=parameters(l,theta)
        parts=pieces(l,h,theta,printed)
        s=single(l,t); tail=large(l,h,theta,'step'); total=sum(parts,s+tail)
        print('printed',l,*(f'{float(x.hi)*1e6:.8f}' for x in (*parts,s,tail,total)))
        assert total.hi<(B(cap)*B('1e-6')).lo
        if l==155:
            parts=pieces(l,l,theta,printed,True)
            tail=large(l,4600,theta,'step')
            print('printed uniform 155',*(f'{float(x.hi)*1e6:.8f}' for x in (*parts,s,tail,sum(parts,s+tail))))
            assert sum(parts,s+tail).hi < B('60.4e-6').lo
            first,second=B(0),B(0)
            for m,d,j in printed:
                U=t*l-d
                S=(a*l).log()+B('.261498')+B('.000222')-j
                D=B('1.002')/U*(1+1/(U-4))+1/(2*a*l)
                assert S.lo>1
                first+=m*D*((S.exp()-(-S).exp())/2-S)
                second+=m*D*(cosh(S)-1)
            growth=first-parts[1]
            curvature=second-3*first+2*parts[1]
            assert growth.hi<B('60.378e-6').lo and curvature.hi<B('-11.636e-6').lo
            arbitrary=sum(parts,s+large(l,None,theta,'step'))
            assert arbitrary.hi<B('53.618e-6').lo
            print('all rho',*(f'{float(x.hi)*1e6:.8f}' for x in (arbitrary,growth,curvature)))
    grids={'eleven':bins,'individual':primes[4:]}
    for name,cuts in grids.items():
        weights=groups(cuts)
        for l,h,theta in ((108,120,'.475'),(120,140,'.477'),(140,155,'.477'),(155,155,'.477')):
            t=parameters(l,theta)
            parts=pieces(l,h,theta,weights)
            tail=large(l,h,theta)
            one=single(l,t)
            cost=sum(parts,tail+one)
            print(name,l, 'per million',*[round(float(x.hi)*1e6,5) for x in (*parts,one,tail,cost)],flush=True)
            if l==155:
                parts=pieces(l,l,theta,weights,True)
                print(name,'uniform high intercept',float(sum(parts,one+large(l,4600,theta)).hi)*1e6)


if __name__=='__main__':print_rows()
