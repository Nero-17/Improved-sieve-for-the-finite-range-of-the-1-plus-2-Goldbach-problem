"""A positive two-denominator conductor sum for radii larger than the endpoint probe."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import combinations
from math import prod

exact=import_module("r015-one-switch-moments")
engine,B,I,sqrt=exact.engine,exact.B,exact.I,exact.sqrt
scale=10**16


def up(x):
    return (x.numerator*scale+x.denominator-1)//x.denominator


def tag(n):
    return (n**4).bit_length() if n>1 else 0


@cache
def raw_groups(R):
    # In each term the original squarefree N-coprime r,j,u,v are pairwise
    # coprime. Dropping this restriction only adds nonnegative entries.
    least=list(range(R+1))
    for p in range(2,int(R**.5)+1):
        if least[p]==p:
            for n in range(p*p,R+1,p):
                if least[n]==n:least[n]=p
    atoms=[]
    entries=[None]*(R+1)
    G=0
    for n in range(1,R+1):
        m=n; factors=[]
        while m>1:
            p=least[m]
            if p<=7 or m%(p*p)==0:break
            factors.append(p);m//=p
        if m>1:continue
        h=Q(1,prod(p-2 for p in factors))
        spacing=prod((Q(2*p-3,p*(p-2)) for p in factors),start=Q(1))
        jscale=prod((Q(p-3,p-2) for p in factors),start=Q(1))
        G+=h.numerator*scale//h.denominator
        entries[n]=(tag(n),len(factors),up(h),up(spacing),up(jscale))
        atoms.append(n)
    groups=defaultdict(lambda:[0,0])

    @cache
    def pairs(x):
        terms=defaultdict(lambda:[0,0])
        for n in atoms:
            if n>x:break
            k,o,_,d,_=entries[n]
            terms[k,o][0]+=1
            terms[k,o][1]+=d
        pairs=defaultdict(lambda:[0,0])
        for (k,o),(s,t) in terms.items():
            for (k2,o2),(v,w) in terms.items():
                pairs[k+k2,o+o2][0]+=s*v
                pairs[k+k2,o+o2][1]+=t*w
        return pairs

    for r in atoms:
        for j in atoms:
            if r*j>R:break
            k,o,_,d,mark=entries[j]
            weight=entries[r][2]*mark
            for (k2,o2),(v,w) in pairs(R//(r*j)).items():
                g=groups[k+k2,o+o2]
                g[0]+=weight*v
                g[1]+=weight*d*w
    final=defaultdict(lambda:[0,0])
    for length in range(4):
        for hset in combinations((3,5,7),length):
            k=tag(prod(hset))
            e=up(prod((Q(2*p-3,p*(p-2)) for p in hset),start=Q(1)))
            for (j,n),(v,w) in groups.items():
                if j+k==0:continue
                g=final[j+k,n+length]
                g[0]+=v
                g[1]+=w*e
    return I(Q(G,scale)),[(k,I(Q(s,scale**2)),I(Q(t,scale**6))) for (k,_),(s,t) in final.items()]


def price(L,R,fall=1):
    L=Q(str(L));a,c,b=Q(3,32),Q(31,96),Q(65,192)
    G,groups=raw_groups(R)
    V=engine.cut(a*L)[2]
    pref=3*I(L)*I(Q(5,16))/(2*V)*(-I(L)/2).exp()*B(".25457")/(G*G)
    edges=a,(a+2*(1-2*c))/3,1-2*c
    out=[]
    for xi,eta in zip(edges,edges[1:]):
        hat=exact.kernel(L,xi,c,b,fall)
        keys={k for k,_,_ in groups}
        upper={k:sqrt(exact.fourth_at(k*B(2).log()/4,hat)) for k in keys}
        space=I(eta*L).exp()/2
        assert (2*(-I(eta*L)/2).exp()/I(eta*L)+B(".000222")).hi<B(".002").lo
        amount=sum((upper[k]*sqrt(s*(s+space*t)) for k,s,t in groups),B(0))
        out.append(pref*sqrt(I(eta/xi).log()+B(".002"))*amount)
    return out,G


if __name__=="__main__":
    from sys import argv
    for arg in argv[1:]:
        L,radius=arg.split(",")
        amounts,g=price(L,int(radius))
        print(L,radius,g.lo,*[p.hi for p in amounts],sum(amounts,B(0)).hi,flush=True)
