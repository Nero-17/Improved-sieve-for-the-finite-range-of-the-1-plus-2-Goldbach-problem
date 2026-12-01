"""Refit the ordinary physical shapes using the existing low-window estimates."""
from functools import cache
from fractions import Fraction as Q
from importlib import import_module
from itertools import combinations
from math import exp,log

delete=import_module('r009-low-window-delete')
d,m,b=delete.d,delete.m,delete.b
shared=(359,383,587,641,661,941,2971)
original=d.grid.supports
def nearest(vals,x):return min(vals,key=lambda u:(abs(u-x),u))


class Fit:
    def __init__(self,ix,allowed,head=None):
        self.ix=ix
        self.std=delete.Selection(ix,head=head)
        self.cap=self.std.cap
        self.small=tuple(x for x in d.local.paper.small if x<=self.cap)
        self.ends=self.small+tuple(x for x in allowed if 179<x<=self.cap)
        self.l,self.r,self.beta=map(float,(self.std.l,self.std.r,self.std.beta))
        self.scale=.6*exp(self.l/2);self.top=self.std.top
        self.v,self.vmain=self.std.volume,self.std.main_volume
        self.sigma=float(b.sigma)
        self.sa,self.sb,self.square=map(float,(self.std.sa,self.std.sb,self.std.square))
        self.forcing=tuple(self.root(c) for c in (self.l,self.r))

    def root(self,L):
        return self.std.root/self.vmain-6*exp(-L/2)*(2+self.sigma*self.std.rootmark/self.v)

    @cache
    def price(self,shape):
        h,i,t,digit=shape
        deg=tuple(map(int,str(digit)))
        if not(3<=h<=i<=t<=self.cap):return None
        for j,z in enumerate(deg):
            if j>m.rank(t)-m.rank(i):break
            d0=min(z,m.rank(i)-m.rank(h))
            if 1+m.rank(h)+d0+j>(11 if self.l<60 else 13):return None
            if float(m.upper(d.grid.b_log_head(h)))+d0*log(i)+j*log(t)+self.beta*self.r>= (51 if self.l<60 else 85):return None
        u,a,c=b.abc(h,i,t,deg)
        p,a,c=tuple(b.rounded(x) for x in (m.upper(u),a,c))
        refund=float(d.local.capped_refund(self.std.head,self.cap,a,c))
        p,a,c=map(float,(p,a,c))
        return p,a,c,(self.l+self.r)*a/8+c,refund

    def score(self,shapes):
        v=[self.price(u) for u in shapes]
        if any(p is None for p in v):return -1.
        if any(not(p[0]<q[0] and p[1]>=q[1] and p[2]>=q[2] and p[3]>q[3]) for p,q in zip(v,v[1:])):return -1.
        gates=[min(self.top,max(self.cap+i+1,round(self.scale*(q[0]-p[0])/(p[3]-q[3]))))
               for i,(p,q) in enumerate(zip(v,v[1:]))]
        if gates!=sorted(set(gates)) or gates[0]<157:return -1.
        bounds=[]
        base=v[0][0]*(self.std.tail-log(log(self.cap)))+v[-1][0]*self.std.error
        knots=[log(g) for g in gates]
        for u,p,q,h in zip(gates,v,v[1:],knots):
            base+=(q[0]-p[0])*(1.52/(u*h)+(.000222 if h+(self.r-self.l)/2>=log(1e8) else 0))
        for L,root in zip((self.l,self.r),self.forcing):
            harm=base+v[-1][0]*log(self.beta*L)
            fee=0.
            for g,p,q,h in zip(gates,v,v[1:],knots):
                x=h+(L-self.l)/2
                harm-=(q[0]-p[0])*log(x)
                fee+=g*(1.002*(p[1]-q[1])+(p[2]-q[2])*(1/x+1.5/x**2))
            x=self.beta*L
            fee=exp(-self.l/2)*fee+exp(x-L/2)*(1.002*v[-1][1]+v[-1][2]*(1/x+1.5/x**2))
            o=root-harm/(2*self.vmain)-3*self.sigma*fee/self.v+6*exp(-L/2)*self.sigma*v[0][4]/self.v
            bounds.append(o)
        l,r=bounds; c,u=self.sa,self.sb
        out=min(l-c,r-u)
        z=(self.r-self.l)/8
        if self.ix!=5 and r>l and u>c:
            ratio=z*(u-c)/((r-l)*(1-exp(-z)))
            if 1<ratio<exp(z):out=min(out,l-c-(u-c)/(1-exp(-z))+(r-l)*(1+log(ratio))/z)
        return out-self.square-1e-12

    def options(self,shape,wide=False):
        h,i,t,deg=shape
        heads=[p for p in self.small if p<=29]
        out={shape}
        def around(s,old,steps):
            k=s.index(nearest(s,old))
            return [s[min(max(0,k+j),len(s)-1)] for j in steps]
        offsets=(-4,-2,-1,0,1,2,4) if wide else (-2,-1,0,1,2)
        for nn in around(heads,h,(-1,0,1)):
            for ii in around(self.ends,i,offsets):out.add((nn,ii,ii if deg==2 else t,deg))
        if deg!=2:
            for tt in around(self.ends,t,offsets):out.add((h,i,tt,deg))
            menu=((210,410,430,432,610,630,632,650,652,654) if getattr(self,'richer',False)
                  else (410,430,632,652))
            for dd in menu:out.add((h,i,t,dd))
            if getattr(self,'richer',False):
                for dd in (430,432,630,632,650,652):
                    for ii in around(self.ends,i,(-2,2)):out.add((h,ii,t,dd))
        if self.l<60 and getattr(self,'richer',False):
            ix=self.ends.index(nearest(self.ends,t))
            for tt in around(self.ends,t,(-2,0,2)):
                for frac in (.3,.5,.7):
                    inner=self.ends[max(0,min(ix,int(round(frac*ix))))]
                    for dd in (210,430,632):out.add((h,inner,tt,dd))
                out.update((h,tt,tt,dd) for dd in (2,4,6))
        return sorted(out)

    def update(self,seq,cycles=3):
        seq=list(seq);score=self.score(seq)
        for j in range(cycles):
            old=score
            for k in (range(len(seq)) if j%2==0 else reversed(range(len(seq)))):
                best,candidate=max(((self.score(seq[:k]+[s]+seq[k+1:]),s) for s in self.options(seq[k],j==0)),
                                   key=lambda v:v[0])
                if best>score+1e-11:seq[k]=candidate;score=best
            if score-old<1e-10:break
        return score,tuple(seq)

    def initial(self):
        def snap(s):
            h,i,t,g=s;return h,nearest(self.ends,i),nearest(self.ends,t),g
        return tuple(map(snap,original[self.ix]))

    def coupled(self,seq,cycles=3):
        seq=tuple(seq)
        for _ in range(cycles):
            initial=self.score(seq);best=(initial,seq)
            for j in range(len(seq)-1):
                u=sorted(((self.score(seq[:j]+(x,)+seq[j+1:]),x) for x in self.options(seq[j],True)),reverse=True)[:8]
                v=sorted(((self.score(seq[:j+1]+(y,)+seq[j+2:]),y) for y in self.options(seq[j+1],True)),reverse=True)[:8]
                for _,x in u:
                    for _,y in v:
                        s=seq[:j]+(x,y)+seq[j+2:]
                        v1=self.score(s)
                        if v1>best[0]+1e-12:best=(v1,s)
            score,seq=self.update(best[1],4)
            if score<=initial+1e-11:break
        return self.score(seq),seq

    def certify(self,seq):
        sx=delete.Selection(self.ix,seq,self.std.head)
        net,ends,gates=sx.directed(tuple(range(len(seq))))
        assert abs(float(net)-self.score(seq))<1e-8
        return d.as_text(d.I(net),False,12)


def run(ix,max_drop,allowed,richer=False,head=None):
    with d.local.pricing(plain_tags=True):
        f=Fit(ix,allowed,head); f.richer=richer; seed=f.initial()
        warm=f.update(seed)
        print('base',ix,len(seed),warm[0],warm[1],flush=True)
        for sz in range(len(seed)-1,max(1,len(seed)-max_drop-1),-1):
            v,w=warm
            candidates=sorted(((f.score(t),t) for t in combinations(w,sz)),reverse=True)
            warm=max((f.update(t) for _,t in candidates[:3]),key=lambda p:p[0])
            v,w=warm
            text=f.certify(w) if v>0 else 'diagnostic'
            print(ix,sz,v,text,w,flush=True)


if __name__=='__main__':
    import sys
    additional=tuple(int(k) for a in sys.argv if a.startswith('--add=') for k in a[6:].split(','))
    allowed=tuple(sorted(set(shared+additional))) if '--shared' in sys.argv else tuple(d.local.paper.paper_moments)
    head=next((int(a[7:]) for a in sys.argv if a.startswith('--head=')),None)
    run(int(sys.argv[1]),int(sys.argv[2]),allowed,'--richer' in sys.argv,head)
