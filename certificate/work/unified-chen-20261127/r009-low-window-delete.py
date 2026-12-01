"""Subsets of the manuscript's fixed shapes using the common 3/5 breakpoint."""
from functools import cache
from fractions import Fraction as Q
from importlib import import_module
from itertools import combinations
from math import exp, log
from unittest.mock import patch

d=import_module('r009-low-support-direct')
m,b,I=d.m,d.both,d.I


class Selection:
    def __init__(self,index,shapes=None,head=None):
        self.index=index
        l,r,z,beta,self.cap,self.head=d.grid.parameters[index]
        if head is not None:self.head=head
        self.l,self.r,self.beta=map(Q,(l,r,beta))
        self.sa,self.sb,self.square=map(Q,d.grid.charges[index])
        self.shapes=shapes or d.grid.supports[index]
        self.prices=[]
        for h,i,t,digits in self.shapes:
            mu,a,c=b.abc(h,i,t,tuple(map(int,str(digits))))
            self.prices.append(tuple(b.rounded(v) for v in (m.upper(mu),a,c)))
        p,a,c=zip(*self.prices)
        self.ordered=(all(x<y for x,y in zip(p,p[1:])) and all(x>=y for x,y in zip(a,a[1:]))
                      and all(x>=y for x,y in zip(c,c[1:])))
        assert self.ordered
        self.slope=[(self.l+self.r)*aa/8+cc for aa,cc in zip(a,c)]
        self.top=m.lower(b.exp(self.beta*self.r-(self.r-self.l)/2)).__floor__()
        self.scale=Q(3,5)*b.exp(self.l/2)
        v=d.local.paper.volume(self.cap)
        self.volume=float(m.lower(v))
        self.main_volume=float(m.upper(v))
        root,_,rc=b.abc(self.head,self.cap,self.cap,(5,))
        self.root=float(m.lower(root));self.rootmark=float(rc)
        sums=m.scalar(2,self.cap)
        gap=m.lower(Q(1,2)+sums[0]-sums[5]-b.log_interval(b.log(self.cap))-Q('.261497213'))
        self.tail=float(Q('.002584')-m.scalar(71,self.cap)[4]-gap)
        y=float(self.beta*self.l)
        self.error=2*exp(-y/2)/y
        if self.beta*self.r>Q('18.42'):self.error=max(self.error,.12*18.42*exp(-18.42/2))
        if index==5:self.error=.12*y*exp(-y/2)
        self.refund=[float(d.local.capped_refund(self.head,self.cap,aa,cc)) for aa,cc in zip(a,c)]

    @cache
    def gate(self,i,j,pos):
        raw=b.nearest(self.scale*(self.prices[j][0]-self.prices[i][0])/(self.slope[i]-self.slope[j]))
        return min(self.top,max(self.cap+pos,raw))

    @cache
    def start(self,j,L):
        p=float(self.prices[j][0]);v=self.volume
        mean=(self.root-p*(self.tail-log(log(self.cap)))/2)/self.main_volume
        charge=6*exp(-L/2)*(2+float(b.sigma)*(self.rootmark-self.refund[j])/v)
        return mean-charge

    @cache
    def last(self,j,L):
        p,a,c=map(float,self.prices[j]);x=float(self.beta)*L;v=self.volume
        return -p*(self.error+log(x))/(2*self.main_volume)-3*float(b.sigma)/v*exp(x-L/2)*(1.002*a+c*(1/x+1.5/x**2))

    @cache
    def edge(self,i,j,pos,L):
        gate=self.gate(i,j,pos);ll=log(gate);x=ll+(L-float(self.l))/2
        p,a,c=(float(y-z) for y,z in zip(self.prices[j],self.prices[i]))
        err=1.52/(gate*ll)+(.000222 if ll+float(self.r-self.l)/2>=log(1e8) else 0)
        return p*(log(x)-err)/(2*self.main_volume)+3*float(b.sigma)*exp(-float(self.l)/2)*gate*(1.002*a+c*(1/x+1.5/x**2))/self.volume

    def guessed(self,seq):
        out=[]
        for L in (float(self.l),float(self.r)):
            val=self.start(seq[0],L)+self.last(seq[-1],L)
            val+=sum(self.edge(i,j,k,L) for k,(i,j) in enumerate(zip(seq,seq[1:]),1))
            out.append(val)
        a,h=out;c,e=map(float,(self.sa,self.sb));v=float(self.r-self.l)/8
        net=min(a-c,h-e)
        if self.index!=5 and h>a and e>c:
            ratio=v*(e-c)/((h-a)*(1-exp(-v)))
            if 1<ratio<exp(v):
                net=min(net,a-c-(e-c)/(1-exp(-v))+(h-a)*(1+log(ratio))/v)
        return net-float(self.square)-1e-12

    def directed(self,seq):
        p,a,c=zip(*[self.prices[i] for i in seq])
        gates=[self.gate(i,j,k) for k,(i,j) in enumerate(zip(seq,seq[1:]),1)]
        assert gates==sorted(set(gates)) and gates[0]>self.cap and min(gates)>=157
        assert m.upper(b.log(gates[-1]))+(self.r-self.l)/2<self.beta*self.r
        assert m.upper(b.log(gates[-1]))<self.l/2
        with patch.object(d,'fixed_shapes',lambda *args:(gates,p,a,c)):
            _,ends=d.ordinary(self.l,self.r,self.beta,self.cap,self.head,self.index,Q(2))
        left,right=ends
        if self.index==5:
            assert left<right
            net=min(left-self.sa,right-self.sb)-self.square-Q('1e-12')
        elif left>=right:
            if self.sb>=self.sa:net=right-self.sb-self.square-Q('1e-12')
            else:net=min(left-self.sa,right-self.sb)-self.square-Q('1e-12')
        else:
            net=m.lower(d.local.paper.z.outer.mixed(self.l,self.r,ends,[I(self.sa),I(self.sb)],self.square))
        return net,ends,gates


def screen(indices):
    with d.local.pricing(plain_tags=True):
        for j in indices:
            s=Selection(j);all_ids=tuple(range(len(s.prices)))
            ref=s.directed(all_ids)[0]
            assert abs(s.guessed(all_ids)-float(ref))<3e-10
            for count in range(2,len(all_ids)+1):
                best=max((s.guessed(sub),sub) for sub in combinations(all_ids,count))
                if best[0]>0 or count==len(all_ids)-1:
                    net,o,g=s.directed(best[1])
                    print(j,count,tuple(i+1 for i in best[1]),'ends',*[d.as_text(I(x),False,10) for x in o],
                          'net',d.as_text(I(net),False,12),'screen difference',float(net)-best[0],flush=True)
                if best[0]>0:break
                print(j,count,'screen',round(best[0],7),flush=True)


if __name__=='__main__':
    import sys
    screen(list(map(int,sys.argv[1:])) or range(6))
