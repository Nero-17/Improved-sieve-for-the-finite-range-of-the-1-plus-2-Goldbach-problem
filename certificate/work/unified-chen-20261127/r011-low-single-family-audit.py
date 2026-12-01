"""Independent common shape, all-line intersections and real endpoint audit."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import pairwise
from math import prod
from sys import argv

common=import_module('r011-low-common-product')
review=import_module('r011-low-one-abel-review')
d,m=common.d,common.m
from bounds import I,exp,exp_times,log,log_interval,as_text
B=import_module('r005-center-ramp-check').Bound
sigma=Q(50,193)
sw=(
 ('.140131446517','.185503766736','.001946982627','.036298959','.000996483'),
 ('.145677607526','.178341530934','.001300841356','.019825742','.000659321'),
 ('.133778981870','.159696136506','.000750722006','.030260789','.000784275'),
 ('.154272820707','.170475455235','.000362061959','.000766663','.000087598'),
 ('.158333668444','.178353877876','.000311218974','.015672416','.000570760'),
 ('.174741290941','.202897640715','.000117135203','.021531888021','.000193929'))


def scalar():
    q=B(2971)
    e=(1+(q-1).log())/(q-1)
    pi=B('3.14159265','3.14159266')
    root3=(B(3).log()/2).exp()
    coeff=gamma=pole=B(0)
    for w,a in ((B(8)/13,root3),(B(5)/13,B('2.5'))):
        s=a+B('.5')
        coeff+=w/(2*a)
        gamma+=w/a*(((s+1)/(2*pi)).log()/2-1/(2*(s+1))+e)
        pole+=w/a*(1/s+1/(s-1))
    assert coeff.hi<B('.255').lo and (gamma+B('.000002')).hi<B('-.22').lo
    assert pole.hi<B('.6').lo
    return coeff.hi,gamma.hi,pole.hi


def split(x,full,offset=0,factor=1):
    """Compare sqrt(x) geometrically at comparable list midpoints."""
    def eligible(a,b):
        t=Q(a+b,2)-offset
        return t>=0 and t*t>=x*factor*factor
    for a,b in pairwise(full):
        if eligible(a,b):return a
    return full[-1]


def shapes(c,jmax=28):
    opts=sorted({p for p in (*d.local.paper.small,359,383,587,641,661,941,2213,2971) if p<=c})
    heads=[p for p in opts if p<=29]
    answer=[]
    for j in range(jmax+1):
        x=8*Q(3,2)**j
        t=min(opts,key=lambda v:(abs(v-x),v))
        i=min(t,split(x,opts,5 if j<=9 else 0))
        h=min(i,split(i,heads,Q(1,2) if j<=9 else 0,2 if j<=9 else Q(19,20)))
        entry=(h,i,t,430 if j<=9 else 632)
        if entry not in answer:answer.append(entry)
    return answer


@cache
def raw(shape):
    h,i,t,code=shape
    p,a,c=d.both.abc(h,i,t,tuple(map(int,str(code))))
    return tuple(map(d.both.rounded,(m.upper(p),a,c)))


def lines(rows,l,r):
    """Solve the two-sided condition for each line to be <= every competitor."""
    weighted=[(p,(l+r)*a/8+c) for p,a,c in rows]
    cells=[]
    for j,(p,t) in enumerate(weighted):
        if any((q<p or (q==p and i<j)) and u==t for i,(q,u) in enumerate(weighted)):
            continue
        start=max([Q(0)]+[(p-q)/(u-t) for q,u in weighted if u>t])
        right=[(q-p)/(t-u) for q,u in weighted if u<t]
        stop=min(right) if right else None
        if stop is None or start<stop:cells.append((start,stop,j))
    cells.sort(key=lambda e:e[0])
    assert cells[0][0]==0 and cells[-1][1] is None
    assert all(u[1]==v[0] for u,v in pairwise(cells))
    return cells


@cache
def certified(i,slope,offset,root_offset=Q('.06249'),root_head=None,probe=None,jmax=28):
    data=d.grid.parameters[i]
    l,r,z,b=map(Q,data[:4]);c,h0=data[4:]
    if root_head is not None:h0=root_head
    allrows=shapes(c,jmax)
    ps={}
    for shape in allrows:
        p,a,g=raw(shape)
        key=(p,slope*a/sigma,max(Q(0),(slope*g-offset*a)/sigma))
        ps[key]=shape
    keys=list(ps)
    cells=lines(keys,l,r)
    left=6*sigma*c*exp(-l/2);right=6*sigma*exp((b-Q(1,2))*r)
    assert all(not(m.lower(left)<=starts<=m.upper(left)) and
               not(m.lower(right)<=starts<=m.upper(right)) for starts,_,_ in cells)
    ia=max(j for j,v in enumerate(cells) if v[0]<m.lower(left))
    ib=max(j for j,v in enumerate(cells) if v[0]<m.lower(right))
    saved=[keys[j] for _,_,j in cells[max(0,ia-1):ib+1]]
    actual=[ps[v] for v in saved]
    tab=[(p,max(z[1] for z in saved[j:]),max(z[2] for z in saved[j:]))
         for j,(p,_,_) in enumerate(saved)]
    v0=log(c);v1=I(b*r-(r-l)/2)
    bound=d.grid.b_log_head(h0)+5*log(c)
    factors=m.rank(h0)+5
    for h,inn,t,code in actual:
        for j,degree in enumerate(map(int,str(code))):
            if j>m.rank(t)-m.rank(inn):continue
            k=min(degree,m.rank(inn)-m.rank(h))
            bound=review.maxbox(bound,d.grid.b_log_head(h)+k*log(inn)+j*log(t)+b*r)
            factors=max(factors,1+m.rank(h)+k+j)
    assert factors<=16 and m.upper(bound)<128
    origin=I(l/2)-log(6*sigma)
    bands=[]
    for u,w,j in lines(tab,l,r):
        a=review.maxbox(v0,log(u)+origin) if u else v0
        e=review.minbox(v1,log(w)+origin) if w is not None else v1
        if e.hi<=a.lo:continue
        assert e.lo>a.hi
        bands.append((a,e,*tab[j]))
    assert bands[0][0]==v0 and bands[-1][1]==v1 and all(a[1]==b[0] for a,b in pairwise(bands))
    pm0,a0,c0=tab[0];pmm,am,cm=tab[-1]
    assert all(pm0<=p<=pmm and a>=am and z>=cm for p,a,z in tab)
    rt,_,star=d.both.abc(h0,c,c,(5,))
    star*=1-root_offset/(sigma*m.upper(d.grid.b_log_head(h0)+5*log(c)))
    theta=log(2)+2*d.local.capped_refund(h0,c,Q(1),Q(0))
    remain=review.maxbox(I(0),2*I(star)-a0*theta-c0*(theta/v0+I(c)/(v0*(v0-2))))
    G=lambda v:I(1)/v+v0/(v0-2)/(v*v)
    mom=m.scalar(2,c)
    endgap=Q('.002584')-m.scalar(71,c)[4]-m.lower(Q(1,2)+mom[0]-mom[5]-log_interval(v0)-Q('.261497213'))
    ey=2*exp(-b*l/2)/(b*l)
    if b*r>Q('18.42'):ey=review.maxbox(ey,I('.12')*Q('18.42')*exp(Q('-9.21')))
    if i==5:ey=Q('.12')*b*l*exp(-b*l/2)
    vol=d.local.paper.volume(c)
    assert (Q(3,5)*(1+pmm*(log_interval(I(b*r)/v0)+endgap+ey)/(2*vol))).hi<I(2).lo
    ans=[]
    for L in ((l,r) if probe is None else (Q(probe),)):
        shift=(L-l)/2
        cost=pm0*(log_interval(I(b*L)/v0)+endgap+ey)
        for u,w,p,a,z in bands:
            U=review.exponential(u);W=review.exponential(w);width=w-u
            ql=(W-(width+1)*U)/width;qr=((width-1)*W+U)/width
            assert min(ql.lo,qr.lo)>0
            cost+=I(p-pm0)/(1-I(1)/U)*log_interval((w+shift)/(u+shift))
            cost+=review.times_exp(6*sigma*((a-am)*(W-U)+(z-cm)*(ql/(u+shift)+qr/(w+shift))),-l/2)
        cost+=review.times_exp(6*sigma*c*(a0-am+(c0-cm)*G(v0+shift)),-l/2)
        cost+=review.times_exp(6*sigma*(am+cm*G(I(b*L))),(b-Q(1,2))*L)
        cost+=I(pmm-pm0)/(1-review.exponential(-v1))*log_interval(I(b*L)/(v1+shift))
        cost+=review.times_exp(6*sigma*remain,-L/2)
        numerator=rt-cost/2
        assert numerator.lo>0
        ans.append(m.lower(numerator/vol-12*exp(-L/2)))
    if probe is not None:return ans[0]
    lp,rp,col,ls,rs=map(Q,sw[i]);total=[lp+ls+col,rp+rs+col]
    sq=Q(d.grid.charges[i][2])
    if i==5:
        assert ans[1]>=ans[0] or total[1]>=total[0]
        net=min(x-y for x,y in zip(ans,total))-sq-Q('1e-12')
    else:
        net=m.lower(d.local.paper.z.outer.mixed(l,r,ans,list(map(I,total)),sq))
    return ans,net,len(allrows),len(actual),len(bands),factors,m.upper(bound)


def classical():
    display=lambda x:as_text(I(x),False,12)
    o=Q(0)
    for i in range(5):
        ans,net,candidates,selected,bands,factors,logmax=certified(i,sigma,o,o)
        short=certified(i,sigma,o,o,jmax=24)
        assert (ans,net,selected,bands,factors,logmax)==(*short[:2],*short[3:])
        print(i,*(display(x) for x in (*ans,net)),candidates,selected,bands,
              factors,float(logmax),flush=True)
    lp,rp,collision,left_spectrum,right_spectrum=map(Q,sw[5])
    square=Q(d.grid.charges[5][2])
    principal_rise=rp-lp
    spectrum_fall=left_spectrum-right_spectrum
    rate1=I(Q(5,4));rate2=I(Q(16,5))
    test=(spectrum_fall*(1-rate2/(exp(Q(16,5))-1))
          -principal_rise*(1-rate1/(exp(Q(5,4))-1)))
    assert m.lower(test)>Q('.0043')
    total_left=lp+left_spectrum+collision+square+Q('1e-12')
    total_right=rp+right_spectrum+collision+square+Q('1e-12')
    total_mid=(total_left+total_right)/2
    assert total_left<total_right
    ends={}
    for head in (13,23):
        ans,_,candidates,selected,bands,factors,logmax=certified(5,sigma,o,o,head)
        mid=certified(5,sigma,o,o,head,85)
        short=certified(5,sigma,o,o,head,jmax=24)
        assert (ans,selected,bands,factors,logmax)==(short[0],*short[3:])
        assert mid==certified(5,sigma,o,o,head,85,jmax=24)
        ends[head]=(ans[0],mid,ans[1])
        print('80 85 90',head,*(display(x) for x in ends[head]),'net',
              *(display(x-y) for x,y in zip(ends[head],(total_left,total_mid,total_right))),
              candidates,selected,bands,factors,float(logmax),flush=True)
    a,b,_=ends[13]
    _,c,e=ends[23]
    assert a<b and c>e
    net=min(a-total_left,b-total_mid,e-total_right)
    assert net>Q('.00010766231')
    print('last coupled two-chord derivative',display(m.lower(test)),
          '80--90 net',display(net),flush=True)
    # Range compatible with strict positivity using the endpoint prices alone.
    max_left=(a-total_left)/(a-ends[23][0])
    min_right=(total_right-ends[13][2])/(e-ends[13][2])
    assert max_left<Q('.007647')<Q('.88303')<min_right
    print('fixed weight on head 23, upper and lower limits',float(max_left),float(min_right))


if __name__=='__main__':
    with common.pricing(kind='compact',marks='tanall'):
        classical()
        if '--comparisons' in argv:
            print('reused two-pole constant',*scalar(),flush=True)
            for i in range(6):
                for tag,s,k in [('individual retained',sigma,Q('.06249')),('three',Q('.2547'),Q('.2933'))]+(
                        [('single',sigma,Q('.2993')),('reuse',Q('.255'),Q('.22'))] if i==5 else []):
                    ans,net,*rest=certified(i,s,k)
                    print(i,tag,[as_text(I(x),False,12) for x in ans],as_text(I(net),False,12),
                          *rest[:-1],float(rest[-1]),flush=True)

