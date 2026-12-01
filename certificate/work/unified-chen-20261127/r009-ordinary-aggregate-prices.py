"""Price both endpoints using only sums formed at the left end of each row."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod

tables=import_module("r009-ordinary-averaged-gates")
o,m,both=tables.ordinary,tables.m,tables.both
from bounds import I, Interval, exp, exp_times, log, log_interval, as_text


def scaled_upper(x,y):
    return exp_times(m.upper(x),y)


def endpoints(l,r,z,beta,cap,head,anchor_at_zero=True,shape_table=None,refund=None,exact_right=False):
    speed,gates,prices=(shape_table or tables.shape_table)(l,r,z,beta,cap)
    p,am,cm=zip(*prices)
    am=[max(am[j:]) for j in range(len(am))]
    cm=[max(cm[j:]) for j in range(len(cm))]
    v=o.volume(cap)
    root,_,rootmark=both.abc(head,cap,cap,(5,))
    if refund is not None:
        rootmark-=refund(head,cap,am[0],cm[0])
    elif l in (52,80):
        theta=log(prod(k for k in o.small if k<=cap))
        for x,y in ([(179,661),(661,cap)] if l==80 else []):
            n=m.rank(y)-m.rank(x)
            theta+=n*log(Q(n)/m.upper(o.paper_prefix(y,1)-o.paper_prefix(x,1)))
        rootmark-=(am[0]*m.lower(theta)+cm[0]*m.rank(cap))/2
    assert rootmark>=0
    sums=m.scalar(2,cap)
    gap=m.lower(Q(1,2)+sums[0]-sums[5]-log_interval(log(cap))-Q(".261497213"))
    tail=Q(".002584")-m.scalar(71,cap)[4]
    err=m.upper(2*exp(-beta*l/2)/(beta*l))
    if beta*r>Q("18.42"): err=max(err,m.upper(Q(".12")*Q("18.42")*exp(-Q("18.42")/2)))
    if l==80: err=m.upper(Q(".12")*beta*l*exp(-beta*l/2))
    raw_harmonic=I(p[0]*(tail-gap)+p[-1]*err)
    knots=[log(k) for k in gates]
    marks=[p[j+1]-p[j] for j in range(len(gates))]
    for gate,h,weight in zip(gates,knots,marks):
        assert weight>=0
        raw_harmonic+=I(weight*Q("1.52"))/(gate*h)
        if (h+speed*(r-l)).hi>=log(10**8).lo: raw_harmonic+=weight*Q(".000222")
    left=[log(cap),*knots,I(beta*l)]
    raw_harmonic+=sum((val*log_interval(y/x) for val,x,y in zip(p,left,left[1:])),I(0))
    anchor=I(0) if anchor_at_zero else I(1)/knots[-1]
    first=I(0);second=I(0)
    for j,(h,w) in enumerate(zip(knots,marks)):
        # The final x_i equals the chosen anchor exactly.
        diff=I(1)/h-anchor if anchor_at_zero or j+1<len(knots) else I(0)
        first+=w*diff
        second+=w*diff*diff
    assert first.lo>0 and second.lo>0
    quadrature_mass=first*first/second
    whole=sum(marks)
    assert m.upper(quadrature_mass)<whole
    weighted_a=sum(g*(x-y) for g,x,y in zip(gates,am,am[1:]))
    w0,w1,w2=[sum((I(g*(a-b))/(I(1) if j==0 else (h if j==1 else h*h))
                     for g,h,a,b in zip(gates,knots,cm,cm[1:])),I(0)) for j in range(3)]
    assert (speed*(r-l))<2*m.lower(knots[0])
    vals=[]
    for L in (l,r):
        d=speed*(L-l)
        compressed=whole*log_interval(1+d*anchor)
        compressed+=quadrature_mass*log_interval(1+d*second/first/(1+d*anchor))
        harmonic=raw_harmonic+p[-1]*log(L/l)-compressed
        inner=I(Q("1.002")*weighted_a)+w1/(1+d*w1/w0)+Q("1.5")*w2/(1+d*w2/w1)/(1+d*w2/w1)
        dilation=1+I(d)/knots[0]
        variance=w2-w1*w1/w0
        assert variance.lo>=0
        inner-=d*variance/(dilation*dilation*dilation)
        if exact_right and L==r:
            harmonic=raw_harmonic+p[-1]*log(L/l)-sum(
                (w*log_interval(1+I(d)/h) for h,w in zip(knots,marks)),I(0))
            inner=I(Q("1.002")*weighted_a)+sum(
                (g*(c-c_next)*(I(1)/(h+d)+I("1.5")/((h+d)*(h+d)))
                 for g,h,c,c_next in zip(gates,knots,cm,cm[1:])),I(0))
        outer=I(Q("1.002")*am[-1])+cm[-1]*(1/(beta*L)+Q("1.5")/(beta*L)**2)
        fee=6*exp(-L/2)*(2+I(Q(50,193)*rootmark)/v)
        fee+=I(Q(150,193))/v*(scaled_upper(inner,d-L/2)+scaled_upper(outer,(beta-Q(1,2))*L))
        vals.append(m.lower((m.lower(root)-harmonic/2)/v-fee))
    return vals


cases=(
 ("42.83",52,"4.45",".35",83,7,".187435792000",".188716364117",".002249586"),
 (52,60,"5.19",".35",179,7,".177005166968",".180555767591",".001766029"),
 (60,68,"5.89",".3525",359,7,".170947685774",".171547582326",".000857828"),
 (68,73,"6.5",".3525",661,17,".164076406997",".170787984399",".000461775"),
 (73,80,"6.85",".3475",941,23,".171557783020",".179420702993",".000324532"),
 (80,90,8,Q(65,192),2971,17,None,None,".000102725"),
)


def run():
    for l,r,z,beta,cap,head,u1,u2,sq in cases:
        l,r,z,beta=map(Q,(l,r,z,beta))
        vals=endpoints(l,r,z,beta,cap,head)
        if l<80:
            net=o.z.outer.mixed(l,r,vals,[I(Q(u1)),I(Q(u2))],Q(sq))
        else:
            main=map(Q,(".174695566741",".202844548899"))
            spec=map(Q,(".021677579495",".000224708885"))
            net=I(min(v-p-s-Q(".000117135204")-Q(sq)-Q("1e-12") for v,p,s in zip(vals,main,spec)))
        print(l,"ordinary",*[as_text(I(v),False,12) for v in vals],"net",as_text(net,False,12),flush=True)
        assert net.lo>0


if __name__=="__main__":
    run()
