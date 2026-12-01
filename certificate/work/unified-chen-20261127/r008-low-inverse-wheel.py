"""The same three multiplicative weights for both low switch spectra."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module

inverse=import_module('r008-central-inverse-wheel')
both=import_module('r008-low-both-moments')
m=both.m
from bounds import I,Interval,log,log_interval

def converted(x):
    return Interval(I(Q(x.lo)).lo,I(Q(x.hi)).hi)

@cache
def reciprocal(a,b):
    na,u,v=inverse.rough(a);nb,x,y=inverse.rough(b)
    return nb-na,converted(x-u),converted(y-v)

@cache
def log_upper(a,b):
    n,first,second=reciprocal(a,b)
    if not n:return (I(0),)*3
    la,lb=log(a),log(b)
    mean=first/n
    average_log=-log_interval(mean)
    variance=(second-n*mean*mean).positive()
    slope=(first-Q(n,b))/Q(b-a,a*b)
    sums=[I(n)]
    for j in (1,2):
        lo_l=la if j==1 else la*la
        hi_l=lb if j==1 else lb*lb
        avg=average_log if j==1 else average_log*average_log
        border=n*hi_l+(lo_l-hi_l)*slope
        cap=Q(b*b,2) if j==1 else b*b*(lb+1)
        taylor=n*avg+cap*variance
        sums.append(I(min(m.upper(border),m.upper(taylor))))
    return tuple(sums)

@cache
def group(a,b,weighted):
    n,first,_=reciprocal(a,b)
    if not n:return 0,m.zero
    if not weighted:
        la=log(a)
        g=I(inverse.portion(a,b)[0])
        return n,tuple(total-g*x for total,x in zip(log_upper(a,b),(I(1),la,la*la)))
    mean=first/n
    lb=-log_interval(mean)
    factor=m.root(Q((b-2)*(2*b-3),(b-1)**2))
    return n,tuple(factor*n*m.root(mean)*x for x in (I(1),lb,lb*lb))

def activate():
    m.rough=lambda t:(inverse.rough(t)[0]+1,)
    m.moments=lambda a,b:((reciprocal(a,b)[0],),inverse.portion(a,b))
    m.group=group

def unified():
    from bounds import as_text
    cases=[('42.83','44.5','.35','4.28',41,0,71,41,'.20','.20','.00231022'),*both.s.cases]
    for case,root in zip(cases,(7,7,7,7,17,23,17,29)):
        l,r,b,Z=map(Q,case[:4]);cap=case[6]
        ordinary=both.ordinary(l,r,Z,b,cap,root)
        converted,_=both.s.verify(case,quiet=True)
        square=both.square(l,Z,cap)
        net=both.s.mixed(l,r,tuple(map(m.lower,ordinary)),converted,square)
        assert net.lo>0
        print(l,r,'ordinary',*(as_text(x,False,11) for x in ordinary),'switch',
              *(as_text(x,True,11) for x in converted),'square',as_text(I(square),True,11),
              'net',as_text(net,False,11),flush=True)

if __name__=='__main__':
    import sys
    m.knots={2**j for j in range(7,17)}
    if '--ratio' in sys.argv:
        t=Q(sys.argv[sys.argv.index('--ratio')+1]);edge=71;m.knots={edge}
        while edge<70000:
            edge=int(t*edge)+1;m.knots.add(edge)
    activate()
    unified()
