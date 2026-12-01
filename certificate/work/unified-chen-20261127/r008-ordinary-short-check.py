"""End-to-end ordinary estimates with no sieve or prime list above 71.

The 53-bound for the prime moment sieve is exact. The four extra small roots
59,61,67,71 are used only by the published ordinary harmonic-tail estimate.
"""
import ast
import sys
from functools import cache
from importlib import import_module
from pathlib import Path
from types import SimpleNamespace

here=Path(__file__).resolve().parent
packet=import_module('r008-prime-moments')
scope={'__file__':str(here/'r007-octave-low-directed.py')}
tree=ast.parse((here/'r007-octave-low-directed.py').read_text(encoding='utf-8'))
first_prime=next(i for i,n in enumerate(tree.body) if isinstance(n,ast.Assign)
                 and any(isinstance(t,ast.Name) and t.id=='ps' for t in n.targets))
tree.body=tree.body[:first_prime]
exec(compile(tree,'directed interval operators','exec'),scope)
B=scope['B']; env=scope['env']; read=scope['read']
known=tuple(p for p in packet.small if p>2)+(59,61,67,71)
physical={**{i:p for i,p in enumerate(known,1)},**packet.thresholds}
log=lambda x:B(x).log()

def exact(q):
    return B(q.numerator)/q.denominator

@cache
def summary(left,right):
    x,y=physical[left],physical[right]
    f0,f1,s0,s1=packet.portion(x,y)
    count=right-left
    assert packet.rank(y)-packet.rank(x)==count
    # Jensen's inequality for log, separately on each fixed subinterval.
    cut=sorted({x,y}|{v for v in physical.values() if x<v<y})
    theta=B(0)
    for a,b in zip(cut,cut[1:]):
        n=packet.rank(b)-packet.rank(a)
        if n:theta+=n*log(B(packet.rough(b)[1]-packet.rough(a)[1])/n)
    return B(exact(f0).lo,exact(f1).hi), B(exact(s0).lo,exact(s1).hi), theta, log(x)

class SmallPrimes:
    def __getitem__(self,where):
        if isinstance(where,slice):
            assert where.stop is None or where.stop<=len(known)
            return known[where]
        return physical[where+1]

class LowerLogPrefix:
    def __getitem__(self,where):
        assert isinstance(where,slice) and where.start is None
        n=where.stop
        if n<=len(known):return [log(p) for p in known[:n]]
        cuts=sorted({len(known),n}|{i for i in physical if len(known)<i<n})
        return [sum((log(p) for p in known),B(0))+
                sum(((j-i)*log(physical[i]) for i,j in zip(cuts,cuts[1:])),B(0))]

heads=[sum((log(p) for p in known[:k]),B(0)) for k in range(len(known)+1)]
vol=[B(1)]
for p in known:vol.append(vol[-1]*B(p-2)/(p-1))
env.update(primes=known,heads=heads,volume=vol)
exec(read('r007-octave-low.py',{'block','abc'}),env)
small_block=env['block']
module={'B':B,'cache':cache,'ps':known,'orig':small_block}
source=ast.parse((here/'r008-moments.py').read_text(encoding='utf-8'))
source.body=[n for n in source.body if isinstance(n,ast.FunctionDef) and n.name in ('make_blocks','choose')]
from math import comb
module['comb']=comb
exec(compile(source,'coefficient moment bounds','exec'),module)
env['block']=module['make_blocks'](53,packet=summary,small_block=small_block)
raw=SimpleNamespace(primes=SmallPrimes(),logs=LowerLogPrefix(),heads=heads,volume=vol,
                    block=env['block'],abc=env['abc'])
env['raw']=raw
exec(read('r007-octave-low-slab.py'),env)

def coarse(l,z):
    # This function supplies an upper endpoint only in the nine-row argument.
    endpoint=physical[l]
    if l<=15:lo=hi=sum((B(1)/p for p in known[:l]),B(0))
    else:
        f,s,_,_=summary(15,l)
        smallsum=sum((B(1)/p for p in known[:15]),B(0))
        # g/(1+g)=g-g^2/(1+g) with 0<g<=1/53.
        lo=smallsum+f-s
        hi=smallsum+f-s/(B(1)+B(1)/53)
    lower=log(z)+B('.26149721')-B('.5')-hi
    upper=log(z)+B('.26149722')-B('.5')-lo+2*(-B(z)/2).exp()/z
    if endpoint<=71:tail=B('.002584')+sum((B(1)/(p*(p-1)) for p in known[l:]),B(0))
    elif endpoint>=114:tail=B('1.52')/(endpoint*log(endpoint))
    else:tail=B('.002584')
    upper+=tail
    return lower,upper,(lower*lower-tail*B(endpoint-1)/(endpoint-2))/2

env['coarse_w']=coarse
raw_model=SimpleNamespace(**env)
all_items=tuple(raw_model.items)
wrapper=env.copy()
wrapper['old']=raw_model
exec(read('r008-ordinary.py',{'main_row','short_slab'}),wrapper)


def calculate(keep=(0,2,4,5,7,9,11,13,15)):
    base=tuple(all_items[i] for i in keep)
    raw_model.items=env['items']=base
    slopes=[B('.35')]*4+[B('.49')]*4
    starts=map(B,('10','13','15.25','17.5','20','23','26','29'))
    raw_model.gates=env['gates']=[(m,h-90*m) for m,h in zip(slopes,starts)]
    switched=(('.19280601','.18674293'),('.18291089','.18087686'),('.17921708','.17884808'))
    squares=('.000433561','.000413562','.000401067')
    totals=[]
    for i,l in enumerate((90,95,100)):
        ends=wrapper['short_slab'](l,l+5)
        margins=[(p-B(s)-B(squares[i])-B('1e-12')).lo for p,s in zip(ends,switched[i])]
        totals.extend(margins)
        print(l,l+5,'net',*margins)
    return min(totals)


if __name__=='__main__':
    assert all(packet.rank(x)==i for i,x in physical.items())
    if '--square' in sys.argv:packet.portion=packet.positive_packet
    print('minimum',calculate())
