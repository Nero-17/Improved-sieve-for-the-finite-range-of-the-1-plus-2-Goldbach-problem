"""Replay the positive envelopes with outward decimal arithmetic.

The gates are fixed decimal rationals. The diagnostic's optimization of weights
is absent. Every candidate in the arithmetic minimum is an admissible bound.
"""
import ast
import builtins
from bisect import bisect_right
from decimal import Decimal
from functools import cache
from importlib import import_module
from itertools import accumulate
from math import isqrt, factorial
from pathlib import Path
from types import SimpleNamespace

here=Path(__file__).resolve().parent
B=import_module('r007-center').Bound
native_div=B.__truediv__

def divide(x,y):
    y=B(y)
    if y.hi<0:
        return native_div(-x,-y)
    return native_div(x,y)

def integer_power(x,n):
    if n<0:return B(1)/integer_power(x,-n)
    ans=B(1)
    for _ in range(n):ans*=x
    return ans

B.__truediv__=divide
B.__pow__=integer_power
def lt(x,y):
    u,v=B(x),B(y)
    if u.hi<v.lo:return True
    if u.lo>v.hi:return False
    # The only overlap in the slab decisions compares the same gate slope
    # to itself.  Numeric maxima are instead handled componentwise below.
    assert u.lo==v.lo and u.hi==v.hi
    return False
B.__lt__=lt
B.__gt__=lambda x,y:lt(y,x)
B.__le__=lambda x,y:not lt(y,x)
B.__ge__=lambda x,y:not lt(x,y)
B.__eq__=lambda x,y:isinstance(y,(B,int,Decimal)) and not lt(x,y) and not lt(y,x)
B.__ne__=lambda x,y:not x==y
B.__repr__=lambda x:f'[{x.lo:.12f},{x.hi:.12f}]'

def interval_extreme(fn,args,key=None):
    values=list(args[0]) if len(args)==1 else list(args)
    if key is not None:
        return fn(values,key=lambda v:B(key(v)).lo)
    if isinstance(values[0],tuple):
        return fn(values,key=lambda v:B(v[0]).lo)
    if all(isinstance(x,int) for x in values):return fn(values)
    values=[B(x) for x in values]
    return B(fn(x.lo for x in values),fn(x.hi for x in values))

def minv(*args,key=None):return interval_extreme(builtins.min,args,key)
def maxv(*args,key=None):return interval_extreme(builtins.max,args,key)

class Outward(ast.NodeTransformer):
    def visit_Constant(self,n):
        if isinstance(n.value,float):
            return ast.copy_location(ast.Call(ast.Name('B',ast.Load()),[ast.Constant(str(n.value))],[]),n)
        return n
    def visit_BinOp(self,n):
        n=self.generic_visit(n)
        if isinstance(n.op,ast.Div):
            n.left=ast.Call(ast.Name('B',ast.Load()),[n.left],[])
        return n

def read(path,keep=None):
    tree=ast.parse((here/path).read_text(encoding='utf-8'))
    def retained(node):
        if isinstance(node,ast.FunctionDef):
            return keep is None or node.name in keep
        if keep is not None or not isinstance(node,ast.Assign):return False
        names={term.id for term in ast.walk(node.targets[0]) if isinstance(term,ast.Name)}
        return names in ({'a','b'},{'items'},{'gates'})
    tree.body=[node for node in tree.body if retained(node)]
    return compile(ast.fix_missing_locations(Outward().visit(tree)),str(here/path),'exec')

env=dict(B=B,log=lambda x:B(x).log(),exp=lambda x:B(x).exp(),cache=cache,
         min=minv,max=maxv,factorial=factorial,bisect_right=bisect_right)
ps=[i for i in range(3,2918,2) if all(i%j for j in range(3,isqrt(i)+1,2))]
assert len(ps)==421
logs=[B(p).log() for p in ps]
env.update(primes=ps,logs=logs,heads=[B(0),*accumulate(logs)],
           volume=[B(1),*accumulate((B(p-2)/(p-1) for p in ps),lambda x,y:x*y)])
exec(read('r007-octave-low.py',{'block','abc'}),env)
env['raw']=SimpleNamespace(**{n:env[n] for n in ('primes','logs','heads','volume','block','abc')})
exec(read('r007-octave-low-slab.py'),env)

if __name__=='__main__':
    for l,r in ((80,90),(90,100),(90,95),(95,100),(100,105),(105,110)):
        ends=env['run'](l,r)
        assert all(e.hi-e.lo<Decimal('1e-35') for e in ends)
        print(l,r,'outward ordinary ends',*(e.lo for e in ends),flush=True)
