"""Independent bounds for block coefficients by their count, first two reciprocal moments and log mass."""
from functools import cache
from importlib import import_module
from math import comb

directed=import_module('r007-octave-low-directed')
B=directed.B
env=directed.env
orig=env['block']
ps=directed.ps
logs=directed.logs


def choose(n,j):
    return comb(n,j) if 0<=j<=n else 0


def make_blocks(cut=47, simple_log=False, packet=None, small_block=None):
    small_count=sum(p<=cut for p in ps)
    small_block=orig if small_block is None else small_block

    @cache
    def block(left,right,kind):
        if right<=small_count or left==right:
            return small_block(left,right,kind)
        mid=min(right,max(left,small_count))
        n=right-mid
        if n==0:return small_block(left,right,kind)
        head,marked_head=small_block(left,mid,kind)
        if packet is None:
            g=[B(1)/(p-1) for p in ps[mid:right]]
            first=sum(g,B(0))
            second=sum((v*v for v in g),B(0))
        else:
            first,second,theta,lower_log=packet(mid,right)
        if kind=='g':
            # Coefficients of exp(first*t-second*t^2/2) and an l1 remainder.
            q=[B(1),first]
            for j in range(2,8):q.append((first*q[-1]-second*q[-2])/j)
            peak=B(1)/cut
            remainder=second*peak/(3*(1-peak))
            error=(first+second/2).exp()*(remainder.exp()-1)
            tail=[B(1),first,(first*first-second)/2]
            for j in range(3,8):
                tail.append(B(max(0,(q[j]-error).lo),(q[j]+error).hi) if j<=n else B(0))
            if n<2:tail[2]=B(0)
            # No caller uses the log marks of the g-polynomial.
            marked_tail=[B(0)]*8
        else:
            alpha=2 if kind=='x' else 1
            mean=1-alpha*first/n
            tail=[B(choose(n,j))*mean**j for j in range(8)]
            if packet is not None:
                pass
            elif simple_log=='ends':
                cuts=sorted({mid,right}|{i for row in env['items'] for i in row[:3] if mid<i<right})
                theta=sum(((j-i)*logs[j-1] for i,j in zip(cuts,cuts[1:])),B(0))
            elif simple_log:
                theta=n*logs[right-1]
            else:
                theta=sum(logs[mid:right],B(0))
            # Both weights and log primes increase.  Their product is opposed
            # to the leave-one-out symmetric polynomial.  Keep an upper bound.
            mark_sum=theta-first*(lower_log if packet is not None else logs[mid])
            marked_tail=[B(0)]
            for j in range(1,8):
                marked_tail.append((n-j+1)*mark_sum*tail[j-1]/n if j<=n else B(0))
        E=[]; M=[]
        for j in range(8):
            E.append(sum((head[i]*tail[j-i] for i in range(j+1)),B(0)))
            M.append(sum((marked_head[i]*tail[j-i]+head[i]*marked_tail[j-i] for i in range(j+1)),B(0)))
        return E,M
    return block


def run(cut=47,simple_log=False):
    block=make_blocks(cut,simple_log)
    raw=env['raw']
    raw.block=env['block']=block
    env['abc'].cache_clear()
    for left in (90,95,100):
        ends=env['run'](left,left+5)
        print('bounds',cut,simple_log,left,*(f'{z.lo:.10f}' for z in ends),flush=True)


if __name__=='__main__':
    run()
