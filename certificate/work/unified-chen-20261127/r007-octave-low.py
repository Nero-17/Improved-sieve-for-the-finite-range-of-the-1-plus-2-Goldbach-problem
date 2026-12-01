"""Diagnostic at 80,90,100 for a moving common ordinary table."""
from bisect import bisect_left, bisect_right
from functools import cache
from itertools import accumulate
from math import exp, isqrt, log, prod

primes=[i for i in range(3,31001,2) if all(i%j for j in range(3,isqrt(i)+1,2))]
logs=[log(p) for p in primes]
volume=[1,*accumulate(((p-2)/(p-1) for p in primes),lambda a,b:a*b)]
heads=[0,*accumulate(logs)]
cuts0=[2872,12394,53504,230960,996994,4303762,18578210,80197268,346190584,1494414010,6450993584]
options=[(4,28,0,632),(3,22,0,632),(3,16,0,632),(2,11,0,652),(2,8,0,652),
         (2,6,82,652),(4,8,64,430),(3,7,46,430),(3,6,29,430),(3,4,19,430),(2,4,13,430),(2,3,8,410)]

@cache
def block(left,right,name):
    e=[1]+[0.]*7
    marked=[0.]*8
    for p in primes[left:right]:
        g=1/(p-1)
        x={'g':g,'h':1-g,'x':1-2*g}[name]
        mark=(1-g)*log(p)
        for i in range(7,0,-1):
            marked[i]+=x*marked[i-1]+mark*e[i-1]
            e[i]+=x*e[i-1]
    return e,marked

@cache
def abc(k,l,m,orders):
    G,C,T=0.,0.,0.
    ug=block(k,l,'g')[0]; wg=block(l,m,'g')[0]
    ux,ul=block(k,l,'x'); wx,wl=block(l,m,'x')
    uh,uv=block(k,l,'h'); wh,wv=block(l,m,'h')
    assert ug[1]+wg[1]<3
    for j,h in enumerate(orders):
        if j>m-l:break
        for i in range(min(h,l-k)+1):
            G+=(-1)**(i+j)*ug[i]*wg[j]
            excess=2*max(0,(ug[1] if i<h else 0)+(wg[1] if j+1<len(orders) and i<=orders[j+1] else 0)-1)
            C+=ux[i]*wx[j]+excess*uh[i]*wh[j]
            T+=ul[i]*wx[j]+ux[i]*wl[j]+excess*(uv[i]*wh[j]+uh[i]*wv[j])
    factor=2**k*volume[k]
    return volume[k]*G,factor*C,factor*(T+C*heads[k]/2)

def evaluate(L,Z,beta=65/192,nu=.43,power=1.5,switch=None,cuts=cuts0,opts=options,tableZ=None,optimal=False,uppercap=None,design=False):
    assert Z<logs[-1]
    cap=bisect_right(logs,Z)
    V=volume[cap]
    scale=6*exp(-L/2)*50/193/V
    roots=[]
    for k in range(2,24):
        for order in (3,5):
            M,A,C=abc(k,cap,cap,(order,))
            roots.append((M/V-scale*C,k,order))
    base,root_k,root_order=max(roots)
    upper=beta if switch is None else switch
    speeds=[nu]*len(cuts) if isinstance(nu,(float,int)) else nu
    gates=[log(u)+v*(L-68) for u,v in zip(cuts,speeds)]
    assert gates==sorted(gates)
    tscale=((tableZ or Z)/6.5)**power
    rows=[]
    fixedcap=bisect_right(logs,uppercap) if uppercap is not None else cap
    for k,l,m,d in opts:
        l=min(fixedcap,max(k,round(l*tscale)))
        m=min(fixedcap,max(l,round(m*tscale))) if m else fixedcap
        rows.append(abc(k,l,m,tuple(map(int,str(d)))))
    if optimal:
        # Crossing locations select admissible upper weights; their optimality is optional.
        rawrows=rows; rows=[]; gates=[]; selected=[]
        def value(i,v):
            M,A,C=rawrows[i]
            return M/(exp(v)-1)+scale*V*(A*v+C)
        for j in range(81):
            v=Z+(upper*L-Z)*j/80
            winning=min(range(len(rawrows)),key=lambda i:value(i,v))
            if not rows:
                rows.append(rawrows[winning])
                selected.append(winning)
                previous=winning
            elif previous!=winning:
                lo=Z+(upper*L-Z)*(j-1)/80;hi=v
                for _ in range(30):
                    mid=(lo+hi)/2
                    if value(winning,mid)<value(previous,mid):hi=mid
                    else:lo=mid
                gates.append((lo+hi)/2)
                rows.append(rawrows[winning]);selected.append(winning);previous=winning
        if design:return [v/L for v in gates],selected
    entries=[i for i in range(len(rows)) if (gates+[1e4])[i]>Z and ([0]+gates)[i]<upper*L]
    rows=[rows[i] for i in entries]
    intervals=[min(gates[i],upper*L) if i<len(gates) else upper*L for i in entries]
    M=list(accumulate((r[0] for r in rows),max))
    A=list(reversed(list(accumulate((r[1] for r in reversed(rows)),max))))
    C=list(reversed(list(accumulate((r[2] for r in reversed(rows)),max))))
    starts=[Z]+intervals[:-1]
    p=primes[cap-1]
    D=.5+sum(1/v for v in primes[:cap])-log(log(p))-.261497213
    if Z>log(p):
        D-=log(Z/log(p))
    small=.002584-sum(1/(v*(v-1)) for v in primes[:cap] if v>71)
    harmonic=M[0]*(small-D)+M[-1]*.000223
    spec=0.
    for idx,(u,v) in enumerate(zip(starts,intervals)):
        fee=M[idx]*log(v/u)
        harmonic+=fee
        if idx:
            harmonic+=(M[idx]-M[idx-1])*(1.52/(exp(u)*u)+(.000222 if u>log(1e8) else 0))
        nextA=A[idx+1] if idx+1<len(A) else 0
        nextC=C[idx+1] if idx+1<len(C) else 0
        spec+=(A[idx]-nextA)*1.002*exp(v)+(C[idx]-nextC)*exp(v)/v*(1+1.5/v)
    ordinary=base-harmonic/(2*V)-scale*spec/2-12*exp(-L/2)
    sq=0.
    if switch is not None:
        def rate(x):
            radius=min(exp(Z),(1.40 if L<90 else 1.42)*exp((.25-x/2)*L)/L**.5)
            den=.28337*(log(radius)+2.13)-4/15-14/radius
            return .375/(V*den)
        for j in range(30):
            u=switch+(beta-switch)*j/30;v=switch+(beta-switch)*(j+1)/30
            sq+=rate(v)*log(v/u)/2
        sq+=rate(beta)*.000445/2
    return ordinary-sq,(base,scale*spec/2,harmonic/(2*V),sq), (root_k,root_order)

if __name__=='__main__':
    for L in (80,90,100):
        for Z in (3*L/32,7.5,8.4):
            for sq in (None,.2625,.28,.30):
                r,info,root=evaluate(L,Z,switch=sq)
                print(L,Z,sq,round(r,6),root,*(round(v,6) for v in info))
