"""A fourth-order inner and quadratic outer switching weight."""
from fractions import Fraction as Q
from math import prod
def data(R,head,mid,cap,w):
    assert head<mid<=cap<w
    ps=R['primes'];I=R['I'];mult=R['multiply'];root=R['root'];log=R['log']
    H=[p for p in ps if p<=head];U=[p for p in ps if head<p<=mid];W=[p for p in ps if mid<p<=cap]
    def cross(scal,U,k):
        ee=[Q(1)]+[Q(0)]*k
        for v in U:
            for i in range(k,0,-1):ee[i]+=scal(v)*ee[i-1]
        return ee
    g=lambda p:Q(1,p-1)
    uu=cross(g,U,4)
    B=[sum((-1)**i*uu[i] for i in range(j+1)) for j in range(5)]
    low=sup=sum(g(p) for p in W);squares=sum(g(p)**2 for p in W)
    boxes=R['tail_boxes'](cap,w)
    for a,b,n,m,left,right in boxes:
        low+=n/(m-1);squares+=n/(m-1)**2
        sup+=left/(a-1)+right/(b-1)
    assert sup+uu[1]<2 and 0<=low<=sup and B[2]>0 and B[3]>sup*B[2]
    m=(B[4]-low*B[3]+(low*low-squares)*B[2]/2)/R['V'](U+W)
    def moments(_=None):
        answer=[]
        for sig in (0,1):
            def val(p):
                return root(I(Q(2*p-3,p*(p-2)))) if sig else I(1)
            headmom=[I(1),I(0),I(0)]
            for p in H:
                v=val(p);lp=log(p)
                headmom=mult(headmom,[1+v,v*lp,v*lp*lp])
            def es(P,d):
                e=[[I(i==0),I(0),I(0)] for i in range(d+1)]
                for p in P:
                    v=(1-g(p))*val(p);lp=log(p)
                    x=[v,v*lp,v*lp*lp]
                    for j in range(d,0,-1):e[j]=[a+b for a,b in zip(e[j],mult(e[j-1],x))]
                return e
            u=es(U,4);w2=es(W,2)
            high=[I(0),I(0),I(0)]
            for a,b,n,mean,left,right in boxes:
                for j in range(3):
                    def power(x):return prod([log(x)]*j,start=I(1))
                    high[j]+=(root(I(2))*(left*power(a)/root(I(a))+right*power(b)/root(I(b))) if sig else n*power(mean))
            w2[2]=[a+b+c/2 for a,b,c in zip(w2[2],mult(w2[1],high),mult(high,high))]
            w2[1]=[a+b for a,b in zip(w2[1],high)]
            x=[I(0),I(0),I(0)]
            for j in range(3):
                for i in range(5-j):
                    x=[a+b for a,b in zip(x,mult(u[i],w2[j]))]
            ans=mult(headmom,x);ans[0]-=1;answer.append(ans)
        return answer
    return m,moments
