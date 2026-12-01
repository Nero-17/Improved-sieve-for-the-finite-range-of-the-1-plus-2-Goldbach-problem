"""Choose a short fixed ordinary table; verification uses exact coefficients."""
from math import exp,log,prod, floor
from pathlib import Path
from functools import cache
import runpy,sys
R=runpy.run_path(str(Path(__file__).with_name('r006-low-check.py')))
ps=R['primes'];Q=R['Q'];fmt=R['as_text']
@cache
def tables(cap,odd):
    ans=[]
    for i,head in enumerate(ps[:12]):
        if head>cap:break
        vh=prod((p-2)/(p-1) for p in ps[:i+1])
        for n in ([1,3,5] if odd else [0,2,4]):
            M=[1]+[0.]*n;A=[1]+[0.]*n;C=[0.]*(n+1);g=0.
            for t in [head]+[p for p in ps if head<p<=cap]:
                if t!=head:
                    prob=1/(t-1);g+=prob
                    for j in range(n,0,-1):
                        M[j]-=M[j-1]*prob
                        C[j]+=(1-2*prob)*C[j-1]+A[j-1]*(1-prob)*log(t)
                        A[j]+=A[j-1]*(1-2*prob)
                if g>=1:break
                if odd and t!=cap:continue
                if n==0 and t>head:continue
                m=vh*sum(M); a=vh*2**(i+1)*sum(A);c=.5*a*sum(log(p) for p in ps[:i+1])+vh*2**(i+1)*sum(C)
                ans.append((m,a,c,(head,t,n)))
    return ans
def choose(lo,hi,beta,cap,n=14,speed=.43):
    L=(lo+hi)/2;Z=log(cap); midpoint=beta*L
    roots=tables(cap,True);root=max(roots,key=lambda v:v[0]-6*50/193*exp(-lo/2)*v[2])[3]
    upper=tables(cap,False)
    head0=Z+speed*(L-lo)
    bb=max(beta*lo+speed*(L-lo),midpoint)+.08
    points=[head0+(bb-head0)*j/n for j in range(n+1)]
    cuts=[];rules=[];active=None
    for j,(aa,zz) in enumerate(zip(points,points[1:])):
        u=(aa+zz)/2
        cost=6*50/193*exp(u-L/2)
        opts=upper if active is None else [v for v in upper if v[0]>=active[0]-1e-12 and v[1]<=active[1]+1e-10 and v[2]<=active[2]+1e-10]
        new=min(opts,key=lambda v:v[0]+cost*(v[1]*u+v[2]))
        if active is None or active[3]!=new[3]:
            if active:
                cut=int(exp(aa-speed*(L-lo)))
                cuts.append(cut if cut%2==0 else cut+1)
            rules.append(new[3]);active=new
    return cuts,rules,(root[0],root[2])
if __name__=='__main__':
    lo,hi,beta,Z=map(Q,sys.argv[1:5]);head,cap=map(int,sys.argv[5:7]);n=int(sys.argv[7]);speed=Q(sys.argv[8])
    cc=choose(float(lo),float(hi),float(beta),cap,n,float(speed))
    print('RULE',cc,flush=True)
    o=R['ordinary_moving'](lo,hi,beta,cap,1,speed,cc,refine=True)
    for sift in list(map(int,sys.argv[9:])) or [cap]:
        costs=R['wheel'](lo,hi,beta,Z,head,cap,sift,True,-2)
        net=min(x.lo for x in o)-max((a+b).hi for a,b in costs)
        for L,ord,(a,b) in zip((lo,hi),o,costs):
            print('END',sift,L,*[fmt(v,False,9) for v in [ord,ord-a-b-Q('.00231022')]],fmt(a+b,True,9),flush=True)
        print('NET',sift,fmt(R['I'](Q(net,R['scale'])-Q('.00231022')),False,9),flush=True)
