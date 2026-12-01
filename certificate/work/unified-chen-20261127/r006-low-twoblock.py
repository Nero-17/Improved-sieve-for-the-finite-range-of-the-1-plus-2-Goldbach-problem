"""Moving continuous q thresholds with the sparse upper polynomial."""
import runpy,sys,math
from functools import cache
from pathlib import Path
from fractions import Fraction as Q
here=Path(__file__).parent
R=runpy.run_path(str(here/'r006-low-opt.py'))['R']
template=runpy.run_path(str(here.parent/'r2-ordinary-template.py'))
fixed=template['check'];I=R['I'];fmt=R['as_text'];scale=R['scale'];log=R['log']
from math import prod
def candidates(Z,t):
    rules=fixed['library']['Rules'](Z,t)
    source=template['source'];opts=set();num=rules.N
    for shapes in source[:3]:
        for k,l,m,n in shapes:
            deg=tuple(map(int,str(n)))
            for rat in [.45,.65,.85,1.,1.3,1.7,2.2]:
                for du in [-1,0,1]:
                    kk=max(1,k+du);ll=min(num,max(kk,round(l*rat)))
                    mm=num if m==0 else min(num,max(ll,round(m*rat)))
                    opts.add((kk,ll,mm,deg))
    return rules,[(rules.rule(k,l,m,h,True),(k,l,m,h)) for k,l,m,h in sorted(opts)]
def getrows(l,r,z,beta,cap,n,rate):
    L=(l+r)/2;rules,opt=candidates(z,L)
    ff=6*math.exp(-L/2);s=50/193
    rows=[]
    for v,opt in opt:
        a,b,d=v[:3];k=opt[0]
        mass=d/(s*ff);root=a-.61*ff*mass
        moment=(b/ff-(-.29+.00001+s*rules.sums['L'][k]/2)*mass)/s+mass*rules.sums['L'][k]/2
        rows.append((root,mass,moment,opt))
    low=z+rate*(L-l);hi=max(beta*l+rate*(L-l),beta*L)+.08
    pts=[low+(hi-low)*j/n for j in range(n+1)]
    curr=None;cuts=[];opts=[]
    for u,v in zip(pts,pts[1:]):
        x=(u+v)/2;c=ff*s*math.exp(x)
        sub=rows if curr is None else [a for a in rows if a[0]>=curr[0]-1e-11 and a[1]<=curr[1]+1e-8 and a[2]<=curr[2]+1e-8]
        new=min(sub,key=lambda a:a[0]+c*(a[1]*x+a[2]))
        if curr is None or new[3]!=curr[3]:
            if curr is not None:cuts.append(2*round(math.exp(u-rate*(L-l))/2))
            opts.append(new[3]);curr=new
    root=runpy.run_path(str(here/'r006-low-opt.py'))['tables'](cap,True)
    root=max(root,key=lambda v:v[0]-6*50/193*math.exp(-l/2)*v[2])[3]
    return cuts,opts,(root[0],root[2])
def abc(opt,ps):
    k,l,m,hs=opt
    AA=lambda lo,hi,name:fixed['block_arrays'](ps[lo:hi],name)
    uh,uv=AA(k,l,'h');wh,wv=AA(l,m,'h')
    ux,ul=AA(k,l,'x');wx,wl=AA(l,m,'x')
    ug=AA(k,l,'g')[0];wg=AA(l,m,'g')[0]
    G=C=T=I(0)
    assert (ug[1]+wg[1]).hi<I(3).lo
    for j,h in enumerate(hs):
        if j>m-l:break
        for i in range(min(h,l-k)+1):
            G+=(-1)**(i+j)*ug[i]*wg[j]
            C+=ux[i]*wx[j];T+=ul[i]*wx[j]+ux[i]*wl[j]
            extra=2*((ug[1] if i<h else I(0))+(wg[1] if j+1<len(hs) and i<=hs[j+1] else I(0))-1).positive()
            C+=extra*uh[i]*wh[j];T+=extra*(uv[i]*wh[j]+uh[i]*wv[j])
    V=R['V'](ps[:k]);A=2**k*V*C
    return Q((V*G).hi,scale),Q(A.hi,scale),I(Q((2**k*V*T+A*sum(log(p) for p in ps[:k])/2).hi,scale))
if __name__=='__main__':
    lo,hi,beta,Z=map(Q,sys.argv[1:5]);head=int(sys.argv[5]);n=int(sys.argv[6]);speed=Q(sys.argv[7])
    cap=max(p for p in R['primes'] if R['log'](p).hi<R['I'](Z).lo);ps=tuple(p for p in R['primes'] if p<=cap)
    cc=getrows(float(lo),float(hi),float(Z),float(beta),cap,n,float(speed))
    print('RULE',cap,cc,flush=True)
    oo=R['ordinary_moving'](lo,hi,beta,cap,1,speed,cc,lambda r:abc(r,ps),True)
    for w in list(map(int,sys.argv[8:])) or [cap]:
        costs=R['wheel'](lo,hi,beta,Z,head,cap,w,True,-2,cap)
        sq=R['square'](lo,hi,Z,cap)
        net=Q(min(x.lo for x in oo)-max((a+b).hi for a,b in costs)-sq.hi,scale)
        print('O',[fmt(x,False,7) for x in oo],'C',[(fmt(a,True,7),fmt(b,True,7)) for a,b in costs],'SQ',fmt(sq,True,8),'NET',w,fmt(I(net),False,7),flush=True)
