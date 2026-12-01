"""Eight conductor rows, five cap evaluations, and 18 physical intervals."""
from fractions import Fraction as Q
from math import isqrt
from importlib import import_module

shared=import_module("r005-nested")
q,rt,eu,lu,up,rnd,disp=[getattr(shared,key) for key in ("q","rt","eu","lu","up","rnd","disp")]
from bounds import I, exp, log

def cap_rows(separate_small=True):
    primes=[p for p in range(11,252) if all(p%t for t in range(2,isqrt(p)+1))]
    table=[[[Q(0),Q(0),Q(0)] for j in range(4)] for i in range(2)]
    tail=2*q(".00022817")*Q(143,120)*eu(Q(1,498))+2*(eu(Q(1,18))-1)/5000
    V,s1,s2=Q(5,16),Q(0),Q(0)
    for n,r in enumerate(primes):
        lam=3*q(".7397")/(q(".99889")*V)
        t=sum((Q(1,2) if j in (0,4) else 1)*eu(-lam/(1-Q(j,4*(r-1))))
              for j in range(5))/4
        de=next(q(value) for limit,value in [(11,".019678"),(13,".018661"),(17,".017953"),
                (19,".017369"),(43,".018752"),(107,".020857"),(149,".021700"),
                (251,".023743")] if r<=limit)
        alpha=rt(3*de)
        mass=[(1+s1)/(r-1),1+s1,Q(n,r-1),Q(n)]
        moment=[(1+s1)/(r-1),(1+s1)/r,s2/(r-1),s2/r]
        row=table[int(separate_small and r>19)]
        for j in range(4):
            row[j][0]+=mass[j]*t
            row[j][1]+=mass[j]*t*alpha
            row[j][2]+=moment[j]
        remainder=Q(1,498)+sum(Q(1,p*(p-1)) for p in primes if p>r)
        tail+=2*t*sum(mass)*(eu(remainder)-1)
        V*=Q(r-2,r-1)
        s1+=Q(1,r-1)
        s2+=Q(1,r)
    flat=[(rnd(t),rnd(a),rnd(d),q(".053")) for group in table for t,a,d in group]
    flat.append((Q(1,5000),rt(3*q(".123"))/5000,Q(1),q(".123")))
    base=tail+sum(a for _,a,_,_ in flat)
    hs=list(map(q,[".4",".42",".435",".445",".4538125"]))
    coeff={}
    for h in hs:
        z=eu(200*(h-q(".460")/q(".99889")))/2
        coeff[h]=tail+sum(min(2*t,a+min(2*t,rt(8*d0)*z*d,rt(8*d0*z*d*t)))
                          for t,a,d,d0 in flat)
    return base,coeff,flat


def area(a,A,b,B,left,right):
    l,u=max(left,a+b),min(right,A+B)
    if l>=u:
        return Q(0)
    points=sorted({l,u}|{x for x in (a+B,A+b) if l<x<u})
    total=Q(0)
    def primitive(v):
        return v*(log(v)-1)
    for l,u in zip(points,points[1:]):
        mid=(l+u)/2
        def moving(v):
            return primitive(u-v)-primitive(l-v)
        t=(log(A)*(u-l)-moving(A)) if mid>A+b else (moving(b)-log(b)*(u-l))
        t+=(log(B)*(u-l)-moving(B)) if mid>a+B else (moving(a)-log(a)*(u-l))
        total+=max(Q(0),up(t)/l)
    return total


def geometry(base,coeff,parameters):
    a,A,b,B,c,C,m,w=map(q,parameters)
    delta=q(".0125")/200
    a,A,b,B,c,C=a-delta,A+delta,b-delta,B+delta,c-delta,C+delta
    def err(u):
        return q(".24")*200*u*eu(-100*u)
    transfer=err(a)/(600*b)+err(b)*(lu(A/a)+err(a))
    if m==1 and min(A,B)>max(a,b):
        transfer+=(lu(min(A,B)/max(a,b))+err(max(a,b)))**2
    start,end,edge=a+b,1-c,1-C
    points=[edge-q(".009"),edge]
    if C>q(".4"):
        points += [1-h for h in coeff]
    points=sorted({start,end}|{x for x in points if start<x<end})
    result=Q(0)
    bands=[]
    prefactor=q(".555")/q(".7397")*q("2.5")*200**2*eu(200*(q(".460")/q(".99889")-Q(1,2)))*Q(201,200)
    for l,u in zip(points,points[1:]):
        y0,y1=1-u,1-l
        active=area(a,A,b,B,l,u)
        history=Q(0)
        if l>a+b:
            low=l-q(".009")
            plo,phi=max(a,low-B),min(A,l-b)
            density=lu(phi*(low-plo)/(plo*(low-phi)))/low if phi>plo else Q(0)
            history=(density+min(A-a,B-b)/(a*b)*eu(-600*q(".009")))/600
        window_low,window_high=max(c,y0),min(C,y1)
        one=lu(window_high/window_low) if window_high>window_low else Q(0)
        if y0>c:
            one+=eu(-1000*max(Q(0),y0-C))/(1000*c)
        pa=(1-shared.dn(exp(-600*(u-l))))*(active+history)+600*(u-l)*transfer
        si=(1-shared.dn(exp(-1000*(u-l))))*one+1000*(u-l)*err(c)*eu(-1000*max(Q(0),y0-C))
        if window_high>window_low:
            correction=(shared.dn(exp(-1000*(y1-window_high)))-eu(-1000*(y1-window_low)))/(1000*window_high)
            si-=max(Q(0),correction-eu(-1000*(u-l))*lu(window_high/window_low))
        cap=base if C<q(".4") else next(t for h,t in coeff.items() if min(C,y1)<=h)
        value=prefactor*w*rt(m*pa*si/15)*cap
        result+=value
        bands.append(disp(value))
    print(len(bands),bands,disp(result))
    return result


if __name__=="__main__":
    import sys
    base,coeff,cap=cap_rows("--four" not in sys.argv)
    print("base",disp(base),"cap",[(str(h),disp(v)) for h,v in coeff.items()])
    for t,a,d,_ in cap:
        print(*map(disp,(t,a,d)))
    rows=[[".0925",".305",".305",".45375",".305",".45375","1","1/4"],
          [".0925",".305",".45375",".6025",".305",".45375","1","1/2"],
          [".305",".3475",".305",".3475",".305",".3475","2","1/6"],
          [".305",".3475",".3475",".39",".305",".3475","1","1/2"]]
    print("whole",disp(sum(geometry(base,coeff,row) for row in rows)))
