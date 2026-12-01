"""Upper Darboux sums in the physical variable, uniform for 200 <= log N <= 201."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "our-proof-chen-source" / "certificate"))
from bounds import I, SCALE, exp, log


def q(x):
    return Q(str(x))


def up(z):
    return Q(z.hi, SCALE)


def dn(z):
    return Q(z.lo, SCALE)


def eu(z):
    return up(exp(z))


def lu(z):
    return up(log(z))


def rt(z):
    return Q(isqrt(z.numerator * SCALE**2 // z.denominator) + 1, SCALE)


def ceil(z):
    return -((-z.numerator) // z.denominator)


def rnd(z):
    return Q(ceil(z * SCALE), SCALE)


def disp(z):
    return f"{ceil(z * 10**12)/10**12:.12f}"


def charges():
    rules = []
    primes = [p for p in range(2, 252) if all(p % n for n in range(2, isqrt(p)+1))]
    old = []
    bigtail = 2 * q(".00022817") * q("143/120") * eu(Q(1,498))
    bigtail += 2 * (eu(Q(1,18))-1) / 5000
    v = Q(1)
    for r in primes[1:]:
        if r >= 11:
            g, c = Q(1,r-1), 3*q(".7397")/(q(".99889")*v)
            av = rnd(sum((Q(1,2) if i in (0,4) else 1)*eu(-c/(1-g*i/4))
                         for i in range(5))/4)
            ds = next(q(a) for limit,a in [(11,".019678"),(13,".018661"),(17,".017953"),
                       (19,".017369"),(43,".018752"),(107,".020857"),(149,".021700"),
                       (251,".023743")] if r<=limit)
            # Check that this constant bounds the mean count for each possible label.
            t = 200*q(".460")/q(".99889")-c/(1-g)
            vwheel = Q(48,210)
            for small in (11,13,17,19):
                if small<=r:
                    vwheel*=Q(small-1,small)
            A = 8 if r==11 else 16 if r==13 else 32 if r==17 else 64
            import importlib
            density_module = importlib.import_module("r005-sparse-check")
            assert density_module.density(t,vwheel,A) <= ds
            for p in [1]+old:
                phi_r,phi_p=r-1,max(1,p-1)
                facs=[(1,1),(r,phi_r)] if p==1 else [(1,1),(r,phi_r),(p,phi_p),(r*p,phi_r*phi_p)]
                for k,phi_k in facs:
                    w=Q(phi_k,phi_r*phi_p)
                    rules.append((k,rnd(w),av,rt(3*ds),rt(8*q(".053"))))
                    bigtail+=2*w*av*(eu(Q(1,2*(r-2)))-1)
            old.append(r)
        v*=Q(r-2,r-1)
    rules.append((1,Q(1),Q(1,5000),rt(3*q(".123")),rt(8*q(".123"))))
    return rnd(bigtail),rules


def cap_table(steps=400):
    tail,rules=charges()
    by_k={}
    for k,w,t,base,slope in rules:
        by_k.setdefault(k,[]).append((w,t,base,slope))
    out={}
    for j in range(138*steps//400, ceil(q(".455")*steps)+1):
        h=min(Q(j,steps),q(".45375")+q(".0125")/200)
        threshold=eu(402*max(Q(0),h-q(".3475")))/q("1.44")**2
        z=eu(200*(h-q(".460")/q(".99889")))/2
        result=tail
        for k,group in by_k.items():
            G=z/k
            if k < threshold:
                for w,t,base,slope in group:
                    extra=min(2*t, slope*G, slope*rt(G*t))
                    result+=w*min(2*t,base*t+extra)
            else:
                result+=sum(w*base*t for w,t,base,slope in group)
        out[j]=rnd(result)
    base=rnd(tail+sum(w*t*base for _,w,t,base,_ in rules))
    return base,out


def geometry(base,table,row,ticks,steps):
    a,A,b,B,c,C,m,w=map(q,row)
    e=q(".0125")/200
    a,A,b,B,c,C=a-e,A+e,b-e,B+e,c-e,C+e
    def err(x):
        return q(".24")*200*x*eu(-100*x)
    pair_error=err(a)/(600*b)+err(b)*(lu(A/a)+err(a))
    if m==1 and min(A,B)>max(a,b):
        pair_error+=(lu(min(A,B)/max(a,b))+err(max(a,b)))**2
    single_error=err(c)
    start,end=(a+b)*ticks,ceil((1-c)*ticks)
    start=start.numerator//start.denominator
    decA,decB=exp(Q(-600,ticks)),exp(Q(-1000,ticks))
    ar=br=Q(0)
    pair,single=[],[]
    for i in range(start,end):
        l,u=Q(i,ticks),Q(i+1,ticks)
        lo,hi=max(a,l-B),min(A,u-b)
        src=lu(hi*(l-lo)/(lo*(l-hi)))/l if lo<hi else Q(0)
        nxt=rnd(up(decA)*ar+(1-dn(decA))*src/600)
        pair.append(max(ar,nxt)+pair_error)
        ar=nxt
    for i in range(end-1,start-1,-1):
        l,u=1-Q(i+1,ticks),1-Q(i,ticks)
        src=1/max(c,l) if max(c,l)<min(C,u) else Q(0)
        nxt=rnd(up(decB)*br+(1-dn(decB))*src/1000)
        single.append(max(br,nxt)+single_error*eu(-1000*max(Q(0),l-C)))
        br=nxt
    norm=part=Q(0)
    for i,(A2,B2) in enumerate(zip(pair,reversed(single)),start):
        y=min(C,1-Q(i,ticks))
        h=ceil(y*steps)
        charge=table.get(h,base) if y>q(".3475") else base
        if y<=q(".3475")+q(".0125")/200:
            charge=base   # every local character block is diagonal for this complete range
        nrm=w*Q(201,ticks)*rt(m*A2*B2)*Q(201,200)
        norm+=nrm
        part+=nrm*charge
    pref=q(".555")/q(".7397")*q("2.5")*200**2*eu(200*(q(".460")/q(".99889")-Q(1,2)))
    return rnd(norm),rnd(part*pref)


def main(ticks=2000,steps=400):
    rows=[[".0925",".305",".305",".45375",".305",".45375","1","1/4"],
          [".0925",".305",".45375",".6025",".305",".45375","1","1/2"],
          [".305",".3475",".305",".3475",".305",".3475","2","1/6"],
          [".305",".3475",".3475",".39",".305",".3475","1","2"]]
    rows[3][-1]="1/2"
    base,table=cap_table(steps)
    values=[geometry(base,table,row,ticks,steps) for row in rows]
    print("base",disp(base),"norms",[disp(v) for v,_ in values],
          "charges",[disp(v) for _,v in values],"total",disp(sum(x for _,x in values)))
    print("caps",[(i,disp(v)) for i,v in table.items() if i%4==0])

if __name__=="__main__":
    main(*map(int,sys.argv[1:]))
