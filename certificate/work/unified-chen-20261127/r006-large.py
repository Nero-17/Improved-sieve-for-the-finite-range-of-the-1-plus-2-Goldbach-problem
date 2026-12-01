"""Uniform outer-conductor bounds for L>=175 using the R005 short table."""
from importlib import import_module
from fractions import Fraction as Q
from math import isqrt

p=import_module("r005-nested-paper")
q,rt,eu,lu,rnd,disp,I=p.q,p.rt,p.eu,p.lu,p.rnd,p.disp,p.I

def first_density(L,divisor,top_r,wheel,rounding,parity,cubic=False):
    if cubic:
        logf=(L-lu(q("3.9"))-2*lu(divisor*top_r**2))/3
    else:
        logf=q(".3475")*L+p.shared.dn(p.log(q(".72")))-lu(top_r)-lu(divisor)/2
    U=q(".158")*L
    assert logf>U
    eps=q(".00136")+14*(1+(logf-U)/2)*eu((U-logf)/2)
    bound=(wheel+eps)/2 if parity else wheel
    return min(wheel+rounding*eu(-logf),
               bound*(q(".158")*L)/logf+2*rounding*q("1.01624")*eu(U-logf)/logf)

def caps(L,theta,physical_scale=q(".99889"),moving=False,full_g=False,balanced=False,cubic=False,original_low=False,smooth=False,label_product=q(".7397")):
    primes=[r for r in range(11,252) if all(r%t for t in range(2,isqrt(r)+1))]
    groups=[[[Q(0)]*3 for j in range(4)] for i in range(2)]
    tail=2*(eu(Q(1,18))-1)/5000
    V,s1,s2=Q(5,16),Q(0),Q(0)
    wheel=Q(48,210)
    U=q(".158")*L
    var=q("1.01624")*(U*U+1)/2
    shift=min(Q(20),U-q("4.2")) if moving else Q(20)
    rmax=251
    worst_D=1 if original_low else 105
    dsmall=first_density(L,worst_D,rmax,Q(16,77),8,True,cubic) if moving else q(".053")
    wheel19=Q(16,77)*Q(12,13)*Q(16,17)*Q(18,19)
    dmid=first_density(L,worst_D,5000,wheel19,64,True,cubic) if moving else q(".053")
    dbig=first_density(L,worst_D,1,Q(48,210),8,False,cubic) if moving else q(".123")
    if smooth:
        smooth_density=import_module("r006-smooth").density
        def fmin(R):
            if cubic:
                return (L-lu(q("3.9"))-2*lu(worst_D*R**2))/3
            return q(".3475")*L+p.shared.dn(p.log(q(".72")))-lu(R)-lu(worst_D)/2
        dsmall=min(dsmall,smooth_density(L,200,11,Q(16,77),8,True,fmin(251)))
        dmid=min(dmid,smooth_density(L,200,251,wheel19,64,True,fmin(5000)))
        dbig=min(dbig,smooth_density(L,200,7,Q(48,210),8,False,fmin(1)))
    densities=[]
    for n,r in enumerate(primes):
        C=8 if r==11 else 16 if r==13 else 32 if r==17 else 64
        if r<=19:
            wheel*=Q(r-1,r)
        lam=3*label_product/(physical_scale*V)
        t=sum((Q(1,2) if j in (0,4) else 1)*eu(-lam/(1-Q(j,4*(r-1))))
              for j in range(5))/4
        low=theta*L-lam*(r-1)/(r-2)
        eps0=(q(".00136")+14*(1+(low-q("5.5"))/2)*eu((q("5.5")-low)/2)) if moving else q(".0014")
        assert low>shift+q("5.5")
        ds=((wheel+eps0)*eu(q("-5.5"))/2+C*eu(-low)
             +(wheel*((U-q("1.5")-shift)**2+var)+q(".00136")*((U-q("1.5")+shift)**2+var)
              +61*(1+low/2)*eu(U-low/2)
              +C*(q("1.01624")+shift*eu(-U))**2*eu(2*U-low))
             /(2*(low-q("5.5")-shift)**2))
        ds=min(ds,dsmall)
        if smooth:
            ds=min(ds,smooth_density(L,200,r,wheel,C,True,low))
        densities.append(ds)
        alpha=rt(3*ds)
        mass=[(1+s1)/(r-1),1+s1,Q(n,r-1),Q(n)]
        moment=[(1+s1)/(r-1),(1+s1)/r,s2/(r-1),s2/r]
        if full_g:
            rest=eu(-s1)
            mass=[rest,Q(0),Q(0),Q(n)]
            moment=[rest/r,Q(0),Q(0),s2/r]
        row=groups[int(r>19)]
        for i in range(4):
            row[i][0]+=mass[i]*t
            row[i][1]+=mass[i]*t*alpha
            row[i][2]+=moment[i]
        remainder=Q(1,498)+sum(Q(1,s*(s-1)) for s in primes if s>r)
        tail+=2*t*sum(mass)*(eu(remainder)-1)
        V*=Q(r-2,r-1)
        s1+=Q(1,r-1)
        s2+=Q(1,r)
    rows=[(rnd(t),rnd(a),rnd(d),dsmall) for g in groups for t,a,d in g]
    endpoints=[(251,54),(300,62),(400,78),(500,95),(700,125),
               (1000,168),(1500,239),(2500,367),(5000,669)]
    exact=sum(Q(1,r)+Q(1,r-1) for r in primes)
    p_upper=mass_upper=Q(0)
    for (l,nl),(u,nu) in zip(endpoints,endpoints[1:]):
        p_upper+=(nu-nl)*(Q(1,l)+Q(1,l-1))
        mass_upper+=Q((nu-4)*(nu-3)-(nl-4)*(nl-3),2*l**3)
    mid_mass=mass_upper*Q(251,250)*(1+(exact+p_upper)/(2*50)+Q(1,500))
    mid_inv=(1+exact)*p_upper+p_upper*p_upper/2
    if full_g:
        mid_mass=mass_upper
        mid_inv=(1+exact/2)*p_upper/2+p_upper*p_upper/8
    tail+=2*mid_mass*(eu(Q(1,498))-1)
    rows.append((mid_mass,rt(3*dmid)*mid_mass,mid_inv,dmid))
    rows.append((Q(1,5000),rt(3*dbig)/5000,Q(1),dbig))
    base=None
    hs=[q(".4"),q(".42"),q(".435"),q(".445"),q(".45375")+q(".0125")/L]
    coeff={}
    for h in [Q(0)]+hs:
        z=eu(L*(h-theta))/2 if h else Q(0)
        def estimate(D):
            gain=rt(Q(2,3)) if balanced or (D>1 and (not moving or original_low)) else Q(1)
            return tail+sum(min(2*m,gain*al+min(2*m,rt(8*d0)*z*iv/D,rt(8*d0*z*iv*m/D)))
                            for m,al,iv,d0 in rows)
        by_D={D:estimate(D) for D in (1,3,5,7,15,21,35,105)}
        by_N=[]
        for mask in range(8):
            choices={1:Q(1,2**mask.bit_count())}
            for index,prime in enumerate((3,5,7)):
                if not mask&(1<<index):
                    active=Q(prime-1,2*(prime-2))
                    choices={key:val for d,w in choices.items()
                             for key,val in ((d,w*(1-active)),(d*prime,w*active))}
            by_N.append(sum(w*by_D[d] for d,w in choices.items()))
        if h:
            coeff[h]=max(by_N)
        else:
            base=max(by_N)
    return base,coeff,rows,densities


def chord_area(a,A,b,B,left,right):
    left,right=max(left,a+b),min(right,A+B)
    if left>=right:
        return Q(0)
    points=sorted({left,right}|{x for x in (a+B,A+b) if left<x<right})
    mass=Q(0)
    for l,u in zip(points,points[1:]):
        midpoint=(l+u)/2
        def constant(c):
            return p.log(c)*(u-l)*(u+l)/2
        def moving(c):
            def primitive(z):
                t=z-c
                J=t*(p.log(t)-1)
                K=(t*t/2)*(p.log(t)-Q(1,2))+c*J
                return (u+l)*J-K
            return primitive(u)-primitive(l)
        v=(constant(A)-moving(A)) if midpoint>A+b else (moving(b)-constant(b))
        v+=(constant(B)-moving(B)) if midpoint>a+B else (moving(a)-constant(a))
        mass+=max(Q(0),p.up(v)/(l*u))
    return mass


def geometry(L,theta,base,coeff,box,sieve_product=q(".73956"),central=None,cubic=False,sharp=False):
    a,A,b,B,c,C,m,w=map(q,box)
    delta=q(".0125")/L
    a,A,b,B,c,C=a-delta,A+delta,b-delta,B+delta,c-delta,C+delta
    def err(z):
        return q(".24")*L*z*eu(-L*z/2)
    transfer=err(a)/(3*L*b)+err(b)*(lu(A/a)+err(a))
    if m==1 and min(A,B)>max(a,b):
        transfer+=(lu(min(A,B)/max(a,b))+err(max(a,b)))**2
    l0,l1,edge=a+b,1-c,1-C
    points=[edge-q(".009"),edge]
    cut=(Q(2,3)-(2*lu(q("3.9"))+lu(105*5000**2))/(3*L) if cubic else
         q(".695")+p.shared.dn(p.log(q(".72")**2))/L)
    if central is not None:
        points.append(cut)
    if C>q(".4"):
        points.extend(1-z for z in coeff)
    points=sorted({l0,l1}|{x for x in points if l0<x<l1})
    pref=q(".555")/sieve_product*q("2.5")*L**2*eu(L*(theta-Q(1,2)))*(1+Q(1,L))
    result=Q(0)
    for l,u in zip(points,points[1:]):
        y0,y1=1-u,1-l
        hist=Q(0)
        if l>l0:
            v=l-q(".009")
            plo,phi=max(a,v-B),min(A,l-b)
            density=lu(phi*(v-plo)/(plo*(v-phi)))/v if phi>plo else Q(0)
            hist=(density+min(A-a,B-b)/(a*b)*eu(-3*L*q(".009")))/(3*L)
        vl,vu=max(c,y0),min(C,y1)
        inside=lu(vu/vl) if vu>vl else Q(0)
        out=eu(-5*L*max(Q(0),y0-C))/(5*L*c) if y0>c else Q(0)
        area=chord_area(a,A,b,B,l,u) if sharp else p.area(a,A,b,B,l,u)
        pa=(1-p.shared.dn(p.exp(-3*L*(u-l))))*(area+hist)+3*L*(u-l)*transfer
        if sharp:
            v=max(l,u-q(".009"))
            plo,phi=max(a,u-B),min(A,v-b)
            dlo=p.shared.dn(p.log(phi*(u-plo)/(plo*(u-phi))))/u if phi>plo else Q(0)
            credit=dlo*(1-eu(-3*L*(u-v)))/(3*L)
            pa-=max(Q(0),credit-eu(-3*L*(u-l))*area)
        si=(1-p.shared.dn(p.exp(-5*L*(u-l))))*(inside+out)+5*L*(u-l)*err(c)*eu(-5*L*max(Q(0),y0-C))
        if vu>vl:
            correction=(p.shared.dn(p.exp(-5*L*(y1-vu)))-eu(-5*L*(y1-vl)))/(5*L*vu)
            si-=max(Q(0),correction-eu(-5*L*(u-l))*inside)
        tbase,tcoeff=central if central is not None and u<=cut else (base,coeff)
        cap=tbase if C<q(".4") else next(v for h,v in tcoeff.items() if min(C,y1)<=h)
        result+=pref*w*rt(m*pa*si/15)*cap
    return rnd(result)

def main(L,levels=None):
    L=int(L)
    cubic=bool(levels) and levels[0]=="--cubic"
    odd_full=bool(levels) and levels[0] in ("--full-bridge","--full-bridge-ordinary")
    base_sharp=bool(levels) and levels[0]=="--base-sharp"
    sharp=bool(levels) and levels[0] in ("--sharp","--sharp-original","--full-bridge","--base-sharp")
    if odd_full:
        levels=["--sharp" if sharp else "--pub-original"]+levels[1:]
    if base_sharp:
        levels=["--smooth-original"]+levels[1:]
    elif sharp:
        levels=[("--pub-smooth" if levels[0]=="--sharp" else "--pub-original")]+levels[1:]
    published=bool(levels) and levels[0] in ("--pub-smooth","--pub-original","--pub-cubic")
    if published:
        tag={"--pub-smooth":"--smooth-original","--pub-original":"--original-fullg","--pub-cubic":"--smooth-cubic"}[levels[0]]
        levels=[tag]+levels[1:]
    smooth=bool(levels) and levels[0] in ("--smooth-original","--smooth-cubic")
    cubic=cubic or (smooth and levels[0]=="--smooth-cubic")
    original_low=bool(levels) and levels[0] in ("--original-low","--original-fullg","--smooth-original")
    if odd_full:
        original_low=False
    full_g=bool(levels) and levels[0] in ("--fullg","--cubic","--original-fullg","--smooth-original","--smooth-cubic")
    moving=bool(levels) and levels[0] in ("--moving","--fullg","--cubic","--original-low","--original-fullg","--smooth-original","--smooth-cubic")
    if moving:
        levels=levels[1:]
    scale,product=(q(".99889"),q(".73956"))
    label_product=q(".7397")
    if moving:
        scale,product=next((q(a),q(b)) for lo,a,b in [(175,".99889",".73956"),(170,".99889135",".73946251"),(160,".99888626",".73919666"),(150,".99887578",".73880400"),(140,".99885433",".73822733"),(120,".99872234",".73616821")] if L>=lo)
    if published:
        scale,label_product,product=next((q(a),q(b),q(c)) for lo,a,b,c in [
            (170,".99977814",".74099983",".74096372"),(160,".99977784",".74099961",".74093879"),
            (150,".99977713",".74099909",".74089631"),(140,".99977546",".74099785",".74082359"),
            (120,".99976182",".74098774",".74048097")] if L>=lo)
    boxes=[[".0925",".305",".305",".45375",".305",".45375","1","1/4"],
           [".0925",".305",".45375",".6025",".305",".45375","1","1/2"],
           [".305",".3475",".305",".3475",".305",".3475","2","1/6"],
           [".305",".3475",".3475",".39",".305",".3475","1","1/2"]]
    for level in levels or [".46",".455",".450",".445",".4"]:
        theta=q(level)/scale
        base,coeff,rows,de=caps(L,theta,scale,moving,full_g,balanced=odd_full,cubic=cubic,original_low=original_low,smooth=smooth,label_product=label_product)
        central=caps(L,theta,scale,moving,full_g,True,cubic,original_low,smooth,label_product)[:2] if full_g else None
        values=[geometry(L,theta,base,coeff,box,product,central,cubic,sharp) for box in boxes]
        print(L,level,*map(disp,values),disp(sum(values)))

if __name__=="__main__":
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else 175,sys.argv[2:])
