"""Two-endpoint estimates for the ordinary sparse menu, with physical z=N^(3/32)."""
from importlib import import_module
from math import exp, log, factorial
from bisect import bisect_right

raw=import_module('r007-octave-low')
a,b=3/32,65/192
items=[(8,96,0,432),(7,75,0,432),(6,58,0,632),(5,46,0,632),
       (4,36,0,632),(3,22,0,652),(3,17,0,652),(3,15,421,652),
       (2,12,329,652),(2,11,201,652),(2,8,157,652),(2,7,96,652),
       (4,9,75,430),(4,7,46,430),(3,6,36,430),(3,5,22,430)]
gates=[(.375,9.2+1.48*j-90*.375) if j<7 else (.49,19.6+1.5*(j-7)-90*.49) for j in range(15)]

def coarse_w(l,Z):
    # Only the first l odd primes are used; in this table l<=96.
    p=raw.primes[l-1]
    lo=log(Z)+.26149721-.5-sum(1/v for v in raw.primes[:l])
    lo=max(lo,0.)
    # B1=.2614972128...; p>=17 in all these calls.
    tail=.002584+sum(1/(v*(v-1)) for v in raw.primes[l:] if v<=71) if p<=71 else min(.002584,1.52/(p*log(p))) if p>=114 else .002584
    hi=lo+1e-8+2*exp(-Z/2)/Z+tail
    return lo,hi,max(0,(lo*lo-tail*(p-1)/(p-2))/2)

def root_bound(left,right,Y):
    low,high=a*left,a*right
    w=exp(low)/low*(1+1.5/low)
    results=[]
    for k in range(2,16):
        base=raw.primes[k-1]
        extra=sum(1/(p*(p-1)) for p in raw.primes[k:] if p<=71)+.002584
        mu=log(high)+.261497213+2*exp(-high/2)/high-.5-sum(1/p for p in raw.primes[:k])+extra
        min_mu=log(low)+.26149721-.5-sum(1/p for p in raw.primes[:k])
        first=1/(raw.primes[k]-1)
        correction=1-(1-mu/8)*max(0,min_mu-6*first)/7
        loss=raw.volume[k]*high/Y*mu**6/720*correction
        marked=sum(raw.heads[k]/2*w**j/factorial(j) for j in range(6))
        marked+=1.002*exp(low)*sum(w**j/factorial(j) for j in range(5))
        cost=6*exp(-left/2)*50/193*low/Y*2**k*raw.volume[k]*marked*(1+2*max(mu-1,0))
        results.append((1-loss-cost,k,loss,cost))
    return max(results)

def spectral_row(left,right,Y,idx,terms,qs,counts,cap1,cap2):
    k,l,m,d=terms
    order=tuple(map(int,str(d)))
    qt,qb=qs[idx],qs[idx+1]
    def unclipped(pair,t):
        slope,offset=pair
        return slope*t+offset
    def clipped(pair,t):
        return max(a*t,min(b*t,unclipped(pair,t)))
    critical=[left,right]
    for pair in [qt,qb]:
        for s in [a,b]:
            if pair[0]!=s:
                crossing=-pair[1]/(pair[0]-s)
                if left<crossing<right:critical.append(crossing)
    if all(unclipped(qb,t)<=a*t for t in (left,right)) or all(unclipped(qt,t)>=b*t for t in (left,right)):
        return (0.,0.,0.)
    loU=min(clipped(qb,t) for t in critical)
    ratio=exp(min(clipped(qt,t)-clipped(qb,t) for t in critical))
    theta=1.002-ratio*(1-(a*left)**2*exp(-a*left/2)/25)
    # log q_high/L is nondecreasing on this slab.
    p1=(1-ratio)*a*left/loU
    p2=1.5*(a*left/loU)**2
    m1=min(m,cap1) if m else cap1
    m2=min(m,cap2) if m else cap2
    def term(j,n):
        # The negative second derivative of e^(rate L)*aL is <=2a|rate|e^(rate L).
        def with_gate(pair):
            t,off=pair
            rate=t-.5+j*a
            at=lambda L:exp(off+L*rate)*(a*L)**n
            bend=0.
            if n==1 and -2<rate*left<0:
                bend=2*a*(-rate)*exp(off+left*rate)*(right-left)**2/8
            return (at(left),at(right),bend)
        candidates=[with_gate((w*qb[0]+(1-w)*b,w*qb[1])) for w in (0.,.25,.5,.75,1.)]
        return min(candidates,key=lambda s:max(s[:2])+s[2])
    factor=3*50/193/Y
    if m1==m2:
        M,A,C=raw.abc(k,l,m2,order)
        return tuple(factor*(theta*A*u+C*(p1*v+p2*w)) for u,v,w in
                     zip(term(0,1),term(0,0),term(0,-1)))

    # W moves with z and its elementary symmetric polynomials have degree at most 2.
    # Bound its counts and its marked sums by powers of z/Z and z.
    high,low=a*right,a*left
    mult_n=1+1.5/low-(l+1)*high*exp(-high)
    mult_theta=1.002-sum(raw.logs[:l])*exp(-high)
    ug=raw.block(k,l,'g')[0];ux,ul=raw.block(k,l,'x')
    uh,uv=raw.block(k,l,'h')
    wg=raw.block(l,m2,'g')[0][1] if m and m<=cap2 else coarse_w(l,a*right)[1]
    ans=[0.,0.,0.]
    for j,deg in enumerate(order):
        for i in range(min(deg,l-k)+1):
            extra=2*max(0,(ug[1] if i<deg else 0)+(wg if j+1<len(order) and i<=order[j+1] else 0)-1)
            U=ux[i]+extra*uh[i]
            T=ul[i]+extra*uv[i]+raw.heads[k]*U/2
            size=mult_n**j/factorial(j)
            for h,u in enumerate(term(j,1-j)):
                ans[h]+=theta*U*size*u
            for h,(v,w) in enumerate(zip(term(j,-j),term(j,-1-j))):
                ans[h]+=T*size*(p1*v+p2*w)
            if j:
                for h,(v,w) in enumerate(zip(term(j,1-j),term(j,-j))):
                    ans[h]+=U*mult_theta*mult_n**(j-1)/factorial(j-1)*(p1*v+p2*w)
    ans=tuple(u*factor*2**k*raw.volume[k] for u in ans)
    # Freeze the same row at the largest physical cutoff for a second positive bound.
    if not m or m>cap2:return ans
    M,A,C=raw.abc(k,l,m2,order)
    frozen=tuple(factor*(theta*A*u+C*(p1*v+p2*w)) for u,v,w in
                 zip(term(0,1),term(0,0),term(0,-1)))
    return min((ans,frozen),key=lambda s:max(s[:2])+s[2])

def finite_tail(left,right,Y,start):
    """Abel summation for the fixed high-q blocks, preserving their common endpoints."""
    qs=[(a,0)]+gates+[(b,0)]
    masses=[];moments=[]
    for k,l,m,d in items[start:]:
        _,A,C=raw.abc(k,l,m,tuple(map(int,str(d))))
        masses.append(A);moments.append(C)
    for arr in [masses,moments]:
        for j in range(len(arr)-2,-1,-1):
            arr[j]=max(arr[j],arr[j+1])
        arr.append(0.)
    const=3*50/193*a/Y
    ans=[0.,0.,0.]
    for j,(A,C) in enumerate(zip(masses,moments)):
        if j+1==len(masses):break
        AA=A-masses[j+1];CC=C-moments[j+1]
        gate=qs[start+j+1]
        def value(w):
            slope=w*gate[0]+(1-w)*b
            offset=w*gate[1]
            unit=left/(slope*left+offset)
            def at(L):
                return const*exp((slope-.5)*L+offset)*(AA*1.002*L+CC*(unit+1.5*unit**2/L))
            bend=0.
            if -2<(slope-.5)*left<0:
                bend=const*exp((slope-.5)*left+offset)*AA*1.002*2*(.5-slope)*(right-left)**2/8
            return at(left),at(right),bend
        result=min((value(w) for w in (0.,.25,.5,.75,1.)),key=lambda s:max(s[:2])+s[2])
        for i,val in enumerate(result):ans[i]+=val
    # The first moving gate stays strictly between z and y on this slab.
    t,offset=qs[start]
    assert all(a*L<t*L+offset<b*L for L in (left,right))
    A,C=masses[0],moments[0]
    eta=(t*left+offset)**2*exp(-(t*left+offset)/2)/25
    def credit(L):
        # L/(tL+offset) decreases because offset is negative.
        return const*exp((t-.5)*L+offset)*((1-eta)*A*L+C*right/(t*right+offset))
    for j,L in enumerate((left,right)):ans[j]-=credit(L)
    if t!=.5:
        assert (.5-t)*(right-left)<2
        ans[2]+=credit(left)*(t-.5)**2*(right-left)**2/8
    return ans

def run(left,right):
    Y=.741*(1-2*exp(-a*left/2)/(a*left))
    def cap_index(L):
        # Only the distinction from fixed indices <=421 matters above p_421.
        pos=bisect_right(raw.logs[:421],a*L)
        return pos if pos<421 else 421+L
    cap1,cap2=[cap_index(L) for L in (left,right)]
    root=root_bound(left,right,Y)
    rho=[[],[]]
    for k,l,m,d in items:
        end=min(cap2,m or cap2)
        order=tuple(map(int,str(d)))
        if m and m<=cap2:
            coef=raw.abc(k,l,end,order)[0]
        else:
            ug=raw.block(k,l,'g')[0]
            wlo,whi,_=coarse_w(l,a*right)
            H=[sum((-1)**j*ug[j] for j in range(deg+1)) for deg in order]
            coef=raw.volume[k]*max(H[0]-H[1]*w+H[2]*w*w/2 for w in (wlo,whi))
        if end>cap1:
            ug=raw.block(k,l,'g')[0]
            B0,B1,B2=[sum((-1)**j*ug[j] for j in range(deg+1)) for deg in order]
            one,_,two=coarse_w(l,a*left)
            lower_increment=min(1,raw.volume[k]*a*left/.744605*
                                (B0-B1+one*(B2-B1)+two*B2))
            assert lower_increment>=0
            # D(z)>0 on the whole slab.  Thus the prime harmonic sum from z to
            # the upper endpoint exceeds log(right/L)-2exp(-a*left/2)/(a*left).
            error=2*exp(-a*left/2)/(a*left)
        for s,L in enumerate((left,right)):
            if end<=cap1:
                v=coef*a*L/Y
            else:
                # If this finite row saturates inside the slab, the smaller
                # of two upper bounds is used before or after saturation.
                Yhi=.741*(1-2*exp(-a*right/2)/(a*right))
                v=coef*a*right/Yhi-lower_increment*((right-L)/right-error)
            rho[s].append(max((rho[s][-1] if rho[s] else 0),v))
    analytic=[]
    for s,L in enumerate((left,right)):
        marks=[a*L]+[max(a*L,min(b*L,t*L+h)) for t,h in gates]+[b*L]
        analytic.append(sum(r*log(v/u)/2 for r,u,v in zip(rho[s],marks,marks[1:])))
    smooth=jump=0.
    if left!=right:
        for j,(t,h) in enumerate(gates):
            slope=((rho[1][j+1]-rho[1][j])-(rho[0][j+1]-rho[0][j]))/(right-left)
            if all(t*L+h<=a*L for L in (left,right)) or all(t*L+h>=b*L for L in (left,right)):
                continue
            dvleft=max(0,t/max(a*left,t*left+h)-1/left)
            dvright=max(0,t/(t*right+h)-1/right)
            smooth+=max(slope,0)*dvleft
            if all(a*L<=t*L+h<=b*L for L in (left,right)):
                smooth+=min(slope,0)*dvright
                dm=min(row[j+1]-row[j] for row in rho)
                smooth-=.5*dm*dvright*(t/(t*right+h)+1/right)
            x=-h/(t-a)
            if left<x<right:
                delta=rho[0][j+1]-rho[0][j]+slope*(x-left)
                jump+=delta*(t/(a*x)-1/x)*(right-left)/8
    delta=max(0,smooth)*(right-left)**2/8+jump
    harmonic_error=.5*max(rho[1])*(.000223+.000222+1.52/(exp(a*left)*a*left))
    qs=[(a,0)]+gates+[(b,0)]
    start=next(i for i in range(len(items)) if all(row[2] and row[2]<=cap1 for row in items[i:]))
    fees=[spectral_row(left,right,Y,idx,terms,qs,None,cap1,cap2) for idx,terms in enumerate(items[:start])]
    fees.append(finite_tail(left,right,Y,start))
    fee=[sum(x) for x in zip(*fees)]
    net=root[0]-max(v+f for v,f in zip(analytic,fee[:2]))-delta-harmonic_error-fee[2]
    ends=[root[0]-v-f-delta-harmonic_error-fee[2] for v,f in zip(analytic,fee)]
    print(left,right,'root',root,'main',analytic,'curve',delta,'herr',harmonic_error,
          'spect',fee,'net',ends)
    return ends

if __name__=='__main__':
    for low,high in ((80,90),(90,100),(100,105),(105,110)):
        run(low,high)
