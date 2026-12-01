"""An upper smooth-number recurrence with independent costs on small primes."""
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from math import prod

base=import_module('r005-smooth-directed')

def make_grid(k,volume,mesh,parts=4,parity_base=False,actual_base=False,refine=False):
    atoms={}
    reference=make_grid(k,volume,mesh,parts,parity_base,actual_base) if refine else None
    V=Q(1)
    for p in base.small:
        if p>=13:
            logp=base.log(p)
            entries=[]
            for i in range(parts):
                v=volume/(k*V*(1-Q(i,parts*(p-1))))
                a=max(base.low(logp),v)
                b=max(base.high(logp),v)
                entries.append((b,base.high(a*base.exp(-a))/parts))
            atoms[p]=entries
        if p>2: V*=Q(p-2,p-1)
    prime_sum=sum((base.log(p)/p for p in base.small if p>2),base.I(0))

    @cache
    def smooth(c,zlo,zhi,max_index,quota_ratio=None):
        wheel=[p for p in base.small if p<=min(19,c)]
        delta=prod(Q(p-1,p) for p in wheel)
        error=2**(len(wheel)-2)
        mu=prod((base.I(1)/(1-base.exp_half_inverse(p)) for p in wheel),start=base.I(1))
        F=[];other=[]
        if reference:
            module=import_module('r006-base-parity')
            toplog=Q(-(-zhi.numerator//zhi.denominator)) if actual_base=='cap' else Q(32)
            raw,tail=module.capped_slabs(wheel[-1],min(251,c),toplog,actual_base in ('extend','cap'),True)
            indices=[max(0,int(s*mesh/zhi)) for s,v in raw]+[int(32*mesh/zhi)]
            prior=reference(c,zlo,zhi,max(max_index,max(indices)))
            raw_pair=[]
            upper=[min(base.scaled_hi(tail),row[indices[-1]]) for row in prior]
            for (_, (b,e,o)),index in zip(reversed(raw),reversed(indices[:-1])):
                upper=[max(x,min(base.scaled_hi(v),p[index])) for x,v,p in zip(upper,(e,o),prior)]
                raw_pair.append((b,*upper))
            raw_pair.reverse();end_pair=[min(base.scaled_hi(tail),row[indices[-1]]) for row in prior]
        for j in range(mesh+1):
            argument=Q(j,mesh)*zlo
            rough=[prod(Q(p-1,p) for p in wheel[:h])+Q(2)**(h-2)*base.exp(-argument)
                   for h in range(1,len(wheel)+1)]
            parity=(1+error*base.exp(-argument)/delta+Q(1,4345)/delta**2+mu*base.exp(-argument/2)/delta)/2
            upper=base.scaled_hi(min(base.min_upper(rough)/delta,base.high(parity)))
            alternate=upper
            if parity_base=='dual':
                basis=import_module('r006-base-parity')
                if actual_base:
                    toplog=Q(-(-zhi.numerator//zhi.denominator)) if actual_base=='cap' else Q(32)
                    even,odd=basis.capped_initial(wheel[-1],min(251,c),toplog,argument,actual_base in ('extend','cap'))
                else:
                    even,odd=basis.signed_initial(wheel[-1],argument)
                upper=min(upper,base.scaled_hi(even));alternate=min(alternate,base.scaled_hi(odd))
                if reference:
                    ev,od=next(((e,o) for b,e,o in raw_pair if argument<=b),end_pair)
                    upper=min(upper,ev);alternate=min(alternate,od)
            elif parity_base:
                comp=import_module('r006-base-parity').initial(wheel[-1],argument)
                upper=min(upper,base.scaled_hi(comp))
            F.append(min(F[-1],upper) if F else upper)
            if parity_base=='dual': other.append(min(other[-1],alternate) if other else alternate)
        e=base.high(base.prime_log_error(zlo))
        total=1-(base.I('1.57')+prime_sum-e)/zhi
        first=base.low(base.log(max(107,c))/zhi)
        tails=[]
        for i in range(mesh):
            edge=max(Q(i,mesh),first)
            eh=min(Q('.261'),base.high(base.prime_log_error(max(4,edge*zlo))))
            upper=max(Q(0),base.min_upper([total,1-edge+(eh+e)/zlo]))
            value=base.scaled_hi(upper)
            tails.append(min(tails[-1],value) if tails else value)
        tails.append(0)
        prime_weights=[tails[i]-tails[i+1] for i in range(mesh)]
        increments={}
        for p in atoms:
            if p>c:
                for logarithm,mass in atoms[p]:
                    offset=base.ceil_div((mesh*logarithm/zlo).numerator,(mesh*logarithm/zlo).denominator)
                    assert offset<=mesh
                    increments[offset]=increments.get(offset,0)+base.scaled_hi(mass/zlo)
        kernel=[base.scaled_hi((base.exp(-Q(i,mesh)*zlo)-base.exp(-Q(i+1,mesh)*zlo))/zlo)
                for i in range(max_index)]
        rem=[base.scaled_hi(base.exp(-Q(j,mesh)*zlo)/zlo) for j in range(max_index+1)]
        if quota_ratio is not None:
            assert parity_base=='dual' and quota_ratio*zlo>base.high(base.log(107))
            assert zhi<base.low(8*base.log(10))
            def coefficients(low,high):
                tails=[]
                error=base.high(Q('2.062')*base.exp(-high*zlo/2))
                total=high-base.low((base.I('1.67')+prime_sum-error)/zhi)
                for i in range(mesh):
                    v=Q(i,mesh)
                    if v>=high:
                        tails.append(0);continue
                    edge=max(v,low,first)
                    upper=max(Q(0),min(total,high-edge+error/zlo))
                    value=base.scaled_hi(upper)
                    tails.append(min(tails[-1],value) if tails else value)
                tails.append(0)
                return [tails[i]-tails[i+1] for i in range(mesh)]
            primelo=coefficients(0,quota_ratio);primehi=coefficients(quota_ratio,1)
            imax=1+(Q(max_index)/quota_ratio).__floor__()
            small=smooth(c,quota_ratio*zlo,quota_ratio*zhi,imax)
            rows=[[list(F),list(other)] for n in range(3)]
            for sign in (0,1):
                rows[0][sign]=[min(rows[0][sign][j],small[sign][int(Q(j)/quota_ratio)])
                                for j in range(mesh+1)]
            for j in range(mesh+1,max_index+1):
                vals=[]
                for n in range(3):
                    pair=[]
                    for sign in (0,1):
                        own=rows[n][sign];opposite=rows[n][1-sign]
                        value=sum(v*opposite[j-i-1] for i,v in enumerate(primelo))
                        value+=sum(v*opposite[j-i] for i,v in increments.items())
                        value+=sum(kernel[i]*own[j-i-1] for i in range(j))+rem[j]*own[0]
                        if n:
                            fewer=rows[n-1][1-sign]
                            value+=sum(v*fewer[j-i-1] for i,v in enumerate(primehi))
                        out=min(own[-1],base.ceil_div(mesh*value,j*base.precision))
                        if not n:out=min(out,small[sign][int(Q(j)/quota_ratio)])
                        pair.append(out)
                    vals.append(pair)
                for n,pair in enumerate(vals):
                    for sign,x in enumerate(pair):rows[n][sign].append(x)
            return tuple(rows[2][0]),tuple(rows[2][1])
        for j in range(mesh+1,max_index+1):
            def next_value(own,opposite):
                value=sum(v*opposite[j-i-1] for i,v in enumerate(prime_weights))
                value+=sum(v*opposite[j-i] for i,v in increments.items())
                value+=sum(kernel[i]*own[j-i-1] for i in range(j))+rem[j]*own[0]
                return min(own[-1],base.ceil_div(mesh*value,j*base.precision))
            if parity_base=='dual':
                ev,od=next_value(F,other),next_value(other,F)
                F.append(ev);other.append(od)
            else: F.append(next_value(F,F))
        return (tuple(F),tuple(other)) if parity_base=='dual' else tuple(F)
    return smooth

def make_first_pair(smooth,mesh,quota=False):
    @cache
    def exceptional(cap3,cap,zlo,zhi,r,maxidx,rest):
        limit=1+(Q(maxidx)/cap3).__floor__()
        even,odd=smooth(r,cap3*zlo,cap3*zhi,limit)
        edges=[cap3+(cap-cap3)*Q(i,8) for i in range(9)]
        weights=[base.scaled_hi(base.log(w/v)) for v,w in zip(edges,edges[1:])]
        weights[-1]+=base.scaled_hi(2*base.exp(-cap*zlo/2)/(cap*zlo))
        def pos(x):return max(0,int((rest-mesh*x)/cap3))
        out=even[pos(0)]
        one=sum(b*odd[pos(s)] for b,s in zip(weights,edges[1:]))
        two=sum(b*d*even[pos(s+t)] for b,s in zip(weights,edges[1:])
                                  for d,t in zip(weights,edges[1:]))
        return out+base.ceil_div(one,base.precision)+base.ceil_div(two,2*base.precision**2)
    @cache
    def first(r,j,zlo,zhi,a,b,level,k,maxidx):
        _,odd=smooth(r,zlo,zhi,maxidx)
        value=base.I(Q(odd[j],base.precision))
        cuts=[Q(1)]+[Q(i,5) for i in range(10,18) if i*a<5*b]+[b/a]
        for l,h in zip(cuts,cuts[1:]):
            c=(level/a-l)/(3*k)
            cap=min(Q(1),Q(base.ceil_div(10000*c.numerator,c.denominator),10000))
            even,_=smooth(r,cap*zlo,cap*zhi,maxidx)
            if quota:
                c3=(level/a-l)/(5*k)
                cap3=min(cap,Q(base.ceil_div(10000*c3.numerator,c3.denominator),10000))
                if quota is True and cap3<cap and cap3*zlo>base.high(base.log(107)):
                    limited,_=smooth(r,cap*zlo,cap*zhi,maxidx,cap3/cap)
                    even=tuple(min(x,y) for x,y in zip(even,limited))
            for i in range(12):
                v=l+(h-l)*i/12;w=l+(h-l)*(i+1)/12
                exponent=(j-mesh*w)/cap;ix=max(0,exponent.numerator//exponent.denominator)
                result=even[ix]
                if quota=='buchstab' and cap3<cap and cap3*zlo>base.high(base.log(107)):
                    result=min(result,exceptional(cap3,cap,zlo,zhi,r,maxidx,j-mesh*w))
                value+=base.log(w/v)*Q(result,2*base.precision)
            value+=base.I('.12')*(l*zlo)*base.exp(-l*zlo/2)*Q(result,base.precision)
        return value
    return first
