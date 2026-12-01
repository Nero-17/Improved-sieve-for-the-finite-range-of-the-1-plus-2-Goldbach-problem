"""Directed prices for six fixed ordinary sieves and their (5/4)-power gates."""
from fractions import Fraction as Q
from importlib import import_module
from math import prod

local=import_module('r009-low-two-moment-main')
aggregate=import_module('r009-ordinary-aggregate-prices')
from bounds import I,as_text,exp,log

both,m=local.both,local.sieve

# Left, right, log(z), long-prime exponent, last ordinary prime, exact root head.
parameters=(
    ('42.83',52,'4.45','.35',83,7),
    (52,60,'5.19','.35',179,7),
    (60,68,'5.89','.3525',359,7),
    (68,73,'6.50','.3525',661,17),
    (73,80,'6.85','.3475',941,23),
    (80,90,8,Q(65,192),2971,17))

# All three coordinates are actual last primes, even for an empty block.
supports=(
    ((17,83,83,2),(7,83,83,2),(5,47,47,2),(5,23,23,2),(3,13,13,2),(3,7,7,2)),
    ((23,179,179,2),(13,179,179,2),(7,109,109,2),(7,59,59,2),(5,31,31,2),(5,17,17,2)),
    ((7,53,359,652),(7,29,359,652),(5,19,359,652),(5,13,359,652),(5,11,239,652),
     (11,13,139,430),(7,11,73,430),(5,7,41,430),(5,5,19,410)),
    ((13,137,661,632),(7,61,661,652),(7,31,661,652),(5,23,661,652),(5,17,587,652),
     (5,13,281,652),(11,17,167,430),(7,11,89,430),(5,11,47,430),(5,5,23,410)),
    ((13,151,941,632),(7,67,941,652),(7,37,941,652),(5,29,941,652),(5,17,641,652),
     (5,17,313,652),(11,17,181,430),(7,13,101,430),(5,11,53,430)),
    ((17,277,2971,632),(13,211,2971,632),(11,157,2971,632),
     (7,103,2971,652),(7,73,2971,652),(7,67,2971,652),(7,47,2917,652),
     (5,41,2213,652),(5,29,1231,652),(5,23,941,652),(5,19,509,652),
     (11,29,383,430),(11,19,211,430),(7,17,157,430),(7,13,83,430)))

exponents=(
    (6,19,27,35,42),
    (9,23,32,39,48),
    (8,16,23,29,34,41,50,58),
    (4,17,25,32,38,46,54,63,71),
    (10,23,31,38,46,53,62,71),
    (0,7,14,17,22,25,30,37,44,49,57,64,70,76))

four_anchors=(
    (6,19,27,42),(9,23,32,48),(8,24,33,58),
    (4,25,46,71),(12,31,45,71),(0,14,24,76))

# Nine-place upper bounds for principal + nonprincipal + collision
# in r009-low-common-switch/weights.tex, followed by the square/endpoint cap.
charges=(
    ('.187418893','.188699465','.002249586'),
    ('.171817275','.180474564','.001766029'),
    ('.170643648','.161388649','.000857828'),
    ('.155594143','.170947544','.000461775'),
    ('.176517805','.179323203','.000324532'),
    ('.196390315','.203238222','.000102725'))


def truncate(value,places):
    power=10**places
    return Q((value*power).__floor__(),power)


def gate_exponents(index,compressed):
    if not compressed:
        return exponents[index]
    last=len(supports[index])-2
    ranks=(0,last//3,2*last//3,last) if index<5 else (0,2,5,13)
    values=four_anchors[index]
    table=[]
    for i,j,a,b in zip(ranks,ranks[1:],values,values[1:]):
        for k in range(i,j):
            point=Q(a*(j-k)+b*(k-i),j-i)
            table.append((point+Q(1,2)).__floor__())
    return tuple(table+[values[-1]])


def fixed_table(index,compressed=False):
    l,r,z,beta=map(Q,parameters[index][:4])
    cap,head=parameters[index][4:]
    speed=Q(9,20) if index<2 else Q(15,32)
    gates=[max(Q(cap+1),cap*Q(5,4)**k) for k in gate_exponents(index,compressed)]
    assert cap<gates[0] and all(x<y for x,y in zip(gates,gates[1:]))
    assert log(gates[-1]).hi<I(beta*r-speed*(r-l)).lo
    assert m.rank(m.upper(exp(z)).__floor__())==m.rank(cap)
    prices=[]
    root_count=m.rank(head)+5
    root_log=b_log_head(head)+5*log(cap)
    support_count=0
    support_log=Q(0)
    for h,i,t,digits in supports[index]:
        assert 3<=h<=i<=t<=cap
        degrees=tuple(map(int,str(digits)))
        mu,am,cm=both.abc(h,i,t,degrees)
        bounds=(m.upper(mu),am,cm)
        prices.append(bounds if index<2 else tuple(both.rounded(x) for x in bounds))
        inner=m.rank(i)-m.rank(h)
        outer=m.rank(t)-m.rank(i)
        for j,d in enumerate(degrees):
            if j>outer:
                break
            k=min(inner,d)
            support_count=max(support_count,1+m.rank(h)+k+j)
            support_log=max(support_log,m.upper(b_log_head(h)+k*log(i)+j*log(t)+beta*r))
    assert len(prices)==len(gates)+1
    assert all(x[0]<=y[0] for x,y in zip(prices,prices[1:]))
    assert max(m.upper(root_log),support_log)<(51 if index<2 else 85)
    assert support_count<=(11 if index<2 else 13) and root_count<=(11 if index<2 else 14)
    return speed,gates,prices


def b_log_head(h):
    return log(prod(p for p in local.paper.small if p<=h))


def verify(compressed=False):
    results=[]
    with local.pricing(plain_tags=True):
        for index,data in enumerate(parameters):
            l,r,z,beta=map(Q,data[:4]);cap,head=data[4:]
            speed,gates,prices=fixed_table(index,compressed)
            # The aggregate inequalities bound the two ends of the exact ordinary
            # lower function. Its L-curvature test uses these same gates and prices.
            P=[x[0] for x in prices]
            A=[x[1] for x in prices]
            capped=local.capped_refund(head,cap,max(A),max(x[2] for x in prices))
            assert 0<=capped<=both.abc(head,cap,cap,(5,))[2]
            curvature=I(P[-1]/l**2)
            for gate,p0,p1 in zip(gates,P,P[1:]):
                top=log(gate)+speed*(r-l)
                curvature-=I((p1-p0)*speed**2)/(top*top)
            rate=Q(1,2)-beta
            curvature-=6*both.sigma*rate**2*A[-1]*exp(-rate*r)
            # The log-L curvature of the exact estimate is always nonpositive
            # under h_i<speed*l and beta<1/2.
            assert log(gates[-1]).hi<I(speed*l).lo
            full=aggregate.endpoints(l,r,z,beta,cap,head,False,
                    lambda *_:(speed,gates,prices),local.capped_refund,False)
            left,right=(truncate(v,9) for v in full)
            sa,sb,square=map(Q,charges[index])
            # Increasing log-L chords dominate L-linear chords. For a decreasing
            # ordinary chord and an increasing switch the right endpoint suffices.
            if index==5:
                assert left<right or curvature.hi<0
                net=I(min(left-sa,right-sb)-square-Q('1e-12'))
            elif left<=right or curvature.hi<=0:
                net=local.paper.z.outer.mixed(l,r,(left,right),[I(sa),I(sb)],square)
            else:
                assert sb>=sa
                net=I(right-sb-square-Q('1e-12'))
            assert net.lo>0
            results.append((l,left,right,net,curvature))
            print(l,'windows',len(prices),'ordinary',as_text(I(left),False,9),as_text(I(right),False,9),
                  'switch',as_text(I(sa),True,9),as_text(I(sb),True,9),'net',as_text(net,False,9),
                  'curvature*1e6',as_text(curvature*10**6,True,5),flush=True)
    return results


if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('--four-anchors',action='store_true')
    verify(parser.parse_args().four_anchors)
