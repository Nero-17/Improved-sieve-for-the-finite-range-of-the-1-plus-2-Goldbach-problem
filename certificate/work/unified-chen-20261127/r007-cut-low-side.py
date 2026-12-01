"""Uniform comparison with sparse ordinary chords, using an ordered lowest sector."""
from fractions import Fraction as Q
from importlib import import_module
from contextlib import redirect_stdout
from io import StringIO

st=import_module('r007-cut-selberg-strip'); outer=import_module('r007-cut-selberg')
lo=import_module('r007-head-switch-low'); mi=import_module('r007-head-switch-middle')
center=import_module('r007-head-switch-diagonal'); wedge=import_module('r007-cut-wedge')
a=Q(3,32); b=Q(65,192); c=(1-a)/4


def printed(func,*args,part=-1,**kwargs):
    out=StringIO()
    with redirect_stdout(out):func(*args,**kwargs)
    return Q(out.getvalue().splitlines()[part].split()[-1])


def evaluate(left,right,rho,mid=Q('.28'),ranked=True):
    rho,mid=map(Q,(rho,mid))
    t=str(float(rho));B=center.B
    p0,d0=center.principal(left,left,t,True,False)
    p1,d1=center.principal(left,right,t,True,False)
    tangent=p0+(p1-p0)*d1/d0
    omit=1/(1-1/(Q(st.exp_lo(a*left-Q('.0125')),st.S)-2))**2
    low=printed(lo.lowest,left,right,47 if ranked else 73,True,part=-1 if ranked else -2,rho=t)
    middle=printed(mi.estimate,left,right,mid,rho=t,prime_spacing=True)
    extra=wedge.wedge(left,right,t)[0] if ranked else Q(0)
    strip=st.strip(left,right,rad=rho,mid=mid)[0]*omit
    high=outer.outer_cost(left,True,right,rad=rho)[-1]*omit
    start=[Q(p0.hi),low,middle,extra,strip,high]
    # The lowest charge can be frozen or consume six powers of L; the
    # bounded reciprocal-log denominator here remains frozen at the left end.
    T=right-left; rates=[Q(1,2)-c-rho/2-6/Q(left),Q(1,2)-mid-rho/2-3/Q(left),
                       Q(1,2)-c-rho/2-3/Q(left),Q(1,2)-2*rho-2/Q(left),Q(1,2)-2*rho-2/Q(left)]
    assert min(rates)>0
    end=[Q(tangent.hi)]+[q*Q(st.exp_up(-t*T),st.S) for q,t in zip(start[1:],rates)]
    return start,end


if __name__=='__main__':
    for l,r in [(90,95),(95,100),(100,105)]:
        start,end=evaluate(l,r,'.199')
        print(l,r,[round(float(x),10) for x in start],*[round(float(sum(row)),10) for row in (start,end)],flush=True)
