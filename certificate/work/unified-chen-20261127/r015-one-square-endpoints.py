"""Three rigorous endpoint budgets for the original high ordinary root and marked square."""
from fractions import Fraction as F
from importlib import import_module
from functools import cache

sq=import_module('r015-one-square-low')
rs=import_module('r015-one-square-rosser')
B,Q,ln,ar=sq.B,sq.Q,sq.ln,sq.ar
a,d,c,b=sq.a,sq.d,sq.c,sq.b
theta=Q('.475')


@cache
def harmonic(L):
    x=Q(L);z,ps,weights,greatest,V=sq.data(L)
    inversion=B('1.6449340668482264364724151666460251892189','1.6449340668482264364724151666460251892190')
    mass=B(0); maxD=B(0)
    for p in ps:
        if p>5000:break
        if p<=z:
            inversion*=1-1/B(p*p)
        mass+=1/B(p)
        if p>=z:
            maxD=ar.larger(maxD,mass-ln(p).log()-B('.26149720'))
    # Include the first endpoint, which need not be prime.
    start=sum((1/B(p) for p in ps if p<=z),B(0))-(a*x).log()-B('.26149720')
    maxD=ar.larger(ar.larger(maxD,start),2*(-ln(5000)/2).exp()/ln(5000))
    maxD=ar.larger(maxD,B('.000222'))
    twice=(inversion-1)*(1+1/B(z))
    def rho(u):return B('.12')*u*(-u/2).exp()
    signed=d*x
    if signed.hi<8*ln(10).lo:
        Dright=2*(-signed/2).exp()/signed
        negativity=B(0)
    else:
        Dright=rho(signed)
        negativity=ar.larger(B(0),rho(signed))
    # High unimodal cost can use positivity whenever both endpoints <=1e8.
    if (b*x).hi<8*ln(10).lo:
        change=2*(-signed/2).exp()/signed
    elif signed.hi<8*ln(10).lo:
        change=B('.000222')+ar.larger(2*(-signed/2).exp()/signed,B('.000222'))
    else:
        change=2*rho(signed)
    return V,twice,maxD,Dright,negativity,change


def endpoint(L,beta):
    x=Q(L);z,ps,weights,greatest,V=sq.data(L)
    level,absorb,rl,rh,_=sq.square(L,beta);sigma=B(level.lo)
    base,J,df=sq.rank.coefficients(F('.475'))
    V,twice,Dleft,Dright,negative,change=harmonic(L)
    hi=B('1.78108')*a/sigma*((c*(sigma-d)/(d*(sigma-c))).log()+
               (b*(b/c).log()+(b-sigma)*((sigma-c)/(sigma-b)).log())/(b-c))
    # Missing ordinary marks need not be subtracted from a gain if the entire
    # corrected upper main term, included also for those q, stays nonnegative.
    assert (1-B(3)/8*B('3.56216')*a*a/((theta-d)*(theta-d))).lo>0
    low_neg=B(0) if (d*x).hi<8*ln(10).lo else B('.000222')
    abel=B('1.78108')*a*((low_neg+Dright+twice)/(theta-d)+(change+1/((d*x).exp()-1))/(sigma-b))
    prim=lambda u:(u/(theta-u)).log()/(theta*theta)+1/(theta*(theta-u))
    J+=B('3.56214')*a*a*(prim(d)-prim(theta-3*a))-B('3.56216')*a*a*(Dleft+negative)/((theta-d)*(theta-d))
    tau=B(33)/40*(B(5)/16)*a/(a*x*V)
    head=3/(8*tau)*(df+J/2)/x-B('.000035')*tau*tau*x*x*(1+((d/a).log()+Dright+twice)/2)
    pre=base-hi-abel+ar.larger(head,B(0))
    # Repeated long factors: count prime square multiples instead of all integer
    # square multiples in the displayed 6 L bound of the frozen ordinary lemma.
    terminal=(B(9)/64*twice+12*(-3*x/10).exp()+B('.22')*(-x/5).exp())/V
    multiples=B('1.5')*(-c*x).exp()/(c*x)
    restore=36*x/V*((-x/2).exp()+(-3*x/4).exp()+(x+1)*(-x).exp()+multiples)
    restore+=B('1.5')*x/V*((b-1)*x).exp()*(rh+2)
    # At most 1/a marked prime factors divide any complement. Include their
    # half-weights when restoring the exceptional terms.
    restore*=1+1/(2*a)
    spectral=rs.price(L)[0]
    ordinary=pre-spectral-terminal-restore
    return (sigma,hi,abel,head,pre,spectral,terminal,restore,ordinary)


if __name__=='__main__':
    for L in (F('42.83'),F(55),F(75)):
        for beta in (F('1.46'),F('1.6')):
            entries=endpoint(L,beta)
            print(L,beta,'sigma,high,Abel,head,pre,distribution,squares,restore,ordinary',
                  *(round(float(z.lo if j in (0,3,4,8) else z.hi),11) for j,z in enumerate(entries)),flush=True)
