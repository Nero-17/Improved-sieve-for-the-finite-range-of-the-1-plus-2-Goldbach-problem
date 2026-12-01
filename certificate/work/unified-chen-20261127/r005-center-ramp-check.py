"""Outward decimal audit for the finite corrections and single-sided ramps."""
from decimal import Decimal, ROUND_CEILING, getcontext, localcontext

getcontext().prec = 46

class Bound:
    def __init__(self, lo, hi=None):
        if isinstance(lo, Bound):
            self.lo, self.hi = lo.lo, lo.hi
        else:
            self.lo = Decimal(lo)
            self.hi = self.lo if hi is None else Decimal(hi)

    def __add__(self, other):
        x = Bound(other)
        return Bound((self.lo+x.lo).next_minus(), (self.hi+x.hi).next_plus())

    __radd__ = __add__

    def __neg__(self):
        return Bound(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Bound(other))

    def __rsub__(self, other):
        return Bound(other) + (-self)

    def __mul__(self, other):
        x = Bound(other)
        pts = [a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return Bound(min(pts).next_minus(), max(pts).next_plus())

    __rmul__ = __mul__

    def __truediv__(self, other):
        x = Bound(other)
        assert x.lo > 0
        return self * Bound((1/x.hi).next_minus(), (1/x.lo).next_plus())

    def __rtruediv__(self, other):
        return Bound(other) / self

    def exp(self):
        return Bound(self.lo.exp().next_minus(), self.hi.exp().next_plus())

    def log(self):
        assert self.lo > 0
        return Bound(self.lo.ln().next_minus(), self.hi.ln().next_plus())

def smaller(x,y):
    return Bound(min(x.lo,y.lo),min(x.hi,y.hi))

def larger(x,y):
    return Bound(max(x.lo,y.lo),max(x.hi,y.hi))

def rho(x):
    return Bound('.12')*x*(-x/2).exp()

def finite(a,b,ordinary,switch,L):
    L = Bound(L)
    z = (a*L).exp()
    gamma = Bound('1.78108')
    scale = 2*gamma*a/switch
    def triple(x,c):
        first_mass = (c/x).log()+2*rho(x*L)
        second_mass = ((1-x)/(2*b)).log()+2*rho(b*L)
        return (2*rho(x*L)*((1-x-b)/b).log()/(1-x)
                + 2*rho(b*L)/b*first_mass
                + Bound('1.555')*2*L*L*b*(-b*L/2).exp()/25*first_mass*second_mass)
    delta = triple(a,b)/2+triple(b,Bound(1)/3)
    ap = gamma*a/(ordinary-b)*(rho(a*L)+rho(b*L)+1/(z-1))
    euler = (rho(a*L)+rho(Bound('.158')*L)+12/(z-2)).exp()
    conversion = scale*((Bound('.41')+delta)*(euler-1)+delta+1/(z-2))
    squares_and_ends = Bound('2.25')*L/(Bound('.70')*(z-1)) + Bound('1e-10')
    return ap,delta,conversion,squares_and_ends,ap+conversion+squares_and_ends

def ramps(a,b,switch,L,eta):
    L,eta = Bound(L),Bound(eta)
    eps = eta/L
    m = (a,b)
    j = (b,(1-a)/2)
    k = (j[1],1-a-b)
    u = (b,(1-b)/2)
    v = (u[1],1-2*b)
    boxes = [(Bound(1)/4,[m,j,j]),(Bound(1)/2,[m,j,k]),
             (Bound(1)/6,[u,u,u]),(Bound(1)/2,[u,u,v])]
    rows = []
    for weight,box in boxes:
        price = Bound(0)
        for index,(lo,hi) in enumerate(box):
            pair = box[:index]+box[index+1:]
            for left,right in ((lo-eps,lo),(hi,hi+eps)):
                alternatives = []
                for (d,e),(k,hk) in (pair,pair[::-1]):
                    if k.hi < b.lo:
                        continue
                    whole = ((e+eps)/(d-eps)).log()+2*rho((d-eps)*L)
                    dl = larger(d-eps,1-4/L-right-hk-eps)
                    dr = smaller(e+eps,1-left-k+eps)
                    core = Bound(0)
                    if dl.lo <= dr.hi:
                        core = ((dr/dl).log()+2*rho(dl*L))
                    radius = k-eps
                    err = 4*Bound('1.555')*2*L*L*radius*(-radius*L/2).exp()/25
                    alternatives.append(core/radius+whole*(3*Bound(-8).exp()/radius+err))
                best = alternatives[0]
                for alternative in alternatives[1:]:
                    best = smaller(best,alternative)
                price += (eps/(2*left)+2*rho(left*L))*best
        rows.append(weight*price)
    scale = (2*Bound('1.78108')*a/switch
             *(rho(a*L)+rho(Bound('.158')*L)+12/((a*L).exp()-2)).exp()
             *(1+1/((a*L-eta).exp()-2)))
    return rows,scale*sum(rows,Bound(0))

def upper(values):
    with localcontext() as context:
        context.prec = 18
        context.rounding = ROUND_CEILING
        return ' '.join(str(+x.hi) for x in values)

if __name__ == '__main__':
    a,b,ordinary,switch = map(Bound,['.0925','.305','.481','.460'])
    for L in [200,235,250,333]:
        print(L,'finite',upper(finite(a,b,ordinary,switch,L)))
        for eta in ['.025','.0125']:
            rows,total = ramps(a,b,switch,L,eta)
            print(L,eta,'rows and full price',upper(rows+[total]))
    print('B 200 finite',upper(finite(Bound('.090'),b,ordinary,Bound('.462'),200)))
