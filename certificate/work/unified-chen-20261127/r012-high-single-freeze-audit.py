"""Check the single freeze at 90 independently of the conductor pricing implementation."""
from decimal import Decimal
from importlib import import_module

arithmetic = import_module("r005-center-ramp-check")
B = arithmetic.Bound
upper = arithmetic.larger
def q(n, d=1):
    return B(n) / d
def sqrt(value):
    return (value.log()/2).exp()
def rho(value):
    return B(".12") * value * (-value/2).exp()
a, b, c, eta, w = q(3,32), q(65,192), q(31,96), q(1,80), q(19,80)
z, tau = (1-a)/4, 1/(99*B(101).log())
def checked():
    L = 90
    logr = w*L-4
    R = logr.exp()
    F = B(".8")*(z*L).exp()
    H = q(8,35)*(logr+B("2.547"))+q(106,35)/R
    h = 3*logr/2 + B(105).log()/2 - F.log()
    fr = F/sqrt(105*R)
    g = w/(logr+B("2.547"))
    d1 = 2*w-(1-2*c)-3*g-(3*w/2-z)/h
    d2 = 2*w-(1-2*c)-4*g+z-w/2
    dlow = q(1,2)-z-w/2-tau-g-3*(z+w/2)/(F.log()+(B(105).log()+logr)/2)
    d0 = q(1,2)-2*w-tau-w/200
    denominator = w/(logr+B("2.535"))
    evals={}
    for name,start,flat,rise,V,G in (("H",c*L,b*L,(b-c)*L,".7","7.322"),
                                       ("K",(1-a)*L/2,(1-a)*L/2,B(".2"),"1","1.326")):
        v = B(V)
        end = (1-a-c)*L
        fall = (b-c)*L
        height = ((end+eta)/flat).log()+rise/(2*start)+fall/(2*end)
        slope = 2/flat
        second = 2/(rise*start)+2/(fall*end)+2/(flat*flat)
        moment = upper(v*v*height+slope*slope/height,second+v*v*slope*slope/second)/(2*v)
        cost = height*(-start/2).exp()/(1-(-2*start).exp())
        cost += (((end+eta+fall)/start).log()+rho(start/2)+rho(end/2))/2
        cost += (2*L+B(105).log())*(-start/2).exp()/start+(-start/6).exp()
        evals[name] = (cost+B(G)*moment,moment)
    hq = (evals["H"][0]+evals["K"][0])/(evals["H"][1]+evals["K"][1])
    k = 2*w/(2*logr+B(105).log()+B("9.44").log()+hq)
    x = a*L-eta
    end = (1-2*c)*L
    harm = (end/x).log()+rho(x)+rho(end)
    beta = arithmetic.smaller(B(1),4*(1+B("1.5")/x)/((1-2/x)*end*harm))
    A = B(".237")*B("1.032")*q(1,198).exp()+1100*q(1,18).exp()*H*H/R
    fixed = B(".237")*A+1100*q(1,9).exp()*H*H/R
    length = q(17,225)*q(1,6).exp()*H*H*H*beta*end.exp()/(2*R*R)*(B(".237")*h+1100*H/fr)
    rr = length/fixed
    high = 362*a*L**2*(-q(L,2)).exp()*R*R*(tau*L).exp()
    adj = (1/(a*((a*L).exp()-2))).exp()/(1-1/((a*L-eta).exp()-2))/(1-1/((a*L-eta).exp()-2))
    eps = upper(2*(-a*L/2).exp()/(a*L),B(".000222"))
    high *= adj/((1-eps)*(logr+B("2.535"))*(logr+B("2.535")))
    high *= B(".6921829")*sqrt(2*B("1.252")*(logr/100).exp()*A*(fixed+length))
    schrate = c/2-q(1,L)-c/(c*L+2)
    delta0 = q(3,2)*q(4,27)*B("1.4")*B("1.3")*L*(3*c*L+6)*(-c*L/2).exp()/(8*B("3.14159"))
    delta0 *= B("1.78108")*a*adj*L/((1-eps)*(logr+B("2.535")))
    for name,value,threshold,side in (
        ("h/q",hq,"4.8","lower"),("frequency slope",k,".0103","upper"),
        ("denominator slope",denominator,".0119","lower"),("d0",d0,".0216","lower"),
        ("length first decay",d1,".069","lower"),("length second decay",d2,".069","lower"),
        ("low decay",dlow,".105","lower"),("length/fixed",rr,"1.43","lower"),
        ("initial high cost",high,".006765","upper"),("new radial cost",delta0,".00005011","upper"),
        ("new radial decay",schrate,".139","lower")):
        assert (value.lo>Decimal(threshold) if side=="lower" else value.hi<Decimal(threshold))
        print(name,value.lo,value.hi)
    assert k.hi<Decimal(".010") and (B(".010")*(q(1,90)/B(".0119"))*(q(1,90)/B(".0119"))).hi<Decimal(".00872")
    tangent=B(".00872")/B(".0075")*(B(".0075")/B(".00872")-1).exp()
    assert (B(".006765")*tangent*(B(".375")+1/(B("1.5")*B("2.43")))).hi<Decimal(".004441")
    assert (B(".006765")*tangent*B("1.43")/(B("1.5")*B("2.43"))).hi<Decimal(".002683")
    weight=(B(".105")-B(".0831"))/(B(".105")-B(".0141"))
    slow=B(".004441")+B(".002683")*weight*(-(B(".0831")-B(".0141"))*15).exp()
    fast=B(".002383")+B(".002683")*(1-weight)*((B(".105")-B(".0831"))*15).exp()
    assert slow.hi<Decimal(".004671") and fast.hi<Decimal(".005212")
def switched(L,mode):
    x = a*L
    e = (1/(a*(x.exp()-2))).exp()
    d = 1-1/((x-eta).exp()-2)
    eps = upper(2*(-x/2).exp()/x,B(".000222"))
    principal = B("1.78108")*a*e*(B(".27629")*L-B("1.345"))/(d*d*(1-eps)*(w*L-B("1.465")))+B("1e-58")
    t=L-90
    if mode==2:
        return principal+B(".004671")*(-B(".0141")*t).exp()+B(".005212")*(-B(".105")*t).exp()
    if mode==3:
        return principal+B(".002383")*(-B(".105")*t).exp()+B(".004441")*(-B(".0141")*t).exp()+B(".002683")*(-B(".0831")*t).exp()
    dr = (1+t/90)/(1+B(".0119")*t)
    freq = (1+B(".0103")*t)*(-B(".0216")*t).exp()
    mix = sqrt((1+B("1.43")*(-B(".069")*t).exp())/B("2.43"))
    return principal + B(".002332")*(-B(".105")*t).exp()+B(".006765")*freq*dr*dr*mix+B(".00005011")*(-B(".139")*t).exp()

rows = ((90,"95.5",".2084597746",".2064858322"),("95.5","100.5",".2075419191",".2043087257"),
    ("100.5",105,".2043382371",".2029462231"),(105,108,".2038230242",".2021296913"),
    (108,120,".2015069554",".2003101454"),(120,140,".2006763297",".1999732597"),
    (140,155,".2017074341",".2015694941"),(155,4600,".1984755779",".1984755779"))
def report(mode):
    threshold={0:".0000269289",3:".0000254295",2:".00002078048"}[mode]
    for i,(l,r,left,right) in enumerate(rows):
        gaps=[]
        for x,ordinary in ((l,left),(r,right)):
            s=switched(B(x),mode)
            g=B(ordinary)-s-(B(".000014") if i<4 else 0)
            assert g.lo>Decimal(threshold)
            print("endpoint",x,s.hi,g.lo)
            gaps.append(g.lo)
        print("row min",i+1,min(gaps))
if __name__=="__main__":
    checked()
    for mode in (0,3,2):
        report(mode)
