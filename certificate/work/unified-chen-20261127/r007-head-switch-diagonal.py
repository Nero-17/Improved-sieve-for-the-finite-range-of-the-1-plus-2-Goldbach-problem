"""Switched square principal term, with only the known short-prime collision."""
from importlib import import_module

cut=import_module('r007-cut')
B=cut.Bound


def principal(left,right,rho='.215',freeze=False,verbose=True,*,shift='0'):
    A=B(3)/32
    M=B(left)
    H=B(right)
    rho=B(rho)
    shift=B(shift)
    eta=B('.0125')
    beta=B(65)/192-eta/M
    _,continuous,error,_=cut.main_bound(left,right,'.45','.0125')
    diagonal=3*M/(8*((beta*M).exp()-1))
    y=B('.741')*(1-2*(-A*M/2).exp()/(A*M))
    collision=1/(1-1/((A*M-eta).exp()-2))
    absent=(1/(A*((A*M).exp()-2))).exp()
    lower=B('.23614')*(rho*H+shift+B('2.4543'))-B('5.128')*(-rho*H-shift).exp()
    assert (B('.23614')*(B('2.4543')+shift)-B('5.128')*(1+rho*M)*(-rho*M-shift).exp()).lo>0
    factor=A*H*(B(5)/16)/(y*lower)*absent*collision*collision
    endpoint=36*A*M*M/y*(-2*(1-rho)*M+2*shift).exp()
    total=(continuous+error+diagonal)*factor+endpoint
    asym_constant=B('.57721')+B(2).log()+B(3).log()/2+B(5).log()/4+B(7).log()/6
    rs=2*(-A*M/2).exp()/(A*M)
    assert (asym_constant+shift-B('10.85')*(1+rho*M/3)*(-(rho*M+shift)/3).exp()).lo>0
    # The C2 factor in the square denominator cancels the C2 in V(z) log z.
    sharp_denom=rho*H+shift+asym_constant-B('10.85')*(-(rho*(M if freeze else H)+shift)/3).exp()
    sharper=A*H*B('1.78108')/(1-rs)/sharp_denom
    sharper*=absent*collision*collision
    improved=(continuous+error+diagonal)*sharper+endpoint
    if verbose:
        print(left,right,'center',str((continuous+error+diagonal).hi)[:21],
              'factor',str(factor.hi)[:21],'endpoint',endpoint.hi,'full diagonal',total.hi,
              'Euler cancellation',improved.hi)
    return (improved,sharp_denom) if freeze else improved


def tapered(left,right):
    baseline=principal(left,right)
    log_radius=B('.215')*left
    error=(-log_radius/3).exp()
    denominator=B('.23614')*(log_radius+B('2.4543'))-B('5.128')*(-log_radius).exp()
    first=(B('.240')+B('6.20')*error)/denominator
    second=(B('.120')+B('5.456')*error)/denominator
    for raw in ('.25','.5','.75','1'):
        weight=B(raw)
        price=1/(1-weight*first)
        price*=price
        cost=baseline*(1+weight*weight*second*price)
        print('taper',left,right,raw,'Fourier normalization',price.hi,'diagonal',cost.hi)


def affine_budget(left,right,ordinary,include17=False):
    wall=import_module('r007-center-wall')
    p0,d0=principal(left,left,freeze=True,verbose=False)
    p1,d1=principal(left,right,freeze=True,verbose=False)
    right_tangent=p0+(p1-p0)*d1/d0
    amounts=[]
    for L,principal_upper in ((left,p0),(right,right_tangent)):
        value=wall.ordinary_gain(left,L,True,True,tangent_at=right,include17=include17)
        amount=B(ordinary)+B(wall.as_text(value,False,12))-principal_upper
        print('affine spectral budget',left,right,L,17 if include17 else 13,amount.lo)
        amounts.append(amount)
    return amounts


def compare_four_branches():
    start,end=105,120
    b0,b1=affine_budget(start,end,'.1653460673',True)
    fixed=B('.002707177')+B('.00141789')
    for left,right,strip in ((105,112,'.00724820'),(112,120,'.00488730')):
        for L in (left,right):
            available=(b0*(end-L)+b1*(L-start))/(end-start)
            used=fixed+B('.002390173')*(-B('.08392857')*(L-start)).exp()
            used+=B(strip)*(-B('.0681')*(L-left)).exp()
            margin=available-used
            assert margin.lo>0
            print('four-branch scalar comparison',left,right,L,margin.lo)


if __name__=='__main__':
    for left,right in [(100,100),(105,105),(105,120),(100,120),(120,140)]:
        principal(left,right)
    tapered(105,120)
    affine_budget(105,120,'.1653460673')
    affine_budget(100,120,'.16087810836')
    affine_budget(105,120,'.1653460673',True)
    affine_budget(100,120,'.16087810836',True)
    compare_four_branches()
