"""Nine finite two-block weights from L=90 to L=130, with preassigned corrections."""
from decimal import Decimal
from fractions import Fraction as F
from importlib import import_module
from math import comb
import sys

calc = import_module('r008-two-block-extend')
B = calc.B
fixed = (
    (90,95,(87,58,29,17,12,10,7,7,6),(525,352,201,96,46,22),(86,111,138,160,175,194,216,240)),
    (95,100,(103,68,36,22,15,10,7,8,7),(790,421,235,103,68,46),(92,121,146,167,188,211,232,248)),
    (100,105,(157,87,45,22,17,12,8,10,8),(1190,525,352,157,96,46),(96,123,151,177,196,219,242,261)),
    (105,115,(157,96,45,29,19,15,10,7,5),(1785,790,421,201,103,68),(111,143,170,194,217,240,262,279)),
    (115,120,(235,157,68,45,29,19,12,8,6),(3900,1785,790,352,157,96),(116,147,175,199,224,251,276,297)),
    (120,125,(235,157,87,45,29,22,15,10,7),(5750,2590,1190,525,235,103),(126,160,184,209,232,260,283,307)),
    (125,128,(352,235,103,58,36,29,17,11,8),(8500,3900,1785,525,235,103),(126,157,185,212,236,265,297,323)),
    (128,130,(352,235,103,58,36,29,17,12,8),(8500,3900,1785,790,352,157),(129,164,193,222,246,273,299,323)),
)
old_switch = {90:('.19280601','.18674293'),95:('.18291089','.18087686'),100:('.17921708','.17884808')}
early_sq = {90:'.000433561',95:'.000413562',100:'.000401067'}
root_plans = {l:(split,cutoffs) for l,r,_,_,_,split,cutoffs in calc.slabs}
# At each breakpoint specify the row (one-based) and the rank of P.
# All selected classes take S_j=P. A zero entry omits the class j=2.
outer_ends={29:(352,0),45:(790,0),68:(1785,352),
            96:(2590,525),157:(3900,790),235:(5750,1190)}
active_rows={105:((4,68),),
             120:((4,96),(5,68)),
             125:((3,235),(4,157),(5,96),(6,68)),
             128:((3,235),(4,157),(5,96),(6,68),(7,45),(8,29))}

def weights(l,r,inner,outer,gates):
    k0=(8,6,4,3,3,2,2,4,3)
    k1=(13,9,7,5,5,3,3,2,2)
    heads=[(F(h)+F((c-h)*(l-90),40)+F(1,2))//1 for h,c in zip(k0,k1)]
    degrees=((432,632,632,652,652,652,652,430,430) if l<105 else
             (632,632,632,652,652,652,652,652,652))
    slopes=[F(3,8)]*3+[F(49,100)]*5
    starts=[F(n,8)-t*F(r-l,2) for n,t in zip(gates,slopes)]
    for at in (l,r):
        ends=[F(3,32)*at,*[h+t*(at-l) for h,t in zip(starts,slopes)],F(65,192)*at]
        assert all(x<y for x,y in zip(ends,ends[1:]))
    rows=list(zip(heads,inner,(0,0,0,*outer),degrees))
    exact_decimal=lambda t:Decimal(t.numerator)/t.denominator
    return rows,[exact_decimal(x) for x in starts],[exact_decimal(x) for x in slopes]

def costs(l,r):
    if l<105:return [F(t) for t in old_switch[l]],F(early_sq[l])
    return calc.switch_bounds(l,r,'.2175'),F(calc.square(l).hi)

def fixed_refunds(l,r,rows,pair_only=False):
    if l not in active_rows:return F(0),0
    Z=B(3)*l/32
    Y=B('.741')*(1-2*(-Z/2).exp()/Z)
    edges=[(B(3)/32,B(0)),*calc.old.gates,(B(65)/192,B(0))]
    def gate(i,t):
        slope,offset=edges[i]
        return calc.short.env['min'](B(65)*t/192,calc.short.env['max'](B(3)*t/32,slope*t+offset))
    total=F(0); classes=0
    for row,split in active_rows[l]:
        i=row-1
        k,u,m,degree=rows[i]
        v=gate(i+1,l)
        harmonic=calc.short.env['min']((v/gate(i,l)).log(),(gate(i+1,r)/gate(i,r)).log())
        harmonic-=2*(-Z/2).exp()/Z+B('.000011')
        base=calc.lower(calc.short.vol[k]*Z*harmonic/(2*B('.744605')))
        norm=F((3*B(50)/193*(B(3)*r/32)/Y*(2**k)*calc.short.vol[k]*(v-B(l)/2).exp()).hi)
        prime_factor=calc.upper((1+B('1.5')/v)/v)
        head_log=calc.upper(calc.short.heads[k]/2)
        small_log=calc.log_mean(u,split)
        inner_log=calc.log_mean(k,u)
        hit=1-calc.elements(k,u,1)[1]
        for j,big in enumerate((split,*outer_ends[split])):
            if not big or (pair_only and split>=68 and j==0):continue
            assert k<=u<split<=big and (not m or big<=m) and calc.physical[big]<Z.exp().lo
            triple=comb(split-u,3-j)
            fourth=comb(split-u,4-j)
            mass=triple*(1+u-k)+fourth
            effect=hit*calc.elements(u,split,3-j)[0]-calc.elements(u,split,4-j)[1]
            assert base>0 and effect>0
            log_small=triple*((3-j)*small_log*(1+u-k)+inner_log*(u-k))+fourth*(4-j)*small_log
            marked=log_small+mass*(head_log+j*calc.log_mean(split,big))
            credit=(base*(calc.elements(split,big,j)[0] if j else 1)*effect
                    -norm*comb(big-split,j)*(F('1.002')*mass+prime_factor*marked))
            assert credit>0
            total+=credit
            classes+=1
    return total,classes

def compare(slab,pair_only=False):
    l,r,*params=slab
    rows,starts,slopes=weights(l,r,*params)
    ordinary=calc.ordinary(l,r,rows,starts,slopes)
    root=F(calc.root_credit(l,r,*root_plans[l]).lo) if l in active_rows else F(0)
    upper,classes=fixed_refunds(l,r,rows,pair_only)
    switched,square=costs(l,r)
    raw=[F(a.lo)-b-square-F('1e-12') for a,b in zip(ordinary,switched)]
    margins=[x+root+upper for x in raw]
    print(l,r,'ordinary',*[str(x.lo)[:15] for x in ordinary],'raw',*[f'{float(x):.9f}' for x in raw],
          'root',f'{float(root):.10f}','upper',f'{float(upper):.10f}',
          'classes',classes,'net',*[f'{float(x):.12f}' for x in margins],flush=True)
    assert min(margins)>F('0.0000371' if pair_only else '0.0003')
    return margins,classes


def use_actual_spectral_gates():
    """Choose the physical endpoint in both positive estimates (C13)--(C15)."""
    import ast
    short = calc.short
    spectral_path = short.here / 'r007-octave-low-slab.py'
    spectral_source = spectral_path.read_text(encoding='utf-8')
    gate_options = '(0.,.25,.5,.75,1.)'
    assert spectral_source.count(gate_options) == 2
    # Both older functions consider five effective endpoints. In (C13)--(C15)
    # the interpolation weight is fixed to one before taking any minimum.
    tree = ast.parse(spectral_source.replace(gate_options, '(1.,)'))
    names = {'spectral_row', 'finite_tail'}
    tree.body = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
    directed = short.scope['Outward']().visit(tree)
    exec(compile(ast.fix_missing_locations(directed), str(spectral_path), 'exec'), short.env)
    calc.old.spectral_row = short.env['spectral_row']
    calc.old.finite_tail = short.env['finite_tail']


def uniform_square(left):
    """Ordinary square and original endpoint allowance (C22)."""
    z_log = B(3)*left/32
    return (B('.75')/(B('.70')*(z_log.exp()-1))
            + B('11.25')*z_log/B('.70')*(-B(left)/5).exp()
            + 6*z_log*(left+1)/B('.70')*(-3*B(left)/10).exp() + B('1e-8'))


def check_central_table():
    """Recompute (C25) from the three-wheel gates, (C22), and the actual outer gate."""
    import re
    gates = import_module('r008-three-weight-gates')
    gates.wheel.activate()

    def forbidden_positive_moment(*args):
        raise AssertionError('The central table uses only the three reciprocal-wheel weights.')

    calc.rough = calc.packet.rough = forbidden_positive_moment
    use_actual_spectral_gates()
    paper = (calc.short.here / 'r008-central-lemma.tex').read_text(encoding='utf-8')
    rows = re.findall(r'\{\[(\d+),(\d+)\]\}\s*&\s*(\d+)&(\d+)&(\d+)&(\d+)&(\d+)', paper)
    published = {(int(l), int(r)): tuple(map(int, values)) for l, r, *values in rows}
    assert len(published) == len(fixed)
    scale = 10**9
    for slab in fixed:
        left, right, inner, outer = slab[:4]
        options, clearance, width = gates.floor_options(slab, F(1, 2))
        assert all(len(option) == 1 for option in options)
        assert clearance > F('.000268') and width < F('.138')
        cutoffs = [option[0] for option in options]
        weights_, starts, slopes = weights(left, right, inner, outer, cutoffs)
        ordinary = calc.ordinary(left, right, weights_, starts, slopes)
        root = F(calc.root_credit(left, right, *root_plans[left]).lo) if left in active_rows else F(0)
        refunds, _ = fixed_refunds(left, right, weights_)
        square = uniform_square(left)
        charged = [F(x.lo) + root + refunds - F(square.hi) - F('1e-12') for x in ordinary]
        ordinary_units = [(scale*x)//1 for x in charged]
        switched_units = [-((-scale*F(x))//1) for x in gates.wheel.switch[left]]
        margin_units = min(a-b for a, b in zip(ordinary_units, switched_units))
        output = (*ordinary_units, *switched_units, margin_units)
        print(left, right, *output, flush=True)
        assert output == published[left, right] and margin_units > 193160


if __name__=='__main__':
    if '--central-table' in sys.argv:
        check_central_table()
    else:
        for row in fixed:
            compare(row,'--pairs-only' in sys.argv)
