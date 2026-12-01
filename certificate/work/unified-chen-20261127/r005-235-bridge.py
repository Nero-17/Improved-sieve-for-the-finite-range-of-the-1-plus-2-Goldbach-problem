"""Rational outward checks for candidate A with fixed physical slopes at L >= 235."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
sys.path.insert(0, str(work.parent / "our-proof-chen-source" / "certificate"))
from bounds import I, SCALE, Interval, as_text, exp, exp_times, log

boxes = [
    (".0925", ".305", ".305", ".45375", ".305", ".45375", 1, "1/4"),
    (".0925", ".305", ".45375", ".6025", ".305", ".45375", 1, "1/2"),
    (".305", ".3475", ".305", ".3475", ".305", ".3475", 2, "1/6"),
    (".305", ".3475", ".3475", ".390", ".305", ".3475", 1, "1/2"),
]

def upper(value):
    return Q(I(value).hi, SCALE)

def sqrt_upper(value):
    return Q(isqrt(I(value).hi*SCALE)+1, SCALE)

def budget(left, parts, width):
    extension = width / left
    def harmonic(a, b):
        if a >= b:
            return I(0)
        return (log(b/a) + exp_times(Q(".12")*left*a, -left*a/2)
                + exp_times(Q(".12")*left*b, -left*b/2))
    measurements = []
    for box in boxes:
        l, h, u, v, b, c, mult, wt = map(Q, box)
        l, h = l-extension, h+extension
        u, v = u-extension, v+extension
        b, c = b-extension, c+extension
        strips = I(0)
        for j in range(parts):
            lower = l+(h-l)*j/parts
            right = l+(h-l)*(j+1)/parts
            strips += harmonic(lower, right)*harmonic(u, min(v, 1-b-lower))
        mass = mult*min(upper(strips), upper(harmonic(l,h)*harmonic(u,v)))
        if mult == 1:
            mass += upper(harmonic(max(l,u), min(h,v)))**2
        measurements.append(wt*sqrt_upper(mass*harmonic(b,c)/15))
    norm = (Q(".555")/Q(".7397")*Q("2.5")*left**2*2
            *((Q(".003367121")+Q(".00022817"))*Q(143,120)+Q(1,5000)))
    factor = exp_times(norm, (Q(".460")/Q(".99889")-Q(".5"))*left+Q(1,18))
    return measurements, upper(factor*sum(measurements,Q(0)))

if __name__ == "__main__":
    for left in (235,240,245):
        values, fee = budget(Q(left), 8, Q(".0125"))
        print(left, *[as_text(I(x),True,10) for x in values+[fee]])
