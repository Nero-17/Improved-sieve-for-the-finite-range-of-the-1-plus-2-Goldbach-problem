"""Endpoint proof for the four rough, squarefree parity bounds used in R008."""
from fractions import Fraction
from importlib import import_module
from math import isqrt

B = import_module("r005-center-ramp-check").Bound
primes = [n for n in range(2, 301) if all(n % p for p in range(2, isqrt(n) + 1))]
vertices = [(11,5), (13,6), (19,8), (47,15), (73,21), (113,30), (199,46),
            (283,61), (293,62)]
for (left, low_count), (right, high_count) in zip(vertices, vertices[1:]):
    for index, prime in enumerate(primes, 1):
        if left <= prime <= right:
            assert (index-low_count)*(right-left) <= (high_count-low_count)*(prime-left)
assert primes[-1] == vertices[-1][0] and len(primes) == vertices[-1][1]
parameters = [
    (11, ".016", ".036", "13", "11.75"),
    (13, ".018", ".039", "14", "12.5"),
    (17, ".020", ".040", "14.5", "13.25"),
    (19, ".022", ".044", "15.25", "13.5"),
]


def verify(w, se, so, even_cut, odd_cut):
    se, so, even_cut, odd_cut = map(B, (se, so, even_cut, odd_cut))
    wheel = [p for p in primes if p <= w]
    delta, mobius = B(1), B(1)
    for p in wheel:
        delta *= 1 - B(1) / p
        mobius /= 1 - (-B(p).log() / 2).exp()
    count_error = 2 ** (len(wheel) - 2)

    def target(u, slope):
        return B(".52") + slope * (20 - u)

    def complementary_even(u):
        return 1 + (count_error + len(wheel)) * (-u).exp() / delta - 1 / (delta * u)

    def unrestricted_parity(u):
        return (1 + count_error * (-u).exp() / delta
                + 1 / (4345 * delta * delta) + mobius * (-u / 2).exp() / delta) / 2

    def complementary_odd(u, cutoff):
        harmonic, logmoment, prime_indices = B(0), B(0), 0
        for index, p in enumerate(primes, 1):
            if w < p <= cutoff:
                harmonic += B(1) / p
                logmoment += B(p).log() / p
                prime_indices += index
        return 1 + ((count_error - 1 + prime_indices) * (-u).exp()
                    - harmonic / (u - logmoment / harmonic)) / delta

    tiny_even = []
    for lower, upper in [(1, 900), (900, 3000)]:
        semi = B(0)
        for p in primes:
            if w < p and p*p <= upper:
                arg = max(Fraction(lower, p), Fraction(p))
                semi += B("1.256") / (p * (B(arg.numerator) / arg.denominator).log())
        tiny_even.append(target(B(8), se) - semi / delta)
    tiny_odd = [target(B(p).log(), so) - B(i - len(wheel))/(delta * p)
                for p, i in vertices]
    for u in (B(300).log(), B(8)):
        # This convex function bounds the derivative on [log 300,8].
        assert (u*u*(len(wheel)*(-u).exp()+delta*so)).hi < B("1.256").lo
        tiny_odd.append(target(u, so)
                        - (B("1.256")/u-len(wheel)*(-u).exp())/delta)
    medium_even = [target(u, se)-complementary_even(u) for u in (B(8), even_cut)]
    medium_odd = [target(u, so)-complementary_odd(u, p)
                  for lo, hi, p in [(B(8), B(10), 47), (B(10), odd_cut, 97)]
                  for u in (lo, hi)]
    large = [target(u, slope)-unrestricted_parity(u)
             for cut, slope in [(even_cut, se), (odd_cut, so)] for u in (cut, B(20))]
    margins = [min(x.lo for x in column)
               for column in [tiny_even, tiny_odd, medium_even, medium_odd, large]]
    assert all(x > 0 for x in margins)
    print(w, *(int(100000*x) for x in margins))


if __name__ == "__main__":
    for row in parameters:
        verify(*row)
