"""Fixed prime polynomials and endpoint enclosures for the R004 ordinary bound."""

from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "our-proof-chen-source" / "certificate"))
from bounds import I, as_text, exp, log, log_interval


primes = [n for n in range(2, 128) if all(n % d for d in range(2, isqrt(n) + 1))]
slope = Q(50, 193)
left = Q("42.83")


def parity_sum(values, degree):
    coefficients = [Q(1)] + [Q(0)] * degree
    for value in values:
        for j in range(degree, 0, -1):
            coefficients[j] += value * coefficients[j - 1]
    return sum(coefficients)


def sieve_data(head, tail, degree):
    head_primes = [p for p in primes if 3 <= p <= head]
    tail_primes = [p for p in primes if head < p <= tail]
    head_survival = prod(Q(p - 2, p - 1) for p in head_primes)
    probabilities = [Q(1, p - 1) for p in tail_primes]
    assert sum(probabilities) < 1
    head_mass = head_survival * 2 ** len(head_primes)
    terms = [1 - 2 * g for g in probabilities]
    main = head_survival * parity_sum([-g for g in probabilities], degree)
    mass = head_mass * parity_sum(terms, degree)
    moment = mass * sum(map(log, head_primes), I(0)) / 2
    if degree:
        for j, p in enumerate(tail_primes):
            moment += head_mass * (1 - probabilities[j]) * log(p) * parity_sum(terms[:j] + terms[j + 1:], degree - 1)
    return main, mass, moment


def prime_count_upper(t):
    return I(t) / log(t) * (1 + I(Q(3, 2)) / log(t))


def formula(beta, cap, smallest_sieve, branches, cuts, error_cut):
    main_root, _, moment_root = sieve_data(17, cap, 3)
    ordinary = [sieve_data(h, min(t, smallest_sieve), k) for h, t, k in branches]
    main, mass, moment = zip(*ordinary)
    assert list(main) == sorted(main)
    assert list(mass) == sorted(mass, reverse=True)
    assert all(moment[i].lo >= moment[i + 1].hi for i in range(len(moment) - 1))
    v = prod(Q(p - 2, p - 1) for p in primes if 3 <= p <= cap)
    endpoint_error = sum(Q(1, p) for p in primes if p <= cap) - log_interval(log(cap)) - Q('.261497213')
    logs = [log(cap)] + [log(t) for t in cuts]
    harmonic = sum((main[j] * log_interval(logs[j + 1] / logs[j]) for j in range(len(cuts))), I(0))
    harmonic -= main[-1] * log_interval(logs[-1]) + main[0] * endpoint_error
    harmonic += main[-1] * 2 * exp(-beta * left / 2) / (beta * left)
    extra = Q('.002584') + sum(Q(1, p * (p - 1)) for p in primes if cap < p <= 71)
    harmonic += main[0] * extra
    for i, t in enumerate(cuts, 1):
        harmonic += I((main[i] - main[i-1]) * Q('1.52')) / (t * log(t))
    constant = (main_root - harmonic / 2) / v
    log_coefficient = main[-1] / (2 * v)
    fixed_count = -sum(p <= error_cut for p in primes) * moment[0]
    fixed_theta = -sum((log(p) for p in primes if p <= error_cut), I(0)) * mass[0]
    for i, t in enumerate(cuts, 1):
        fixed_count += (moment[i-1] - moment[i]) * prime_count_upper(t)
        fixed_theta += (mass[i-1] - mass[i]) * t
    fixed_error = 2 + slope * (moment_root + (fixed_count + fixed_theta) / 2) / v
    theta_error = slope * mass[-1] / (2 * v)
    count_error = slope * moment[-1] / (2 * v)
    return constant, log_coefficient, fixed_error, theta_error, count_error


def evaluate(beta, data, L):
    L = Q(L)
    constant, main_log, fixed, theta, count = data
    v = beta * L
    return constant - main_log * log(v) - 6 * (fixed * exp(-L/2) +
        (theta + count * (1/v + Q(3, 2)/v**2)) * exp(-(Q(1, 2)-beta)*L))


ordinary_30 = [(11, 71, 2), (7, 53, 2), (5, 31, 2), (5, 17, 2)]
ordinary_35 = ordinary_30 + [(3, 11, 2), (7, 7, 0)]
ordinary_35_refined = [(17,71,2),(13,71,2),(11,71,2),(7,71,2),(7,67,2),
                       (7,47,2),(5,43,2),(5,31,2),(5,23,2),(5,17,2),
                       (5,13,2),(3,11,2),(7,7,0)]
refined_cuts = [150,730,1700,3500,7000,15000,32000,67000,158000,320000,600000,1200000]
base_cuts = [2500, 15000, 90000]
parameters = [
    (Q('.30'), 113, 71, ordinary_30, base_cuts, 71, [left, 43, 44, 46, 47, '47.5', 48]),
    (Q('.35'), 53, 53, ordinary_35, base_cuts + [350000, 1200000], 53, [left, 43, 44, 45, 46]),
    (Q('.35'), 71, 71, ordinary_35, base_cuts + [350000, 1200000], 71, [left, 43, 44, 45]),
    (Q('.35'), 71, 71, ordinary_35_refined, refined_cuts, 71, [left, 43, '43.5', 44, '44.25', 45]),
]
for beta, cap, sieve, rule, cuts, error_cut, ends in parameters:
    data = formula(beta, cap, sieve, rule, cuts, error_cut)
    print("beta, cap", beta, cap)
    for x in data:
        print(as_text(I(x), False, 10), as_text(I(x), True, 10))
    end = Q(ends[-1])
    assert (Q(3, 2) * data[2] * exp(-end/2) * end**2).lo > I(data[1]).hi
    print("endpoint lower bounds", [(str(x), as_text(evaluate(beta, data, x), False, 10)) for x in ends])

g_at_one = log(2) / Q('.9')
left_tail = 3 * exp(-Q('.2')*left)
assert (g_at_one - Q('1.71')*5/(6*left) - g_at_one*left_tail).lo > I('.735').hi
switch_exp = (Q('.381505881') - Q('.045')/48)/Q('.3675')-1
switch = 2*Q('1.78108')*Q('.1')/(3*Q('.158'))*Q('.3675')*exp(switch_exp)
print("b=.3 switch", as_text(switch, True, 11))
