"""Check the PC-385 constants and compute the detector from the Fock expansion."""
from fractions import Fraction as Q
from math import comb, exp, factorial, isclose, log1p, sqrt


def amplitude(theta, signal, bath, returned, lost):
    if returned + lost != signal + bath:
        return 0.0
    factor = sqrt(factorial(returned) * factorial(lost)
                  / (factorial(signal) * factorial(bath)))
    return factor * sum(
        comb(signal, j) * comb(bath, k) * sqrt(theta) ** (j + bath - k)
        * (-sqrt(1 - theta)) ** (signal - j) * sqrt(1 - theta) ** k
        for j in range(signal + 1) for k in range(bath + 1) if j + k == returned
    )


def detector(theta, background, energy, max_bath=16):
    ratio = background / (1 - theta + background)
    probability = 0.0
    for bath in range(max_bath + 1):
        for lost in range(bath + 2):
            state = [
                sqrt(1 - energy) * amplitude(theta, 0, bath, r, lost)
                + sqrt(energy) * amplitude(theta, 1, bath, r, lost)
                for r in range(bath + 2)
            ]
            weight = (1 - ratio) * ratio**bath
            probability += weight * (sum(v*v for v in state) / 2 + state[0]*state[1])
    return probability, ratio ** (max_bath + 1)


eta, back, budget = Q(1, 4), Q(1, 100), Q(1, 256)


def shift_squared(energy):
    return eta * energy * (1 - energy) / (1 + back)**4


weak = 2 * Q(89, 100) * Q(9, 10)**2 * shift_squared(budget)
ambiguous = weak / 81
strong = shift_squared(Q(1, 2)) / 20
assert weak > Q(1, 755) and strong > Q(1, 755) and ambiguous > Q(1, 61000)
assert budget * eta / (1 + back - eta) < Q(1, 768)
assert 1_000_000 * (Q(1, 755) - Q(1, 768)) > 1
assert Q(1_000_000, 61000) > 7 and Q(1, 2**8) == budget
for theta in (0.0, float(eta)):
    for u in (float(budget), 0.5):
        actual, tail = detector(theta, float(back), u)
        predicted = 0.5 + sqrt(theta*u*(1-u)) / (1+float(back))**2
        assert abs(actual-predicted) < tail + 5e-15
        print(f'theta={theta} u={u} detector={actual:.12g} omitted bath mass={tail:.3g}')
print(f'converse={-float(budget)*log1p(-float(eta/(1+back))):.12g} '
      f'adaptive rate={1/768:.12g}')
