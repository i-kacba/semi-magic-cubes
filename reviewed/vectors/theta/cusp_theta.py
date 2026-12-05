"""Finite labels and a numerical check of the standard-cusp theta shells."""
from cmath import exp, pi
from collections import Counter
from itertools import product

OMEGA = complex(-0.5, 3**0.5 / 2)
R = (
    (-1, -1, -1, -1, -1), (-1, 1, 1, 1, 1), (0, -1, 1, 0, 0),
    (0, 0, 0, -1, 1), (0, 1, 1, -1, -1),
)


def characteristic(v):
    beta = [sum(a*b for a, b in zip(row, v)) for row in R]
    h = (1, 1, 1, 1, -1)
    a = [0.5 - b*s/3 for b, s in zip(beta, h)]
    b = [0.5 + x/3 for x in beta]
    delta = (-(beta[0] + beta[4]) % 3 + 1) % 3 - 1
    return beta, a, b, delta


def coefficient(a, b, delta, k, u):
    u2 = sum(t*t for t in u)
    result = 0j
    for n, m in product(range(-3, 4), repeat=2):
        x_num, y_num = 3*n + delta, 3*m + delta
        if x_num*x_num + x_num*y_num + y_num*y_num != 3*k:
            continue
        x, y = x_num/3, y_num/3
        term = exp(pi*1j*(OMEGA*x*x*u2 + x*y*(1-u2) + 2*(x*b[0] + y*a[4])))
        for i, t in enumerate(u, start=1):
            z = (y-OMEGA*x)*t
            term *= sum(exp(pi*1j*(OMEGA*(p+a[i])**2 + 2*(p+a[i])*(z+b[i]))) for p in range(-9, 10))
        result += term
    return result


def main():
    counts = Counter()
    u = (0.13+0.07j, 0.19-0.09j, -0.07+0.08j)
    labels = [v for v in product((-1, 0, 1), repeat=5)
              if next((x for x in v if x), 0) == 1 and sum(x*x for x in v) == 3]
    fixed_patterns = Counter()
    paired_orders = Counter()
    for v in labels:
        beta, a, b, delta = characteristic(v)
        candidates = [0, 3, 9] if delta == 0 else [1, 4, 7]
        k = next(k for k in candidates if abs(coefficient(a, b, delta, k, u)) > 1e-8)
        odd = sum(beta[i] % 3 == 0 for i in range(1, 4))
        if delta:
            assert (2*odd - 1 - 3*delta - 2*beta[0]*delta) % 6 == 0
        elif odd:
            assert v == (1, 0, 0, -1, -1) and odd == 3 and beta[0] % 3
        if beta[2] % 3 == 0 and delta:
            fixed_patterns[beta[1]*delta % 3, beta[3]*delta % 3] += 1
        if (v[0]+v[1]) % 3 == 0:
            paired_orders[k] += 1
        counts[bool(delta), odd, k] += 1
    assert fixed_patterns == {pair: 1 for pair in product(range(3), repeat=2)}
    assert paired_orders == {0: 4, 1: 6}
    print(dict(sorted(counts.items())))
    print('fixed cusp leading patterns:', len(fixed_patterns))
    print('paired cusp leading exponents:', dict(sorted(paired_orders.items())))


if __name__ == '__main__':
    main()
