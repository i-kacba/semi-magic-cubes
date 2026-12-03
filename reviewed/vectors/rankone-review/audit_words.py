"""Enumerate the two height inequalities and certify the constants with rationals."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt, factorial
from pathlib import Path

CU, CL, FLOOR = Q("1.897672"), Q("5.009966"), Q(".074")


def index(word):
    return max(map(abs, word))


def cap(word):
    a, b, c = word
    upper = max(b*c-a*a, a*c-b*b, a*b-c*c)
    lower = max(-2*b*c-a*a, -2*a*c-b*b, -2*a*b-c*c)
    bounds = [const / coeff for const, coeff in ((CU, upper), (CL, lower))
              if coeff > 0]
    return min(bounds, default=None)


def enumerate_words():
    # A majority sign can be made positive, then the two positive entries ordered.
    # The proof in REVIEW.md bounds both positive entries by 74 and |negative| by 34.
    found = {}
    equal = []
    for a, b in combinations_with_replacement(range(1, 75), 2):
        for c in range(-34, 75):
            if c == 0 or 0 < c < b:
                continue
            word = (a, b, c)
            bound = cap(word)
            if bound is None:
                equal.append(word)
            elif bound >= FLOOR:
                found[word] = bound
    assert equal == [(n, n, n) for n in range(1, 75)]
    return found


def canonical(word):
    return min(tuple(sorted(word)), tuple(sorted(-n for n in word)))


def log_bound(x):
    # log(x) = 2 atanh(z), where z=(x-1)/(x+1).
    z = (x - 1) / (x + 1)
    assert 0 < z < 1
    terms = 160
    part = 2 * sum(z**(2*i+1) / (2*i+1) for i in range(terms))
    tail = 2*z**(2*terms+1) / ((2*terms+1)*(1-z*z))
    return part, part + tail


def exp_bound(x):
    terms = 30
    assert 0 < x < 2
    part = sum(x**i / factorial(i) for i in range(terms))
    return part, part + x**terms / factorial(terms) / (1-x/(terms+1))


def fmt(pair):
    return "[" + ", ".join(f"{float(v):.12f}" for v in pair) + "]"


def verify_constants():
    d = 10**20
    floor_j = 2 + Q(isqrt(8*d*d), d)
    upper_j = floor_j + Q(1, d)
    ln2, ln3, ln5, ln11 = map(log_bound, map(Q, (2, 3, 5, 11)))
    ln_j = log_bound(floor_j)[0], log_bound(upper_j)[1]
    ln_halves = log_bound(Q(3, 2))
    ln_tenths = log_bound(Q(11, 10))
    upper = tuple(v/3 for v in ln_halves)
    lplus = tuple((ln2[i]+ln_tenths[i]/2)/3 for i in (0, 1))
    lminus = tuple(v/3 for v in ln2)
    dlo = tuple(-(18*ln2[i]+ln5[i]+2*ln_j[i])/6 for i in (1, 0))
    dhi = tuple((4*ln2[i]+3*ln11[i])/6 for i in (0, 1))
    print("delta endpoint values (rounded for display)", fmt((dlo[0], dhi[1])))
    assert Q("-2.872522") < dlo[0] <= dlo[1] < Q("-2.872521")
    assert Q("1.661045") < dhi[0] <= dhi[1] < Q("1.661046")
    for s, lbound in (("+", lplus), ("-", lminus)):
        elo = tuple(-ln3[i]-lbound[i]-2*upper[i] for i in (1, 0))
        ehi = tuple(2*ln2[i]/3+upper[i]+2*lbound[i] for i in (0, 1))
        xlo = tuple(-ln3[i]/4-lbound[i] for i in (1, 0))
        xhi = tuple(ln2[i]/3+upper[i] for i in (0, 1))
        print(f"D {s} residual", fmt((elo[0], ehi[1])),
              "diagonal", fmt((xlo[0], xhi[1])),
              "sum", fmt((elo[0]+dlo[0], ehi[1]+dhi[1])))
        assert elo[0] + dlo[0] > -Q("4.488378")
        assert ehi[1] + dhi[1] < Q("2.752168")
        assert xlo[0] > -Q(".521588") and xhi[1] < Q(".366205")
    assert CU == Q("2.752168")/2 + Q(".521588")
    assert CL == Q("4.488378") + Q(".521588")


if __name__ == "__main__":
    verify_constants()
    words = enumerate_words()
    # Compare complete lists and rational height caps, independently of representation.
    source = {}
    for line in Path("../rankone/words.txt").read_text().splitlines():
        a, b, c, bound, _ = line.split()
        key = canonical(tuple(map(int, (a, b, c))))
        assert key not in source
        source[key] = Q(bound)
    assert source == {canonical(w): g for w, g in words.items()}
    distinct = [w for w in words if len(set(map(abs, w))) == 3]
    big = {w: g for w, g in words.items() if index(w) >= 19}
    high = max(big, key=big.get)
    small = [w for w in words if index(w) <= 6]
    large = {w: g for w, g in words.items() if index(w) >= 7}
    large_max = max(large, key=large.get)
    print("Words independently matched", len(words), "max index", max(map(index, words)))
    print("Distinct absolute indices", len(distinct), "max index", max(map(index, distinct)))
    print("Repeated absolute index", len(words)-len(distinct))
    print("Words attaining gmax exactly 0.074", sum(g == FLOOR for g in words.values()))
    print("Index at least 19", len(big), "largest gmax", high, big[high], float(big[high]))
    high_g = [w for w, g in words.items() if g > Q(".15")]
    print("Words with gmax > 0.15", len(high_g), "max index", max(map(index, high_g)))
    print("Index at most 6", len(small))
    print("Index at least 7", len(large), "largest gmax", large_max,
          large[large_max], float(large[large_max]))
    height_cap = Q(".3854")
    assert large[large_max] < height_cap
    y_upper = 12 * exp_bound(3*height_cap)[1]
    r_cubed_upper = 72 * exp_bound(6*height_cap/2)[1]**2
    assert y_upper < 39 and r_cubed_upper < 9**3
    print(f"At g <= 0.3854, H(Y) < {float(y_upper):.9f} (display), H(r) < 9 (certified)")
    Path("small_words.gpinput").write_text(repr(small).replace("(", "[").replace(")", "]") + "\n")
