#!/usr/bin/env python3
"""Naive-model mass and small-cofactor near misses of the rectangle-product family.

For a sample of rectangles this lists the smallest nontrivial points of E_D and E_H (canonical
height order, same Mordell-Weil bases as witness_search_rectangle_product.py), computes the
ninth value N = u^3 + s^3 - x1^3 exactly for all pairs, and reports

  * mass = sum over pairs of (1/3) |num N|^(-2/3): the expected number of cubes if the
    numerators behaved like random integers of their size (den N is always a cube here);
  * the pairs whose numerator is k * (cube) with k composed of primes below 1000 and
    |k| <= --cofactor, i.e. ninth values that miss a cube only by a small cube-free factor.

The mass of the omitted larger pairs is bounded by the reported tail estimate, because the
terms decay like (H(u) H(s))^(-2) and both point lists are complete up to their height bound.

Run from this folder:
    /tmp/wss-venv/bin/python -B witness_search_rectangle_mass.py --max-root 4000 --every 10
"""

import argparse
import json
import math
from fractions import Fraction

import witness_search_rectangle_product as w

pari = w.pari
SMALL_PRIMES = [p for p in range(2, 1000) if all(p % q for q in range(2, int(p**0.5) + 1))]


def small_points(E, basis, torsion, d, count):
    if not basis:
        return []
    vecs, _ = w.lattice_vectors(w.pari.ellheightmatrix(E, basis), count)
    out = []
    for v in vecs:
        for t in range(len(torsion)):
            P = w.exact_point(E, basis, torsion, v, t)
            if int(pari.length(P)) == 1 or P[0] == 0:
                continue
            u, u2 = w.from_weierstrass(d, w.frac(P[0]), w.frac(P[1]))
            out.append((float(pari.ellheight(E, P)), u, u2, v))
    out.sort(key=lambda r: r[0])
    return out


def logabs(q):
    q = Fraction(q)
    return math.log(abs(q.numerator)) - math.log(q.denominator) if q else float("-inf")


def cube_free_small(m):
    """Return (k, rest_is_cube) with m = k * c^3 * rest, k built from primes < 1000."""
    k = -1 if m < 0 else 1
    m = abs(m)
    for p in SMALL_PRIMES:
        if m % p:
            continue
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        k *= p ** (e % 3)
    r = int(pari.sqrtnint(m, 3)) if m > 0 else 0
    return k, r**3 == m


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-root", type=int, default=4000)
    ap.add_argument("--every", type=int, default=10)
    ap.add_argument("--count", type=int, default=40, help="points per curve, both signs")
    ap.add_argument("--cofactor", type=int, default=10**6)
    ap.add_argument("--seeds")
    ap.add_argument("--skip-max-root", type=int, default=4000)
    args = ap.parse_args()
    if args.seeds:
        jobs = [(r, sorted(e)) for r, e in w.seed_rectangles(args.seeds, args.skip_max_root)]
    else:
        jobs = [(r, []) for r in w.rectangles(args.max_root)]
    jobs = jobs[:: args.every]
    total = 0.0
    total_old = 0.0
    best = []
    near = []
    for rect, extra in jobs:
        x1, y1, x2, y2 = rect
        D, H = x2**3 - x1**3, y2**3 - x1**3
        markD = [(x1, x2), (y2, y1)] + [o for o in (w.orient(e, D) for e in extra) if o]
        markH = [(x1, y2), (x2, y1)] + [o for o in (w.orient(e, H) for e in extra) if o]
        ED, BD, _, TD, _, _ = w.mordell_weil(D, markD)
        EH, BH, _, TH, _, _ = w.mordell_weil(H, markH)
        PD = [p for p in small_points(ED, BD, TD, D, args.count) if p[1] not in (x1, y2)]
        PH = [p for p in small_points(EH, BH, TH, H, args.count) if p[1] not in (x1, x2)]
        mass = 0.0
        mass_old = 0.0
        top = None
        noncube_den = 0
        for hd, u, u2, vd in PD:
            for hh, s, s2, vh in PH:
                N = u**3 + s**3 - x1**3
                if N == 0:
                    continue
                den = N.denominator
                if int(pari.sqrtnint(den, 3)) ** 3 != den:
                    noncube_den += 1  # N cannot be a cube: no mass
                    continue
                M = N.numerator
                logterm = -math.log(3) - (2 / 3) * math.log(abs(M))
                # Primitive integer scale of the grid if N were a cube; grids inside the
                # earlier exhaustive boxes (signed |root| <= 20000, positive root < 10^6)
                # are booked separately.
                scale = math.lcm(u.denominator, s.denominator)
                log_top = math.log(scale) + max(
                    math.log(y1), logabs(u), logabs(u2), logabs(s), logabs(s2),
                    (math.log(abs(M)) - math.log(den)) / 3)
                positive = min(u, u2, s, s2) > 0 and N > 0
                if log_top <= math.log(20000) or (positive and log_top < math.log(10**6)):
                    mass_old += math.exp(logterm)
                    continue
                mass += math.exp(logterm)
                if top is None or logterm > top[0]:
                    top = (logterm, str(u), str(s), str(N))
                if abs(M) >= 10**12:
                    k, ok = cube_free_small(M)
                    if ok and abs(k) <= args.cofactor:
                        near.append({"rect": rect, "u": str(u), "u2": str(u2), "s": str(s),
                                     "s2": str(s2), "k": k, "digits": len(str(abs(M))),
                                     "ratio": round(math.log(abs(k) + 1) / math.log(abs(M)), 4)})
        total += mass
        total_old += mass_old
        best.append((top[0] if top else -1e9, rect, top))
        print(json.dumps({"rect": rect, "nD": len(PD), "nH": len(PH), "mass": mass,
                          "mass_in_old_boxes": mass_old, "noncube_den": noncube_den,
                          "max_log10_term": round(top[0] / math.log(10), 2) if top else None}),
              flush=True)
    best.sort(reverse=True)
    near.sort(key=lambda r: r["ratio"])
    print(json.dumps({"sampled": len(jobs), "every": args.every, "mass_sampled": total,
                      "mass_extrapolated": total * args.every,
                      "mass_in_old_boxes_sampled": total_old,
                      "largest_terms": [[round(b[0] / math.log(10), 2), b[1], b[2][3][:60]]
                                        for b in best[:5]],
                      "small_cofactor_near_misses": near}), flush=True)


if __name__ == "__main__":
    main()
