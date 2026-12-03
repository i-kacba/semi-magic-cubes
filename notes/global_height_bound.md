# Global height bounds for the additive cube grid

Use the [additive grid](README.md#equivalent-search-for-three-translated-triples) `x_ij³ = A_i + B_j`, with both offset lists strictly increasing and positive integer roots. Write `a = x_00` for the least root, `Z = x_22` for the largest, and `h = x_02 − x_00`, `v = x_20 − x_00` for the spreads of the first row and column.

**Outcome.** No unconditional absolute bound was obtained, and none of the global routes examined here can produce one without a new arithmetic input. Two results are proved unconditionally.

- Every mixed root difference of a rectangle is divisible by 6.
- Every grid satisfies `hv > 12(a+h+v)` and `hv > 12(Z+24)`. [Kernel proof](../lean/SpreadHeight.lean)

Both are relations between parameters, not absolute bounds. The canonical-height route on the row elliptic curve bounds only the *number* of rows, in terms of the Mordell–Weil rank. In the computed near-solutions the rows lie 1.6 to 5.6 times above the proven Lang bound, a floating-point observation, so heights do not separate three rows. The missing statement (K) of §4 says that no cube class contains three positive points of the row cubic. It is the nonexistence statement itself. Its weaker finiteness form for one row-gap ratio is also open for every ratio of positive rank: all but finitely many classes would contain at most two such points. Finiteness would not exclude a solution. An absolute bound proves (K) only together with a search of the finite range it leaves.

## 1. What an absolute bound has to decide

Bounds of the roots in terms of the gaps are free. If `H = x_il³ − x_ij³` then `H ≥ 3x_ij² + 3x_ij + 1`, so `x_ij < (H/3)^(1/2)`. Conversely a bound on the least gap bounds every root. Suppose the least gap is a row gap between columns `j` and `l`. Then the six roots of these columns are bounded. The shift `s` to the third column satisfies `y_0³ − y_1³ = x_0³ − x_1³` for two of these rows, with `y_i` the third-column roots. This bounded nonzero difference bounds `y_0,y_1`, hence `s`. An absolute bound is therefore the same as an upper bound for the least gap. The exact scan excludes every axial gap up to `10^13` ([log](../evidence/minimum-gap-1e13.log)).

Fix the row-gap ratio `λ = q/p` with `p = B_1 − B_0`, `q = B_2 − B_0`. A grid is then exactly a triple of distinct points of the plane cubic `D_λ: Z³ − X³ = λ(Y³ − X³)` with `0 < X < Y < Z`, whose values `Y³ − X³` lie in one class of `Q*/Q*³` ([§1 here](simultaneous_arithmetic.md#1-the-transposed-lift-is-automatic)). Scaling each point to `Y³ − X³ = p` gives the rows, and distinct rows give nine distinct entries. The points with values in a class `c` are the rational points of a genus-10 `μ_3`-twist `C_λ^c`. Hence finitely many primitive grids with ratio `λ` is equivalent to the following statement. All but finitely many twists `C_λ^c` have at most two positive rational points.

No unconditional method is known to give this for any `λ` of positive rank. Uniform bounds for rational points on curves give counts of the shape `c(g)^(1+rank)`, which never reach two and grow with the rank of the twist ([Dimitrov–Gao–Habegger](https://arxiv.org/abs/2001.10276)). An absolute bound would also prove finiteness of all primitive grids, which is out of reach for the same reason. The Bombieri–Lang conjecture predicts non-density but supplies no explicit bound.

## 2. Proven relations from both axes

**Lemma 2.1.** If `a³ + d³ = b³ + c³` in integers, then `6 | b + c − a − d`.

*Proof.* `t³ ≡ t` modulo 2 and modulo 3. ∎

The factor is sharp: `1³ + 12³ = 9³ + 10³` has mixed difference 6, and the 2,878 rectangles with roots below 1500 have gcd 6. In a grid the rectangle on rows `i<k` and columns `j<l` therefore has mixed difference at least `6(k−i)(l−j)`, the sum of its adjacent rectangles. This needs no common prime of the gaps, unlike estimate (3) of the [mixed-difference note](global_descent_mixed_differences.md).

**Theorem 2.2.** Put `s = a+h+v`. Then `12s < hv` and `12(Z+24) < hv`. More generally take any rectangle on rows `i<k` and columns `j<l`, let `a,b,c,d` be its ordered corners with `a` smallest and `d` largest, and put `s = b+c−a`, `h = b−a`, `v = c−a`. Then `3(k−i)(l−j)s < hv`. [SpreadHeight.lean](../lean/SpreadHeight.lean)

The cube identity gives `(s−d)(s²+sd+d²) = 3hv(b+c)`. The following positive difference gives a sharper estimate for the denominator:

```
2(s²+sd+d²) − 3s(b+c) = 2(s−d)² + 3s(2d−b−c) > 0.
```

Multiplying and cancelling the positive denominator gives `(s−d)s < 2hv`. The mixed difference `s−d` is the sum of the `(k−i)(l−j)` adjacent mixed differences, each at least six. The outer rectangle contains four, so `s ≥ Z+24`. These are `rectangle_mixed_height`, `mixed_at_least_six_area`, `rectangle_spread_bound`, and `outer_spread_bound` in Lean.

An upper bound on `hv` would give an upper bound on the height. For integers `q>p≥0`, `height_of_spread_growth` proves that the additional hypothesis `(hv)^q ≤ C Z^p` implies `12^q Z^(q−p) < C`. No such uniform growth estimate has been established.

## 3. The height route on the row curve

The row `(x,y,z)` with `y³ − x³ = p`, `z³ − x³ = q` gives the point

```
(X, Y) = (4pq·yz/x², 4pq(2pq/x³ + p + q))   on   E_λ: Y² = X³ + 16(pq(q−p))².
```

This is `(x³, xyz)` on `w³ = u(u+p)(u+q)` with the flex `(0,0)` sent to infinity. Substitution gives `Y² − X³ = 16p²q²(q−p)²`.

Voutier and Yabuta prove Lang's conjecture for `y² = x³ + b` with sharp constants. Their normalization is `ĥ = lim h(x(2^n P))/(2·4^n)`, with `h` the logarithmic height of the `x`-coordinate. For sixth-power-free `b` and nontorsion `P`, their Theorem 1.2 gives `ĥ(P) > C log|b| − c` with `C ∈ {1/6, 1/18, 1/24, 1/36}` determined by the Tamagawa numbers at primes above 3. Every curve met below is in case (c), where `ĥ(P) > (1/18)log|b| − 0.44`. For every nonzero integer `b`, their Theorem 1.3 gives `ĥ(P) < h(x(P))/2 + (1/6)log|b| + 0.3`. [Voutier–Yabuta, Acta Arith. 173 (2016)](https://arxiv.org/abs/1305.6560)

**Proposition 3.1.** Fix positive integers `p < q`. Let `μ` be the Theorem 1.2 bound for the sixth-power-free model of `E_λ`, assumed positive, `r` its rank and `t` its torsion order. Every positive integral row `(x,y,z)` with these gaps satisfies `ĥ < ρ`, where

```
ρ = log 2 + (3/4)log(pq) + (1/3)log(4pq(q−p)) + 0.3
```

depends only on `p,q`. The number of such rows is at most `t·(1 + 2(ρ/μ)^(1/2))^r`.

*Proof.* Since `x ≥ 1` and `y − x ≥ 1`, `p = (y−x)(y² + xy + x²) > y²`, and likewise `q > z²`. The numerator of `X = 4pq·yz/x²` is at most `4pqyz < 4(pq)^(3/2)`, and its denominator is smaller, so `h(X) < log 4 + (3/2)log(pq)`. Theorem 1.3 with `b = 16(pq(q−p))²` gives `ĥ < ρ`. Rows in distinct classes modulo torsion differ by a nontorsion point, so these classes are at distance at least `μ^(1/2)` in the height norm. Disjoint balls of radius `μ^(1/2)/2` around them lie in the ball of radius `ρ^(1/2) + μ^(1/2)/2`. Each class contains at most `t` rows. ∎

The common radius uses integrality. Rows of a rational grid with the same gaps, equivalently points of `D_λ` in the class of `p`, have no a priori height bound in terms of `p,q`. For them the same count holds only below a chosen height cutoff.

This is what the height route gives: a bound on the count in terms of the rank, the usual gap principle. It is not an absolute bound, and it cannot reach two. An effective Mordell theorem of the usual shape `h(P) ≤ C·h(curve)` would add nothing, since rows already satisfy it.

**Numerical observations.** [Output](../evidence/global_height_checks.log). Heights and angles are floating-point PARI values, not certified intervals. The case labels and the chord relations are exact.

- The 6,355 seed gap pairs give 1,477 primitive two-row configurations, all in case (c). Observed: the two rows have heights between 1.56 and 5.56 times the bound, and their difference between 3.11 and 10.9 times. Every row has height below the radius `ρ` of Proposition 3.1. The numerical Gram determinant of the two rows is positive, with an angle of at least 53.4° in the height pairing. Their independence is therefore observed, not proved.
- In the first 25 primitive gaps with three positive pairs, the observed heights of the pair points lie between 1.03 and 4.66 times the bound. Seventeen satisfy the chord relation `P_i = ±P_j ± P_k`, checked in exact rational arithmetic.

In these data every difference of two complete rows is at least three times the proven bound. A contradiction from heights would need `ĥ(R_i − R_k)` below the bound for some pair of rows, and the data show no such smallness. Nothing in the observed heights distinguishes three rows of a grid from three generic small points of the lattice.

The column curve gives the same picture with the column ratio. By the [transposed-lift argument](simultaneous_arithmetic.md#1-the-transposed-lift-is-automatic) its conditions are functions of the rows. No inequality coupling the two height lattices was found.

## 4. The missing statement

> **(K)** For every rational `λ > 1`, no class of `Q*/Q*³` contains three positive points of `D_λ(Q)`.

By §1, (K) is the nonexistence statement itself. Each route examined stops short of it.

| Route | What it yields |
|---|---|
| Real estimates with integrality (§2, determinant, mixed differences) | Bounds on flat grids, as relations between `a`, `Z` and the spreads |
| Congruences and Hensel lifting | Nothing: local grids exist modulo every integer |
| Canonical heights and Lang's bound (§3) | At most `t·(1+2(ρ/μ)^(1/2))^r` rows, with `t` the torsion order |
| Uniform Mordell | Counts of the form `c(10)^(1+r)` |
| Rational descent maps with a fixed first column | None: `C_h` has trivial automorphism group and every map `C_h^m → C_h` is constant or a projection ([proof](multiplicative_normalization.md#no-rational-symmetry-can-produce-another-common-neighbor)) |

No statement strictly between the proven relations and (K) was found that would close the argument. Finiteness of grids, for one ratio or for all, would not imply (K). An absolute bound would imply (K) only together with a complete search of the finite range it leaves. A theorem placing every solution in the already checked cases would prove (K) outright, because those cases contain no solution. It would need one of three things.

- A bound on the least gap inside the searched range, currently `10^13`.
- A restriction to the finitely many excluded gap tuples.
- All positive grids lying on curves of genus at most one in the solution variety. Even Lang's conjecture does not predict this.

## 5. Assumptions

The kernel proofs of the mixed difference and spread estimates are indexed in §2. The upper bound on the spread product in `height_of_spread_growth` is an explicit hypothesis. Proposition 3.1 uses the two published Voutier–Yabuta theorems. Its inequalities `y² < p`, `z² < q` and `ĥ < ρ` are also checked on every row of the two-row data. The numerical part of §3 is evidence only. There is no witness and no disproof.
