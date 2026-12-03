# Witness search: rectangle-product, parametric and designed families

Affirmative line, 2026-11-30. **No witness.** Scripts `witness_search_*.py`, logs `witness_search_*`, formal statements in [WitnessSearch.lean](../lean/WitnessSearch.lean), [WitnessTripleContact.lean](../lean/WitnessTripleContact.lean), [WitnessFixedRatio.lean](../lean/WitnessFixedRatio.lean), [WitnessQuotientSection.lean](../lean/WitnessQuotientSection.lean), [WitnessEightCubeCertificate.lean](../lean/WitnessEightCubeCertificate.lean), [WitnessFreshFamily.lean](../lean/WitnessFreshFamily.lean), [WitnessTwistedCubic.lean](../lean/WitnessTwistedCubic.lean) [WitnessFixedSum.lean](../lean/WitnessFixedSum.lean) and [WitnessFixedSumFactor.lean](../lean/WitnessFixedSumFactor.lean) (pinned Lean 4.33.1, formal-conjectures `9097e2f`; check logs [1](../evidence/witness_search_lean.log), [2](../evidence/witness_triple_contact_lean.log), [3](../evidence/witness_fixed_ratio_lean.log), [4](../evidence/witness_quotient_section_lean.log), [5](../evidence/witness_eight_cube_certificate_lean.log), [6](../evidence/witness_fresh_family_lean.log), [7](../evidence/witness_twisted_cubic_lean.log), [8](../evidence/witness_fixed_sum_lean.log), [9](../evidence/witness_fixed_sum_factor_lean.log): no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound` only).

| Experiment | Box | Result |
|---|---|---|
| Rectangle-product sieve | all 4,017 primitive positive cube rectangles with roots ≤ 4,000; new row × new column over ≈2,000 × 2,000 points of canonical height ≤ T on the two axial curves; 1.60·10¹⁰ pairs | 0 survivors after 40 primes |
| Same, seed rectangles | all 2,519 rectangles with largest root 4,005–19,998 inside the integer two-row seeds (2,656 seed points added as extra marked points); 1.00·10¹⁰ pairs | 0 survivors after 40 primes |
| Naive-mass calibration | every 10th rectangle, 40 smallest points per curve | expected witnesses in the new box ≈ 6·10⁻⁶; in the old exhaustive boxes ≈ 0.2 |
| (R) data | marked pairs of all 4,017 rectangles | 6 rectangles with one dependent pair, none with two |
| Parametric pilot, lines | 308 lines in Euler's `(p, q)` plane × 22 × 22 group-law sections | 146,032 nondegenerate covers; minimum genus 7 overall and 13 with a positive real branch; nothing of genus ≤ 1 |
| Parametric pilot, conics and cubics | 150 conics and 90 cubics in the same plane × 22 × 22 sections; every positive pair tested at all `t` of height ≤ 12 | 115,200 nondegenerate pairs, 13,399 with a positive branch, 2,445,783 exact `t`-tests; all 7,908 cube hits degenerate; no witness |
| `F*`, kernel-checked | one of the 7 lowest-genus positive conic pairs: all `t ≠ −1, ½` of height ≤ 20; all `t ∈ (−1, −0.944)` with denominator ≤ 200 | ninth value never a rational cube (Lean, completeness by kernel reflection) |
| Designed families: conic bundles | the two rational conic bundles of the rectangle surface, 44 rational conics with `μ` of height ≤ 12, 22 × 22 sections | lowest positive genus 4 (bundle C) and 10 (bundle A); all 132 cube hits degenerate |
| Ellipse fibers (genus 4) | 2,196 fibers `p² + 3q² = μ` with `μ` of height ≤ 8 and four sign choices: every `t` of height ≤ 500 (668,602,944 points); 764 of them to height ≤ 2,000 (3,717,892,928 points); 16 to height ≤ 4,000 (311,270,528 points) | every cube value degenerate (598 at height ≤ 500; 588 in the height-2,000 boxes, which contain those of the same fibers); no witness |
| Ellipse family, kernel-checked | general eight-cube family on Euler's plane; fiber `μ = 3/4`: all `t` with numerator and denominator ≤ 40 | proved in `WitnessTripleContact.lean` |
| Quotient by transposition, `μ = 3/4` | the genus-4 fiber double covers the plane cubic `Γ: Z³ = 1369 P₁(w)`; Jacobian rank 6, five points known; all 9,765,624 nonzero combinations of the five with coefficients ≤ 12, tested for a rational preimage | no preimage (involution, quotient map and lift condition proved in Lean) |
| Involutions of the ellipse fibers | 48 fibers (12 `μ` × 4 signs) | each has exactly one rational involution of its branch points, a symmetry of the square (transposition, possibly composed with a row-and-column swap); global form proved in Lean |
| Quotient plane `(a : b : e)` | degree-12 branch form `M`; all 2,017 lines with coefficients ≤ 8; sections `±n(O*O)`, `n ≤ 4`; the sections `±(O*O)`, `±2(O*O)` at all `μ` of height ≤ 2,000 | only the ellipse lines reach genus 4; section lift curves have genus ≥ 16; the four sections lift only at the degenerate `μ = 1` |
| Edge placement of the missing cell | chained sections with coefficients ≤ 1 on three fibers, 102 pairs | genus 4 only when sign-degenerate or equal to the corner family on `1/μ`; otherwise genus ≥ 10 |
| Fixed-ratio third columns (§11) | the group `K_r(Q)` of 7,463 positive 3 × 2 grids (integer seeds and Euler grids): every `mP₀ + nP₁ + k(O*O)`, `|m|, |n| ≤ 4`, on 6,802 grids | no cube hit; the low-degree points (partner, chord, tangential, gap point) are never positive (Lean), and positive-capable points have genus ≥ 16 on the ellipse fibers |
| Kacper's offset-grid controls (§11) | common translates of height ≤ 30,000; points of height ≤ 20,000 on the nine genus-2 curves `D(m, n)` of each grid | no translate; no actual cube rectangle on either grid (none with `X > 0` on Kacper's grid) |
| Mordell–Weil lift on corner fibers (§12) | 12 fibers of `μ`-height ≤ 4: points of `Γ_μ` pulled back from `E(Q)` boxes `|nᵢ| ≤ 2` (ranks 5–7) | only degenerate lifts (repeated rows) |
| Corner-seeded fixed-ratio search (§12) | 7,378 positive corner grids (`μ`-height ≤ 8, `t`-height ≤ 15, both orientations); 1,062,432 group points with `|m|, |n| ≤ 3` | no cube hit |
| Sign choices of the corner construction (§13) | all four `±(M₀ − M₁), ±(M₀' − M₁')` | one family up to swapping rows or columns (Lean) |
| Rank jumps of the row curve (§13) | polynomial sections on 549 corner fibers and 200 lines of Euler's plane | only the known sections (or dependent ones); 26 degenerate lines undecided |
| Picard number of the row-curve K3 (§14) | 549 corner fibers of `μ`-height ≤ 8; point counts over `F_p`, `F_{p²}` at good `p ≡ 1 (mod 3)`, `p ≤ 103` | `ρ(S_F̄p) = 18` at a good prime on every fiber; with the theorems listed in §14 (none in Mathlib) this gives `E(Q(t)) = ⟨M₀, M₁⟩`, saturated; the point counts are computational |
| Twisted cubics (§15) | the 85 lines of slope height ≤ 8 through Euler's base point; 2-descent ranks at specializations; polynomial sections on 7 lines | `rank E(Q(s)) = 2` for row and column curves on all 85 lines, by reduction modulo a good prime (§16, computational certificate; the specialization bounds alone prove nothing); on two lines every lattice pair with coefficients ≤ 2 has genus ≥ 13; the genus-13 pairs on 21 lines to `s`-height 300: only poles and repeated cells |
| Twisted-cubic specializations (§15, §16) | positive pencil rectangles with slope height ≤ 8 and `s`-height ≤ 10 beyond the r4000 and seeds runs: the 350 of 512 with largest root ≤ 1,112,825 (162 left, roots 1,132,285–23,779,889); full Mordell–Weil boxes, 1,395,878,044 pairs | no survivor, no timeout; rows of rank ≥ 3 at 175 specializations and columns at 225 are all used |
| Three row bases in one cube class (§15, §16) | all primitive rows with `z ≤ 4000` (8,869,054,978 rows; streaming design, controls at 650 and 1200) | 233 same-class pairs, all with shapes among the integer seeds; no three rows in one class |
| Integral crossing completions (§17) | every taxicab equality with roots ≤ 100,000 (898,947, from all 5·10⁹ pairs), each completed over the integers with the other five cells unbounded | 7,982 eight-cube squares (roots up to 7.2·10⁶, `S` up to 3.8·10²⁰), no witness |
| Fresh high-multiplicity crossings (§17) | `λ³T`, `λ ≤ 1000`, `T` with ≥ 3 representations (roots ≤ 20,000) and Ta(5), Ta(6): 81,571 crossings | 1,132 eight-cube squares (`S` up to 2.5·10²⁵), no witness |
| Fresh λ³T crossings from the census seeds (§18) | 3,870 seeds (≥ 3 representations, roots ≤ 10⁵), `λ ≤ 1000`, deduplicated against round 11: 82,960 non-homothetic crossings | 307 eight-cube squares (5 new primitive, kernel-checked), no witness |
| Crossing block (10⁵, 10⁶] (§19) | every taxicab equality with all roots ≤ 10⁶ and largest root > 10⁵ (C band enumerator, 4.96·10¹¹ pairs), deduplicated against rounds 11–12: 16,100,858 crossings, each completed over the integers | 83,676 eight-cube squares (3,465 new primitive forms, all kernel-checked), C2 fails up to 193 (kernel-checked), no witness |
| Complete per-S enumeration (§17) | the 34 primitive eight-cube sums `S ≥ 10¹⁸` (to 4.9·10¹⁹), all triples | no square; only the four forced roots lie in two triples |
| Lattice-pair families (§14) | `μ = 3/4`: all 71 positive-capable pairs with coefficients ≤ 2 (genus 4–130); all 550 fibers of `μ`-height ≤ 8 × the eight genus-16 and genus-22 pairs (4,392 families, 481,328,064 points); every `t` of height ≤ 300 | no witness: the 695 sieve survivors (34 fibers) are 523 cube points with repeated cells and 172 poles; height ≤ 40 on the genus-16 family `(−1, 2; 1, −1)` kernel-checked |

## 1. The family

Put a positive cube rectangle `x1³ + y1³ = x2³ + y2³` in the upper-left block:

```text
x1  x2  s
y2  y1  s'
u   u'  Z
```

The array is an additive cube grid (equivalently, after the README's Latin-square rearrangement, a semi-magic square) exactly when

- the new row is a point `P = (u, u')` of the column-pair curve `E_D: Y³ − X³ = D`, `D = x2³ − x1³`,
- the new column is a point `Q = (s, s')` of the row-pair curve `E_H: Y³ − X³ = H`, `H = y2³ − x1³`,
- `N(P, Q) = u³ + s³ − x1³` is a rational cube `Z³`.

This is `rectangle_completion` in the Lean file. Every nine-cube grid contains nine rectangles, so every witness is a rational point of this form for each of its rectangles. For a fixed rectangle the eight-cube grids form the abelian surface `E_D(Q) × E_H(Q)`: the README's elliptic extensions move one column on one curve, here row and column move together. The fixed-corner theorem excludes curves of genus ≤ 1 inside one such surface, so a witness is a sporadic point of the triple cover `Z³ = N` of `E_D × E_H`.

The four points `u ∈ {x1, y2}` and `s ∈ {x1, x2}` repeat a cell and always give a cube (`ninth_of_*`, `trivial_not_injective`). They are removed before sieving.

## 2. What was searched

`witness_search_rectangle_product.py`:

- **Rectangles.** Every primitive solution of `x1³ + y1³ = x2³ + y2³` with `x1 < x2 < y2 < y1 ≤ 4000`, including every pair of representations of sums with three. The seed batch takes every rectangle in a two-row integer seed of `seeds-20000.txt` with largest root above 4,000, and adds that seed's third column as an extra marked point.
- **Mordell–Weil bases.** PARI `ellrank` (effort 0, then 2 and 3 while the lower bound is below the 2-descent upper bound) on `B² = A³ − 432D²`, together with the marked points. Then an independent subset, `ellsaturation` at primes ≤ 50, and LLL on the height pairing. The rank is pinned down (`lower = upper`) for 3,981 of 4,017 rectangles. For the other 36 the box lies in the subgroup found.
- **Points.** All lattice vectors with Néron–Tate norm ≤ T (`qfminim`), T chosen per curve for about 2,000 points with both signs. The minimum T over all curves is 32.9, the median 324 in PARI's normalisation, so the box reaches numerators with hundreds of digits. All signs of roots are allowed.
- **Sieve.** For each of 40 primes `p ≡ 1 (mod 3)` in `[2¹⁸, 2²⁰]` of good reduction: reduce the bases, sum by the group law modulo `p`, map to `u mod p` by `u = (−B − 36D)/(6A)`, and require `u³ + s³ − x1³` to be a cube modulo `p`. A reduction at infinity passes. Each survivor would be recomputed exactly in PARI and tested with `sqrtnint`.

## 3. Results

```text
rectangles 4017   pairs 16,023,374,784   survivors 0   exact hits 0   incomplete-rank rectangles 36
curve ranks used: 1:4  2:2674  3:3483  4:1612  5:249  6:12
points per curve: min 1916, median 1998    CPU: PARI 3984 s, sieve 1250 s
```

Seed batch: 2,519 rectangles, 10,043,771,128 pairs, 0 survivors. The rank is undetermined for 103 rectangles. The curve ranks used are `2:1739 3:1589 4:1370 5:279 6:58 7:3`. Height bounds have minimum 32.5 and median 205.

Pairs passing the first k primes, in the seed batch:

| k | 3 | 5 | 8 | 12 | 16 | 20 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|
| observed | 372,353,587 | 41,401,380 | 1,535,153 | 18,823 | 238 | 5 | 0 |
| pairs / 3ᵏ | 371,991,523 | 41,332,392 | 1,530,829 | 18,899 | 233 | 2.9 | 0.0 |

The survivors follow independent per-prime pass probabilities of 1/3, as for random integers. Nothing in the family biases the ninth value toward cubes at these primes.

**Scope.** This is a bounded observation pending formalization. Exhaustiveness of the box needs three inputs:

1. **Proved in Lean.** `sieve_exhaustive`: correct residues together with the computed failures imply that no listed pair has a rational ninth root. `sieve_step_sound` shows that a rational cube stays a cube modulo every prime not dividing the two denominators.
2. **Standard, not formalized.** Reduction modulo a good prime is a group homomorphism `E(ℚ) → E(𝔽_p)`, so the residues the script computes satisfy the hypotheses `hU`, `hS`.
3. **Computational, heuristic in one step.** The PARI bases generate `E(ℚ)`. The saturation at primes ≤ 50 is not proved complete, and for 36 rectangles the rank is not determined.

The run covers rectangles with roots ≤ 4,000. A primitive witness contains one only if some 2 × 2 block of it, after division by its own gcd, has roots ≤ 4,000.

## 4. Controls

- **Positive control** (`--control`). The trivial points are kept, and exactly the trivial pairs survive: 1,192 of 1,192 expected on three small rectangles, and 16,036 and 15,952 on two large ones. The first ones were checked exactly as cubes.
- **Random model.** The depth table in §3 matches `pairs / 3ᵏ` within sampling noise, so the sieve rejects pairs at the rate a correct test should.
- **Kernel-checked instances.** `cert_1`–`cert_4` are four positive nontrivial eight-cube grids of the 1729-rectangle family with no rational ninth root, each certified by a non-cube residue modulo 73, 31 or 61. For example, `1 9 183/14 / 10 12 207/14 / 316/57 550/57 ?`, whose ninth value times `798³` is `1221030260423`. `control_trivial_row` is a full additive cube grid with a repeated cell.

## 5. Calibration: what such boxes can find

`witness_search_rectangle_mass.py` computes, for every 10th rectangle and its 40 smallest nontrivial points per curve, the naive expected number of cubes `Σ (1/3)|num N|^(−2/3)` over pairs with a cube denominator. Pairs whose primitive integer grid lies in an earlier exhaustive box are booked separately: signed with `|root| ≤ 20,000`, or positive with roots below `10⁶`. [Log](../evidence/witness_search_rectangle_mass.r4000.jsonl)

- New box: `5.8·10⁻⁷` sampled, about `6·10⁻⁶` for all rectangles. Larger points add less, since terms fall like `(H(u)H(s))⁻²`.
- Already excluded boxes: `0.019` sampled, about `0.2` extrapolated.
- No pair with numerator ≥ `10¹²` is a cube times a cofactor ≤ `10⁶` built from primes below 1,000.

The calibration quantifies the README's observation. Under the naive model the probability mass of any height box sits in small grids, and those are already exhausted. A further box of rational points of large height, in this family or the README's, is worth about `10⁻⁵` expected witnesses. A witness, if it exists, needs structure such as a positive-dimensional family or an unusually small point, not more volume.

## 6. By-products

**Hypothesis (R)** of [axial_marked_rank.md](axial_marked_rank.md#4-one-rectangle). The claim: no positive rectangle has dependent row points and dependent column points. It was tested on all 4,017 rectangles by the 2 × 2 height-matrix determinant of each marked pair ([log](../evidence/witness_search_rectangle_dependence.log)).

- Six rectangles have exactly one dependent pair, confirmed exactly:
  - `M0 = 2M1` on `E_D` for `(5,315,248,252)`, `(204,2046,1535,1705)`, `(464,2280,1589,1995)` and `(623,3913,2820,3354)`;
  - `4M0 = −M1` on `E_D` for `(183,1265,366,1256)`;
  - `M0' = −3M1'` on `E_H` for `(17,76,38,73)`.
- None has both pairs dependent, so (R) holds in this range.
- `dependent_marked_pair` checks the first case in the kernel. The other independence verdicts are numerical.

**Lines in the eight-cube variety.** The experiment proposed at the end of [fresh_global_hypotheses.md](fresh_global_hypotheses.md#next-decisive-experiment) cannot produce a witness. A line `b + t·a` in the eight-cube variety lifts to `{(b s + a t, y) : y³ = N(s,t)}`, which lies in the projective plane spanned by `(b,0), (a,0), (0,1)` in `P⁸`. Through a positive distinct point this is a geometrically irreducible real plane cubic, excluded by [plane_cubic_exclusion.md](plane_cubic_exclusion.md). If `N` is a perfect cube, the curve is a line, excluded by the line theorem.

## 7. Parametric families in Euler's plane

Euler's parametrization `a³ + b³ = c³ + d³` has `a = 1 − (p−3q)(p²+3q²)`, `b = −1 + (p+3q)(p²+3q²)`, `c = (p+3q) − (p²+3q²)²` and `d = −(p−3q) + (p²+3q²)²`.

- **Families.** The pilots restrict it to rational curves `t ↦ (p(t), q(t))`.
- **Sections.** New rows are `n0M0 + n1M1` and new columns `m0M0' + m1M1'`, with coefficients in `[−2, 2]`, computed over `ℚ(t)`.
- **The cover.** The ninth value `N(t)` is a rational function, and the nine-cube grids of a family are the rational points of `y³ = N(t)`. Its genus is `B − 2`, where `B` counts the points with `ord N ≢ 0 (mod 3)`.
- **Degenerate pairs.** Pairs whose grid repeats a cube identically are discarded.

**Lines** ([log](../evidence/witness_search_parametric.log), `witness_search_parametric.py`).

- **Counts.** 308 lines: 8 fixed and 300 random with small integer coefficients. 146,032 nondegenerate pairs remain after removing 2,224 degenerate ones. All 984 apparent `B = 0` curves were degenerate: on lines through the origin `2M1' = M0'`, so the new column equals column 0.
- **Smallest branch count.** `B = 9`, genus 7, on `p = −t−1, q = 2t−2` with new row `−M0`. One row is then a reversed negative of another, so the grid is never all-positive.
- **Positive branches.** The smallest is `B = 15`, genus 13, on `p = (1−t)/2, q = (3t+3)/2` with sections `M0+M1` and `M1'−M0'`.

**Conics and cubics** ([log](../evidence/witness_search_parametric_curves.log), `witness_search_parametric_curves.py`).

- **Curves.** Polynomial parametrizations with coefficients in `[−2, 2]` and denominator 1–3, of exact degree 2 or 3. Each is birational onto its image, so no family is a reparametrized line.
- **Positivity.** Decided by isolating the real zeros and poles of the eight cells and testing every interval between them.
- **Witness search.** Every positive pair was tested exactly at all `t = m/n` with `|m|, n ≤ 12`: is `N(t)` a rational cube, and are the nine roots positive and distinct?

| degree | curves (positive rectangle) | nondegenerate pairs | positive pairs | exact `t`-tests | cube hits | lowest `B`: all / positive |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 150 (70) | 72,000 | 8,590 | 1,567,144 | 5,764 | 18 / 33 |
| 3 | 90 (40) | 43,200 | 4,809 | 878,639 | 2,144 | 27 / 51 |

- **No witness.** Every cube hit is a degenerate specialization: a repeated or zero cell, or a pole of a cell. Of the 7,908 hits, 341 are all-positive with a repeated cell. No nondegenerate signed nine-cube grid appeared either.
- **Genus grows with degree.** The branch count of a generic positive family is essentially `deg N`. So conics and cubics give higher genus than lines: the minimum with a positive branch is 31 for conics and 49 for cubics, against 13 for lines.
- **Congruences cannot exclude these families wholesale.** 3,781 positive conic pairs and 1,603 positive cubic pairs have a degenerate rational point on their cover inside the `t`-box, and a rational point is a local point everywhere. A sample of 225 positive conic pairs showed no obstruction at any prime `ℓ ≤ 97` (`witness_search_parametric_local.py`).
- **The minimum is a sevenfold tie.** Seven positive conic pairs share `B = 33`, all with sections `M0 + M1` and `M1' − M0'`.

**`F*`.** One of the seven: `p = 2 + t`, `q = 1 − t − 2t²`, new row `M0 + M1`, new column `M1' − M0'`.

- **Ninth value.** It is `fS(t)/(27(2t−1)³)`, with `fS` an irreducible integer polynomial of degree 33. So the cover is `y³ = fS(t)`, of genus 31.
- **Positive region.** The real `t` where all nine values are positive form `(−1, −0.94411…)`.
- **A rational point.** `t = −1` gives a degenerate full grid with `a = u = 0` and ninth root 3.
- **Certificates.** `witness_search_parametric_lean.py` recomputes `fS` from the construction and prechecks the certificates used in Lean.

## 8. Designed families: the ellipse family

Lower genus needs fewer branch points. On random curves of Euler's plane the branch count is essentially the degree of `N`, so the design looks for curves on which Euler's rectangle has low degree.

**Conic bundles** (`witness_search_triple_contact.py`).

- **Construction.** The rectangle surface `S: a³ + b³ = c³ + d³` contains three rational lines, all of them degenerate rectangles. The planes through a line cut out a conic bundle.
  - Bundle A: `a − c = μ(d − b)`.
  - Bundle C: `a + b = μ(c + d)`.
  - The third bundle is the transpose of A.
- **Families.** For every rational `μ` of height ≤ 12 whose conic has a rational point (`qfsolve`), the conic is parametrized by lines through that point. This gives rectangles of degree 2 in `t`. Sections have coefficients ≤ 2, and every positive pair was tested at all `t` of height ≤ 12.
- **Counts.** 364 values of `μ` were tried and 44 have a rational conic.
  - Bundle A: 1,330 positive pairs, lowest positive genus 10.
  - Bundle C: 284 positive pairs, lowest positive genus **4**, for sections `±(M0 − M1)` and `±(M0' − M1')`.
  - All 132 cube hits are degenerate.

**Why bundle C is special.** On Euler's plane `a + b = 6q·m` and `c + d = 6q` with `m = p² + 3q²` (`ellipse_sums`). So bundle C is exactly the family of ellipses `p² + 3q² = μ`, and on them the rectangle is linear in `(p, q)`.

- With new row `M0 − M1` and new column `M0' − M1'` the chord formulas become `u = −c + (c² − m a²)/(2q(1 − m³))` and similarly for `s`. These are linear on the ellipse.
- So all eight cells are quadratic polynomials in `t`, and the ninth value is a sextic. Its cover `y³ = N(t)` has six simple branch points and genus 4. The whole two-parameter family is an eight-cube family wherever `q ≠ 0` and `m³ ≠ 1` (`ellipse_family_eight_cube`).

**Triple contact** (`witness_search_triple_contact_disc.py`).

- **Setup.** On the ellipse `E_μ` every function reduces to `A(q) + p·B(q)`. The six branch points are the roots of `R(q, μ) = A² − (μ − 3q²)B²`, of degree 6 in `q`.
- **Elimination.** `disc_q R` has degree 255 in `μ`. Its factors have degrees `1, 1, 2, 3, 3, 6, 9, 12, 21, 36`, and the only linear ones are `μ` and `μ − 1`.
  - At `μ = 0` the ellipse degenerates.
  - At `μ = 1` the chord formula divides by zero and the rectangle is degenerate (`a = d`, `b = c`). All six branch points coincide there.
- **Consequence.** For every rational `μ ≠ 0, 1` the six branch points stay distinct. No rational fiber is tangent to the branch curve, which would give genus 3, and none has triple contact, which would give genus 1. Genus 4 is the minimum of this family.
- **A further triple contact cannot be designed** inside the family: it costs two conditions against the single parameter `μ`.

**Rational points on the genus-4 fibers** (`witness_search_triple_contact_sieve.py`).

- **Box.** Every `μ = x² + 3y²` with `x, y` of height ≤ 8: 549 values × 4 sign choices = 2,196 fibers, one canonical parametrization each. Every rational point of Euler's plane lies in exactly one fiber, so no grid is counted twice.
- **Test.** For `t = m/n` in lowest terms the ninth value is a cube iff the integer `K·F(m, n)` is. The sieve uses 36 primes `p ≡ 1 (mod 3)` from 10⁴ up, then an exact check of every survivor.
- **Control.** A perfect-cube sextic keeps all 109,592 points and a random one keeps none.
- **Results.**
  - Height ≤ 500 on all 2,196 fibers: 668,602,944 points, 598 cube values.
  - Height ≤ 2,000 on 764 fibers (191 values of `μ`, stopped at a checkpoint): 3,717,892,928 points, 588 cube values. The remaining 1,432 fibers can be resumed with `--exclude-jsonl witness_search_triple_contact_sieve.h2000.jsonl`.
  - Height ≤ 4,000 on the 16 fibers with `μ ∈ {3/4, 4/3, 7/9, 9/7}`: 311,270,528 points, no cube value.
- **Every cube value is degenerate.** Each is an additive grid with a repeated row, column or cell, 13 of them all-positive. They lie on 67 fibers, for example `μ = 9/16`, `t = 27/37` (`degenerate_point_9_16`), where a section meets a marked point. On such fibers no congruence condition can exclude the cover.
- **No congruence obstruction for `μ = 3/4` either.** That fiber has no rational point at height ≤ 4,000, yet no prime below 2,000 obstructs it modulo `p`.

**Transposition symmetry** (`witness_search_involution.py`; Lean `tau_rect`, `tau_transpose_grid`, `fiber_transpose`).

- Swapping `c ↔ d` in Euler's rectangle is the birational involution `τ(p, q) = (m² + λ(m² − p), λq)` of Euler's plane, with `λ = (1 − m³)/(1 + m³ − 2pm)`. It preserves every ellipse, fixes `a` and `b` up to the scale `λ`, and sends `c, d` to `λd, λc`.
- Both sections have the chord slope `(c + d)/(a + b)`. So `τ` also swaps the new row with the new column and multiplies the ninth value by `λ³`: the points `(p, q)` and `τ(p, q)` give the same square, transposed.
- On a fiber, `τ` is a Möbius involution `σ` of the parameter `t`. The script checks 48 fibers (12 values of `μ` × 4 sign choices).
  - Each fiber has exactly one rational Möbius involution of its six branch points, and `F(σt)(ct − a)⁶ = (a² + bc)³ F(t)` holds exactly.
  - When the row and column sections have the same sign, `σ` is the transposition.
  - When they have opposite signs, `σ` is the transposition composed with the swap of the first two rows and columns. This is again a symmetry of the square.

**The elliptic quotient of the fiber `μ = 3/4`** (Lean §6; `witness_search_quotient_lift.py`).

- **The quotient.** Put `w = t + σ(t) = (7t² + 141/37)/(7t − 1)`. Then the sextic factors as `343 F(t) = (7t − 1)³ · 1369 P₁(w)`, so the genus-4 fiber is a double cover of the plane cubic `Γ: Z³ = 1369 P₁(w)`, which has genus 1. The cover is branched at the six points fixed by `σ`.
- **Lift condition.** A point of `Γ` comes from a rational `t` exactly when `49w² − 28w − 3948/37` is a square (`lift_square`). A point that does not lift is a transposition-symmetric square over a quadratic field, not a rational square.
- **Rational points of `Γ`.** `Γ` has the rational point `(−2/25, −895104/25)` (`quotient_point`).
- **The Jacobian.** It is `J: y² = x³ + 30875270770694991653714997`, with trivial torsion and root number +1.
  - PARI's 2-descent gives `6 ≤ rank ≤ 6`; the lower bound relies on the parity of Sha.
  - Five independent points are known (regulator 837674.17). Neither `ellrank` at effort 5 nor the images of points of the 3-isogenous curve produce a sixth.
- **Chabauty is out of reach:** `rank J(X) ≥ rank J(Γ) = 6 > 4`.
- **Lift search.**
  - The Magma online calculator gives the isomorphism `E ≅ Γ` and the images of the five generators. An affine change `J ≅ E` was fitted and checked on all five.
  - All 9,765,624 nonzero combinations `Σ nᵢGᵢ` with `|nᵢ| ≤ 12` were mapped to `Γ` modulo 48 primes and tested against the lift condition.
  - Exactly one combination survives the 48 primes. It is a base point of Magma's map formula, and computed exactly with the group law of `Γ` it does not lift.
  - **Result:** no rational point of the fiber maps into this part of `Γ(Q)`. Output: [witness_search_quotient_lift.box12.jsonl](../evidence/witness_search_quotient_lift.box12.jsonl).

**The quotient plane** (`witness_search_quotient_plane.py`, `witness_search_quotient_sections.py`, `witness_search_quotient_section_sieve.py`).

- **Model.** Modulo transposition, a rectangle is the point `(a : b : e)` with `e = c + d`.
  - It lifts to a rational rectangle iff `3e(4a³ + 4b³ − e³)` is a square.
  - The ninth value is `M(a, b, e)/((a + b)³ − e³)³`, with `M` an irreducible form of degree 12.
  - So the ellipse family modulo transposition is the cyclic cover `Z³ = M`, `s² = 3e(4a³ + 4b³ − e³)` of the plane.
- **Singularities of `M`.** A 9-fold point at `(1 : −1 : 0)`, a triple point at `(0 : 0 : 1)` and a node at `(1 : 1 : 2)`. The ellipses are the lines through the 9-fold point, which is why they leave a cubic `Γ_μ`.
- **Lines.** All 2,017 lines with coefficients ≤ 8 were tested. Apart from the ellipse lines (genus 4 after the lift), only two lines have at most six branch points of the cube cover:
  - `a = b`: `M` is minus a cube there, but the lift needs `c³ + d³ = 2a³`, which Euler showed has only the solution `c = d = a`.
  - `b = 2a`: genus 13.
- **Sections.** The line `a = b` is a section `O` of `Γ_μ → μ`.
  - With `O` as origin, the sections `±n(O*O)` for `n ≤ 4` are non-torsion; their degrees in `μ` are 16, 76, 121, 241, 316, 496, 601 and 841.
  - The curves on which they lift to rational rectangles are hyperelliptic of genus 16, 76, 121, …. So no section gives a rational or elliptic curve of nine-cube grids.
- **Section sieve.** At every `μ = x/y` with `|x|, y ≤ 2,000` (4,866,351 values), the sections `±(O*O)` and `±2(O*O)` were specialized and tested against the lift condition (40 primes, then exact). Across all 4 × 4,866,351 specializations the only lift is at `μ = 1`, the degenerate fiber (`a = d`, `b = c`). Outputs: [witness_search_quotient_section_sieve.jsonl](../evidence/witness_search_quotient_section_sieve.jsonl).

**The other placement of the missing cell** (`witness_search_edge_placement.py`).

- Relative to the Euler rectangle the missing cell is either the far corner, as above, or an edge cell. In the edge placement the column section lives on a curve that depends on the new row.
- **Box.** Section coefficients ≤ 1 on `μ ∈ {3/4, 4/3, 7/9}`: 102 pairs, 90 of them nondegenerate.
- **Genus.** Genus 4 occurs for only 18 pairs; every other pair has genus ≥ 10.
  - Twelve of the 18 are sign-degenerate: one cell is identically minus another, so they are never all positive.
  - The other six are the corner family itself on the fiber `1/μ`.

## 9. Scope of the parametric and designed results

**Proved in Lean.** Pinned toolchain; axioms `propext`, `Classical.choice` and `Quot.sound` only. The reflection checks use `propext` only.

- `WitnessSearch.lean` §7 ([check log](../evidence/witness_search_lean.log)):
  - `euler_identity`.
  - `fS_eight_cube`, `fS_ninth`: `F*` is an eight-cube family for every `t ≠ ½` with ninth value `fS t / (27(2t−1)³)`.
  - `fS_degenerate`: `t = −1` is a full additive cube grid with `a = u = 0`.
  - `fS_no_cube_box`: no rational cube for any `t ≠ −1, ½` with numerator and denominator ≤ 20 (510 points, `checkBox_20`).
  - `fS_no_cube_interval`: the same for every `t ∈ (−1, −0.944)` with denominator ≤ 200 (678 points, `checkInterval_200`).
  - `fS_no_grid`, `fS_case_19_20` and `fS_witness_proves_target`.
- `WitnessTripleContact.lean` ([check log](../evidence/witness_triple_contact_lean.log), 23 theorems):
  - `chord_third_point`: the chord construction on `Y³ − X³ = D`.
  - `ellipse_rect`, `ellipse_sums`: Euler's rectangle and the relations `a + b = m(c + d)`, `c + d = 6q`.
  - `ellipse_family_eight_cube`: for all rational `(p, q)` with `q ≠ 0` and `m³ ≠ 1`, the grid with new row `M0 − M1` and new column `M0' − M1'` is an eight-cube grid. This is a two-parameter eight-cube family.
  - `fiber_eight_cube`, `fiber_ninth`, `fiber_on_ellipse`, `fiber_positive_at_one`: the explicit `μ = 3/4` fiber with quadratic cells, sextic ninth value `fF t / 1659797504` (`ninth_scale`: `1659797504 = 1184³`), and a positive point at `t = 1`.
  - `fiber_no_cube_box`: no rational cube for any `t` with numerator and denominator ≤ 40 (1,959 points, `checkBoxF_40`).
  - `degenerate_point_9_16`: a rational point of a fiber cover that is a degenerate grid.
  - `sigmaF_involutive`, `fF_sigma`: `σ(t) = (37t + 141)/(259t − 37)` is an involution and `fF(σt)(259t − 37)⁶ = 37888³ fF(t)`.
  - `fiber_transpose`: the cells at `σ(t)` are `37888/(259t − 37)²` times the transposed cells at `t`.
  - `wF_eq`, `fF_quotient`, `fiber_to_quotient`: every rational point `(t, y)` of the fiber with `7t ≠ 1` gives the rational point `(w(t), 7y/(7t − 1))` of `Γ: Z³ = 1369 P₁(w)`.
  - `lift_square`: if `w(t) = w`, then `49w² − 28w − 3948/37 = (14t − 7w)²`.
  - `quotient_point`: `(−2/25, −895104/25) ∈ Γ`.
  - `tau_rect`, `tau_transpose_grid`: for every rational `(p, q)` with `1 + m³ − 2pm ≠ 0` and `λ ≠ 0`, the involution `τ` preserves `m`, maps the rectangle to `λ` times its transpose, swaps the new row and the new column, and multiplies the ninth value by `λ³`.

- `WitnessQuotientSection.lean` ([check log](../evidence/witness_quotient_section_lean.log)):
  - `corner_ninth_quotient`: for every rational rectangle the corner ninth value is `M(a, b, c + d)/((a + b)³ − (c + d)³)³`.
  - `lift_square`: `3e(4a³ + 4b³ − e³) = (3e(c − d))²`.
  - `section_cube`: `M(a, a, e) = −(a(2a − e)(4a² + 2ae + e²))³`, the rational point `O` of every `Γ_μ`.
  - `lift_converse`, `lift_pos_iff`, `lift_nine_cubes`: the exact converse of the lift, with the hypotheses `e ≠ 0`, positivity `a³ + b³ < e³` (for `e > 0`), and the nine-cube corollary.
  - `chord_swap`, `sign_choices_cells`, `sign_choices_ninth`: the four sign choices of the corner construction are one family (§13).
- `WitnessEightCubeCertificate.lean` ([check log](../evidence/witness_eight_cube_certificate_lean.log)): a positive eight-cube grid, its non-cube ninth value and the four sign obstructions it tests (§13).
- `WitnessFreshFamily.lean` ([check log](../evidence/witness_fresh_family_lean.log), 18 theorems): the sections with denominators `2M₁ − M₀`, `2M₁`, `2(M₀ − M₁)` and their column analogues on `μ = 3/4`, the genus-16 eight-cube family `(−1, 2; 1, −1)` with its bounded exclusion `box_R1` (height ≤ 40), and a positive integer example from it (§14).
- `WitnessFixedSum.lean` ([check log](../evidence/witness_fixed_sum_lean.log), 33 theorems, 183 s): the crossing identity of the original square (`square_iff`), the divisor criterion for differences of cubes (`diff_cube_divisor`), the certificate check with its soundness (`diff_mem`); the placement step from the official statement to the recorded crossing order (`official_cells`, `recorded_order`, `official_recorded`, `official_to_recorded`, `to_placement`); three crossings excluded for squares of any size, including official squares at any cell (`official_no_74_592`, `official_no_16904` with `S ≥ 10¹⁸`, `official_no_2233` beyond the census box); the C2 counterexample (`c2_residues`); and the five new eight-cube squares of round 12 (§17, §18).
- `WitnessTwistedCubic.lean` ([check log](../evidence/witness_twisted_cubic_lean.log), 14 theorems): the pencil of twisted cubics through Euler's base point `(1, 0)` (`euler_line`, `pencil_rect`), a positive eight-cube grid from an independent third row at a specialization with its non-cube ninth value (§15), and the genus-13 family over `L = 0` with its bounded exclusion `box_T13` (height ≤ 40, §16).
- `WitnessFixedRatio.lean` ([check log](../evidence/witness_fixed_ratio_lean.log)): see §11.

**Observed, not proved.**

- All run counts in §3, §7, §8, §11 and §12, including the lift searches on `Γ`, the section sieve, the Jacobian ranks and generators (PARI `ellrank`), and the fixed-ratio searches.
- The genus values, which rest on squarefree decomposition and Riemann–Hurwitz.
- The discriminant statement of §8, a PARI factorization.
- The location of positive intervals, from real root isolation.
- The degeneracy of every cube hit, checked by exact rational arithmetic in the scripts.
- The absence of congruence obstructions in the samples.
- The involution on 48 sampled fibers. The global statement is proved (`tau_transpose_grid`); uniqueness of the involution is only observed.
- `rank J(Q) = 6`: 2-Selmer bound 6, five independent points, parity. The Magma isomorphism `E ≅ Γ` and the fitted change `J ≅ E` are checked exactly on the five generators.
- The singularities of `M`, the line scan and the genera of the section curves (PARI). The formula for `M` itself is proved (`corner_ninth_quotient`).
- The Picard numbers of the row-curve K3 surfaces and the conclusion `E(Q(t)) = ⟨M₀, M₁⟩` on 549 fibers, with the missing lemmas listed in §14; the genus table and the deep sieve of §14.
- The 2-descent rank bounds at specializations of the 85 twisted cubics (they prove nothing about the generic rank, §15), the reduction-mod-p rank certificates of §16 (point counts and the theorems listed there), the crossing enumeration and per-S enumerations of §17 (PARI factorizations), their genus tables and sieves, the independence of the third row of `third_row_grid`, and the row-class search of §15.

**Open, stated exactly.**

- `FStarOpenGoal`: for every rational `t` with `−1 < t < −0.944`, `fS t` is not a rational cube.
- `FiberOpenGoal`: the `μ = 3/4` ellipse fiber has no rational point at all. The lift search covers only the subgroup of `Γ(Q)` generated by the five known points (coefficients ≤ 12). A sixth generator and saturation are missing.
- `FamilyR1OpenGoal`: the genus-16 family `(−1, 2; 1, −1)` on `μ = 3/4` has no rational point at all.
- The discriminant statement as a theorem: for every rational `μ ∉ {0, 1}`, `R(q, μ)` is squarefree in `q`.

## 10. Next nonduplicating experiment

The designed-family line in Euler's plane has reached its structural end.

- **Ellipse pencil.** Genus 4 is minimal. The quotient by transposition has genus 1 (rank 5–7 on the computed fibers), but its lift has genus 4.
- **Quotient plane.** No line or conic gives genus ≤ 1 (§8, §12).
- **Edge placement.** It reduces to the same family.
- **Sign choices.** The four sign choices, including the mixed-sign charts with involution `a ↔ b`, are one family up to swapping rows or columns (§13, Lean).
- **Fixed-ratio third columns (§11).** Every member that can be positive has genus ≥ 16.
- **Rank jumps.** The row curve has no new polynomial sections on 549 fibers or on 174 non-degenerate lines (§13). On the 549 fibers it has no new sections over `Q(t)` at all: `E(Q(t)) = ⟨M₀, M₁⟩` (§14, computational).
- **Lattice pairs.** Every other corner-type family on these fibers is a lattice pair `(n₀M₀ + n₁M₁, m₀M₀' + m₁M₁')`. Beyond the corner family, the positive ones have genus ≥ 16; on `μ = 3/4` none of the 71 with coefficients ≤ 2 has a point of height ≤ 300 (§14).
- **Volume.** Mordell–Weil boxes on twelve fibers and the corner-seeded fixed-ratio boxes (§12) find only degenerate lifts. The heuristic count of non-degenerate points on these fibers is about `10⁻¹⁰`.

Fresh experiments, in order of value:

- **Twisted cubics.** On the pencil of twisted cubics through Euler's base point `(1, 0)`, the row and column curves have rank 2 over `Q(s)` on all 85 lines of slope height ≤ 8 (§16, computational certificate by reduction modulo a prime). On two lines every lattice pair with coefficients ≤ 2 has genus ≥ 13 (§15).
- **Row classes.** No three rows in one cube class with entries ≤ 4000 per row, and no same-class pair outside the integer seeds (§15, §16).

Fresh experiments, in order of value:

0. **Fixed common sums `S` in the original square** (next, assigned by the parent). Enumerate every positive triple `x³ + y³ + z³ = S` completely, by factoring `S − x³ = (y + z)(y² − yz + z²)` for each `x`. Then look for three disjoint rows and three disjoint columns meeting in nine distinct cells.
   - **Overlap.** The literature reports no 3 × 3 semi-magic square of cubes with all roots below `10⁶` (Morgenstern 2013; below 300,000, Rubin 2006); this is not reproduced or kernel-checked here. Every triple of a sum `S < 10¹⁸` has all roots below `10⁶`, so only `S ≥ 10¹⁸` is new. Smaller `S` are useful only as controls.
   - **Team theory** (`common_sum_incidence.md`). On a fixed noncube `S` there is no rational formula for a four-cycle of lines. A fixed taxicab edge with a fixed relation `[l]P = [k]Q` admits only finitely many four-cycles.
   - **Necessary condition for a cell `v`.** `v` lies in a row and a column, so `S − v³` is a sum of two positive cubes in at least two ways. This is why sums `S = T + c³` with `T` of high taxicab multiplicity are the natural pivot.
1. **Close a fiber.** Run Prym–Chabauty on `μ = 3/4` (`FiberOpenGoal`), or Chabauty on the genus-16 family `(−1, 2; 1, −1)` (`FamilyR1OpenGoal`).
2. **Close Kacper's offset grid.** Run Chabauty on one of its nine genus-2 curves `D(m, n)` (§11).
3. **Larger row-class box.** The streaming design scales like `N³` in time and needs `8 · N³/6` bytes of temporary disk (about 140 GB at `N = 5000`).
   - Any same-class pair outside the integer seeds would be a new seed for the fixed-ratio search of §11. None has appeared up to 4000.

Larger boxes should run only on an otherwise idle host. `--exclude-jsonl` skips rectangles or curves already in the output files.

## 11. Fixed-ratio third columns (the partner route)

**Setup.** Two positive columns `P₀, P₁` sharing both gaps `(D₁, D₂)` lie on the diagonal cubic
`K_r: (D₂ − D₁)X³ − D₂Y₁³ + D₁Y₂³ = 0`, which also contains `O = (1 : 1 : 1)`. A rational point `P = (X : Y₁ : Y₂)` of `K_r` is a third column exactly when `(Y₁³ − X³)·D₁²` is a rational cube. The route asks for a point of the group `K_r(Q)` (origin `O`) with this property.

**Proved in Lean** ([WitnessFixedRatio.lean](../lean/WitnessFixedRatio.lean), [check log](../evidence/witness_fixed_ratio_lean.log); 14 theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only).

- **Partner.** `partner_gaps`, `partner_grid`.
  - For `x = (A, B, C)`, the column `(A² − BC, B² − CA, C² − AB)` has `N(x) = A³ + B³ + C³ − 3ABC` times the gaps of `x`.
  - So if two columns share their gaps and `N(x)` is a rational cube `m³`, the partner divided by `m` completes a full grid of nine rational cubes.
  - This is the only low-genus member of the route.
- **The partner is the gap-ratio shift.** `shift_ratio`, `shift_eq_partner`.
  - Shifting a column by `τ` keeps its gap ratio only for `τ = 0` or `τ = −e₂/e₁`.
  - The second shift is the partner. On `K_r` it is the third point of the line through `O` and the column.
- **Span.** `span_identity`, `span_third`. In the span of two gap-sharing columns, the only further candidate is one direction: the chord third point `P₀ * P₁`.
- **Sign obstructions.** `partner_not_pos`, `gap_point_not_pos`, `tangential_not_pos`, `chord_not_pos`. Starting from positive columns, none of the following is ever a positive column:
  - the partner `O * P`;
  - the gap point `O * O = (−(D₁ + D₂), 2D₁ − D₂, 2D₂ − D₁)`;
  - the tangential point `P * P`;
  - the chord third point `P₀ * P₁` of two distinct positive points.
- **Why.** The chord case uses Hölder's inequality: `holder_identity` writes the defect as two `N(·)` terms (AM–GM), and equality forces `P₀ ∝ P₁`. Geometrically, the positive points of `K_r` form a strictly convex arc, the graph of `v = φ(u)` with `φ³ = ru³ + 1 − r` and `φ'' = 2r(1 − r)u/φ⁵`, so a line meets that arc at most twice.
- **Consequence.** A positive third column from the group law needs at least two chord steps, for example `P₀ ⊕ P₁ = O * (P₀ * P₁)`. The search group law is sound: `diag_chord` and `diag_tangent` show that its outputs lie on `K_r`.

**Searches** (`witness_search_fixed_ratio.py`; finite and exploratory, not proved).

| Experiment | Box | Result |
|---|---|---|
| Signs | 7,463 positive 3 × 2 grids (the 6,355 integer seeds of `seeds-20000.txt` and Euler rectangles with roots ≤ 150, new rows with coefficients ≤ 3) | partner, gap point, chord and tangential point never positive (as proved) |
| Subgroup search, seeds | all 6,355 integer seed grids; every `mP₀ + nP₁ + k(O*O)` with `|m|, |n| ≤ 4`, `|k| ≤ 1`: 1,525,200 points, 357,379 of them positive | no cube hit ([output](../evidence/witness_search_fixed_ratio.seeds_b4.jsonl)) |
| Subgroup search, Euler grids | 447 positive grids from rectangles with roots ≤ 150 and new rows with coefficients ≤ 2; same box: 107,280 points, 25,427 positive | no cube hit ([output](../evidence/witness_search_fixed_ratio.euler_b4.jsonl)) |
| Partner pairs | 540 pairs `(x, partner(x)/m)` from the rational family `N(x) = m³`, box ≤ 4 | `O*O = P₀ ⊕ P₁` on every pair; no further cube point |
| Family genus | ellipse fibers `μ ∈ {3/4, 4/3, 7/9, 3}`, rows `M₀ − M₁` and `M₀ + M₁`, all combinations with `|m|, |n| ≤ 2`, `|k| ≤ 1` | lowest genus 4 (the partners, never positive) and 10 (chord point and gap point, never positive); lowest positive-capable genus 16 (`P₀ ⊖ P₁`, positive at every sample) ([output](../evidence/witness_search_fixed_ratio.genus.jsonl)) |

For the integer seeds, the earlier exact completion (`complete.py`) excluded only integer third columns. These rational third columns are new tests.

**Exact open condition.** Take a positive 3 × 2 grid `(P₀, P₁)` with gaps `(D₁, D₂)`. The route yields a witness iff some `P ∈ K_r(Q) \ {O, P₀, P₁}` satisfies all of:

- the scaled column `P/κ` is positive;
- `(Y₁³ − X³)·D₁² ∈ Q*³`;
- the nine cubes are distinct.

By the theorems above, `P` is not the chord or tangent third point of two positive points of `K_r`. The searched part is `|m|, |n| ≤ 4`, `|k| ≤ 1` on the listed grids.

**Assessment.** On the lowest-degree base available, the ellipse fibers, the route's positive-capable third columns have genus ≥ 16. The corner construction of §8 reaches genus 4 with positive real points. So the fixed-ratio route does not improve the witness search, and its genus-4 members (the partners) are sign-obstructed by `partner_not_pos`.

**Offset-grid controls** (`witness_search_offset_grid.py`, [output](../evidence/witness_search_offset_grid.controls.jsonl); finite and exploratory). The two controls supplied by Kacper:

- `[[0,3,231],[60,63,291],[130,133,361]]`, with `H = (3, 228, 231)` and `V = (60, 70, 130)`;
- `[[0,1,14],[45,46,59],[105,106,119]]`, with `H = (1, 13, 14)` and `V = (45, 60, 105)`.

A witness with these offsets is a common translate: a rational `τ` and a scale `L` with all nine `L(τ + o)` positive cubes.

- **Direct sieve.** All `τ` of height ≤ 30,000 (1,094,287,095 per grid; 40 primes, then exact). Only the degenerate `τ = 0` survives for either grid. A control grid built from known cubes survives as it should.
- **Lift.** The rectangle quotient `E(m, n)` (`rectangle_quotient.md`) gives a rational rectangle parameter only when `X + m²` is a square. So the rational rectangles of ratio `m/n` lie on the genus-2 curve `D(m, n): y² = (z² − m²)³ + n²(3z² + m²)²`, with `X = z² − m²`.
  - **Supplied points.** They certify only the necessary condition. 17 of the 18 have `X + m²` not a square. The 18th (`m/n = 15/2`) gives `t = 51/14`, but `t, t + 1, t + s, t + s + 1` are not in one cube class.
  - **Search on `D(m, n)`.** All points of height ≤ 20,000 (PARI `hyperellratpoints`):
    - On Kacper's grid, none of the nine curves has a point with `X > 0`.
    - On the earlier control, four curves have such points, but none gives an actual cube rectangle.
  - **Sanity check.** The same procedure recovers `1³ + 12³ = 9³ + 10³` from `D(999, 728)`.
- **Open condition.** A witness on Kacper's grid needs, for each of its nine rectangles, a point of `D(m, n)` with `X > 0` that lifts to a cube rectangle, all with the same `τ`. If any one of the nine genus-2 curves provably has no point with `X > 0`, for example by Chabauty when its Jacobian has rank ≤ 1, the grid is excluded.

## 12. Positive constructions on the corner fibers (round 6)

Two routes, both seeded by the genus-4 corner family of §8, which has positive real points.

**Proved in Lean** ([WitnessQuotientSection.lean](../lean/WitnessQuotientSection.lean), [check log](../evidence/witness_quotient_section_lean.log); 3 theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only). These turn the quotient-plane observations of §8 into theorems valid for every rational rectangle `a³ + b³ = c³ + d³` with `e = c + d`.

- `corner_ninth_quotient`: the corner construction (both new cells built as chords) has ninth value `M(a, b, e)/((a + b)³ − e³)³`. Here `M` is the explicit degree-12 form, and the proof certificate is an explicit 83-term multiple of the rectangle relation.
- `lift_square`: `3e(4a³ + 4b³ − e³) = (3e(c − d))²`. So a point `(a : b : e)` of the quotient plane lifts to a rational rectangle exactly when this form is a square.
- `section_cube`: `M(a, a, e) = −(a(2a − e)(4a² + 2ae + e²))³`. So every fiber cubic `Γ_μ` has the rational point `O` on the line `a = b`.

**Route 1: Mordell–Weil lift search** (`witness_search_quotient_mw.py`). On the fiber `a + b = μe` with `μ = x/y`, the quotient cubic is `Γ_μ: Z³ = C_μ(W, V)`, where `M(yW, xV − yW, yV) = V⁹ C_μ(W, V)`. A point of `Γ_μ` is a nine-rational-cube corner grid exactly when the lift form is a square.

- **Model check.** `--check` confirms `N(t) = V⁹ C_μ/((a + b)³ − e³)³` on the fibers `3/4, 7/9, 9/16`.
- **Small-point version.** It finds almost no points with `|W|, V ≤ 1000`, because `C_μ` has coefficients of degree 12 in `x, y`.
- **Jacobian version (`--mw`).**
  - The covariants of the binary cubic satisfy `J² = 4H³ − 27Δ C_μ²`, so `(H/Z², J/Z³)` maps `Γ_μ` to `E: y² = x³ − 432Δ`.
  - PARI `ellrank` gives generators of `E(Q)`. Every point of the box `|nᵢ| ≤ 2` (plus torsion) is pulled back through the rational roots of `J − Y C_μ` and tested for the lift.
  - About one point in 27 pulls back, an image coset of index 27.

| fiber `μ` | digits of reduced `k` | rank of `E` | points of `E` in the box | points of `Γ_μ` | lifts |
|---|---|---|---|---|---|
| `1/4` | 18 | 7 (7 found) | 78,124 | 1,036 | 2 (degenerate) |
| `3` | 18 | 7 (7 found) | 78,124 | 348 | 0 |
| `4` | 18 | 6 (6 found) | 15,624 | 562 | 2 (degenerate) |
| `1/3` | 19 | 7 (7 found) | 78,124 | 910 | 0 |
| `7/4` | 22 | 5 (5 found) | 3,124 | 112 | 0 |
| `3/4` | 25 | 6 (5 found) | 3,124 | 112 | 0 |
| `7` | 25 | 6 (6 found) | 15,624 | 576 | 0 |
| `4/3` | 26 | 6 (6 found) | 15,624 | 112 | 0 |
| `7/3` | 30 | 7 (7 found) | 78,124 | 1,064 | 0 |
| `13/4` | 32 | 7 (7 found) | 78,124 | 112 | 0 |
| `13` | — | `ellrank` > 300 s | | | |
| `9` | 33 | 7 (7 found) | 78,124 | 1,012 | 2 (degenerate) |

The table covers the twelve fibers of `μ`-height ≤ 4 with the smallest Jacobians ([output](../evidence/witness_search_quotient_mw.jacobian_box2.jsonl)).

The only lifts are degenerate: the new row equals row 1, on the identity `3³ + 4³ + 5³ = 6³` (for example `(−4)³ + 6³ = 5³ + 3³`). Fibers whose reduced Jacobian has more than about 35 digits are out of reach of `ellrank` within 300–600 s: `7/9` and `9/16` time out.

**Route 2: fixed-ratio search seeded by the corner family** (`witness_search_fixed_ratio.py --corner`; finite, exploratory).

- **Seeds.** Every rational `t` of height ≤ 15 on the fibers of `μ`-height ≤ 8 (four sign choices) with all eight cells positive gives two fresh positive grids: columns 0, 1 and, transposed, rows 0, 1 (including the rational `s, s₂`). That makes 7,378 grids.
- **Box.** `mP₀ + nP₁ + k(O*O)` with `|m|, |n| ≤ 3`, `|k| ≤ 1` (two-step sections included): 1,062,432 points, 243,444 of them positive.
- **Result.** No cube hit ([output](../evidence/witness_search_fixed_ratio.corner_b3.jsonl)).

**Eight-cube examples** ([witness_search_eight_cube_examples.jsonl](../evidence/witness_search_eight_cube_examples.jsonl)). These are 60 positive corner grids with eight distinct positive cubes (`μ`-height ≤ 4, `t`-height ≤ 12). Each lists its cells, its non-cube ninth value, and the sign of the partner, chord, tangential and gap points in both orientations. All 480 points are non-positive, as `partner_not_pos`, `chord_not_pos`, `tangential_not_pos` and `gap_point_not_pos` require.

**Conics of the quotient plane.** A rational conic through the 9-fold point `(1 : −1 : 0)` meets `e = 0` again at a simple zero of the lift form, so its lift has at least two branch points and genus ≥ 4. A conic avoiding that point keeps at least 18 cube branch points. So no line or conic beats the ellipse pencil.

**Heuristic.** The fiber sextics have coefficients near `10¹⁵` already at `μ = 3/4` and grow roughly like `height(μ)²³`. A random cube condition then predicts about `10⁻¹⁰` non-degenerate points over all fibers, concentrated at small height, where the `t`-sieves of §8 already searched. Mordell–Weil boxes reach large heights but cannot change this count. Only a new structure (a family of genus ≤ 1 with positive points) can produce a witness.

## 13. Mixed-sign charts, lift converse, a certified example, rank jumps (round 7)

**The mixed-sign charts are the same-sign family relabelled.** Proved in [WitnessQuotientSection.lean](../lean/WitnessQuotientSection.lean) as `chord_swap`, `sign_choices_cells` and `sign_choices_ninth`.

- **Why.** The chord construction commutes with `(X, Y) ↦ (Y, X)` for any arguments. So for every rational rectangle `(a, b, c, d)`:
  - the corner grid with new row `M₀ − M₁` and new column `M₁' − M₀'` at the rectangle `(c, d, a, b)` is the (+, +) grid of `(a, b, c, d)` with its first two columns swapped;
  - the choice (row −, column +) at `(d, c, b, a)` is the (+, +) grid with its first two rows swapped;
  - the choice (−, −) at `(b, a, d, c)` swaps both.
- **Ninth value.** It is the same in all four cases. This needs only the rectangle relation and `(a + b)³ ≠ (c + d)³`.
- **Consequences.**
  - The charts with involution `a ↔ b` and quotient `(c : d : a + b)` add no squares. The relabelling sends the fiber `μ` to `1/μ`.
  - So the round-6 Jacobian search already covers the mixed-sign fibers `1/4, 4, 1/3, 3, 3/4, 4/3`, and its lifts there are the degenerate ones listed in §12.

**Exact lift converse** (`lift_converse`, `lift_pos_iff`, `lift_nine_cubes`).

- **Converse.** If `e ≠ 0` and `3e(4a³ + 4b³ − e³) = r²`, then `c, d = (e ± r/(3e))/2` satisfy `c + d = e`, `c³ + d³ = a³ + b³` and `cd = (e³ − a³ − b³)/(3e)`.
- **Positivity.** For `e > 0`, both are positive exactly when `a³ + b³ < e³`.
- **Nine cubes.** If moreover `(a + b)³ ≠ e³` and `M(a, b, e) = Z³`, the corner grid of `(a, b, c, d)` has the rational ninth root `Z/((a + b)³ − e³)`.
- **What remains open for a witness.** Positivity of the four section cells is not part of the converse, because they are semi-algebraic conditions on `(a : b : e)`.

**A kernel-checked eight-cube example** ([WitnessEightCubeCertificate.lean](../lean/WitnessEightCubeCertificate.lean), [check log](../evidence/witness_eight_cube_certificate_lean.log)).

- **The grid.** The smallest saved example (`μ = 3/4`, `t = 5/3`), scaled to integers, is `[[74, 555, 291], [333, 592, 394], [1221, 1258, ·]]`.
- **What is certified.**
  - `eight_cubes`: eight distinct positive cubes, with the rectangle, row and column relations. It uses only `propext`.
  - `ninth_not_cube`: `1221³ + 291³ − 74³ = 1844553808` is not a rational cube (it is `6 mod 13`).
  - `columns_share_gaps` and `obstructions`: the specific obstructions the example tests. On its fixed-ratio cubic, the partner, chord, tangential and gap points each have entries of both signs.

**Rank-jump route** (`witness_search_rank_jump.py`; finite and exploratory, PARI).

- **Rank jumps are 3 × 2 grids.** A third independent section of the row curve `Y³ − X³ = D`, `D = c³ − a³`, is the same as a second rectangle sharing the first row `(a, c)`. That is a 3 × 2 grid whose third row is independent of the first two.
  - The corner family's third row `M₀ − M₁` is dependent.
  - The partner pairs of §11 are dependent too: on seven samples the 3 × 3 height determinant is about `10⁻³⁷`.
- **Which polynomial sections exist.** A polynomial section `(X, Y)` of `Y³ − X³ = D(t)` has `Y − X = L` dividing `D`, and `(6X + 3L)² = 12D/L − 3L²`.
  - On the ellipse fibers, `deg D = 6` forces `deg L = 2`, or `L` constant with `X` cubic.
  - The script tests every monic divisor with the scalar fixed by a discriminant condition in `κ = λ³`, and tests the constant case through triple critical values of `D`.
- **Ellipse fibers.** On all 549 fibers of `μ`-height ≤ 8, `D` is a product of three irreducible quadratics, and the polynomial sections are exactly `±M₀, ±M₁, ±(M₀ − M₁)`. There is no constant-`L` section ([output](../evidence/witness_search_rank_jump.fibers_h8.jsonl)).
- **Lines of Euler's plane.** On 200 lines (through half-integer points of height ≤ 1, eight directions; `deg D = 12`):
  - 154 lines have exactly `±M₀, ±M₁`.
  - 20 horizontal lines `q = q₀` have two more polynomial sections with `Y − X` constant (`−12` for `q₀ = −1`). These are dependent: the 3 × 3 height determinant at three specializations is about `10⁻³⁷`, against `2.6`–`15` for `(M₀, M₁)` ([dependence](../evidence/witness_search_rank_jump.dependence.jsonl)).
  - 26 lines have a discriminant that vanishes identically, because `D` has repeated or linear factors there. The test is undecided on them ([output](../evidence/witness_search_rank_jump.lines2.jsonl)).
- **Pending proposition** (not proved). For each scanned fiber `μ`, the solutions `(X, Y) ∈ Q[t]²` of `Y³ − X³ = c(t)³ − a(t)³` are exactly the six listed. For each of the 154 lines, they are exactly the four listed.
- **Not covered here.** The scan says nothing about sections with denominators. §14 settles them computationally: the rank over `Q(t)` is 2 and `⟨M₀, M₁⟩` is saturated.

No witness, and no new positive family, came out of this round.

## 14. Rank 2 over `Q(t)` on the corner fibers; the next lattice families (round 8)

**The row curve of a corner fiber has no further sections** (`witness_search_row_k3.py`; computational).

- **The surface.** On `μ = 3/4` the row curve is `E: Y³ − X³ = D(t)` with `D = cF³ − aF³`, which has degree 6 and six simple roots.
  - Its minimal model `S` is an elliptic K3 surface with six fibers of type IV (the lines `Y = ζᵏX`) and a smooth fiber at `∞`.
  - Shioda–Tate gives `ρ(S) = 14 + rank E(Q̄(t))`.
  - `rank E(Q̄(t)) ≥ 4`, from `M₀`, `M₁` and their images under the order-3 automorphism.
- **Point counts.** For good primes `p ≡ 1 (mod 3)` the script:
  - counts `#S(F_p)` and `#S(F_{p²})`;
  - removes the 18 known algebraic classes;
  - forms the characteristic polynomial of Frobenius on the remaining four-dimensional part.

  If that polynomial has no root `p·ω` (`ω` a root of unity), then `ρ(S_F̄p) = 18`. The cycle class map embeds `NS ⊗ Q_ℓ` Frobenius-equivariantly in `H²`, and a power of Frobenius fixes `NS`, so this upper bound is unconditional; the Tate conjecture (the reverse inequality) is not used.
  - **`μ = 3/4`** ([output](../evidence/witness_search_row_k3.mu34.jsonl)).
    - `p = 7, 19, 37, 43` are bad, because the leading coefficient of `D` vanishes.
    - `p = 13` (factor `Φ₃(x/13)`) and `p = 61` (root 61) have such roots, so they bound `ρ(S_F̄p)` only by 20.
    - `p = 31` (`x⁴ − 22x³ + 1953x² − 21142x + 923521`) and `p = 67` have none.
    - So, granted the theorems of the pending proposition below, `ρ(S_Q̄) = 18`, `rank E(Q̄(t)) = 4` and `rank E(Q(t)) = 2`. This route needs no specialization of sections: it uses `ρ(S_Q̄) ≤ ρ(S_F̄p)`.
    - **Consistency check, not a proof** ([output](../evidence/witness_search_row_k3.specialize_mu34.jsonl)). 2-descent (`ellrank`) bounds the rank of the specialized curve by 2 at `t₀ = −1, 1/2, 2, 3`; `t₀ = 1` and `1/3` are jumps to rank 4. Such a bound would bound `rank E(Q(t))` only if the specialization map were injective at one of these `t₀`, and no injectivity certificate is known.
  - **All 549 corner fibers of `μ`-height ≤ 8** ([output](../evidence/witness_search_row_k3.scan_h8.jsonl)).
    - Every fiber has a prime `p ≤ 103` with `ρ(S_F̄p) = 18`. The first such prime is 31 on 229 fibers, 43 on 193, 61 on 70, 67 on 36, 73 on 14, 79 on 2, 97 on 3 and 103 on 2.
    - No fiber is a candidate for a rank jump.
    - The transposition `τ` of §8 carries the column curve to a row curve, so the same conclusion, under the same hypotheses, holds for the column curves.
- **Saturation.** Shioda's height pairing is `⟨P, P⟩ = 4 + 2(P·O) − (2/3)k`, where `k` counts the type IV fibers at which `P` meets a non-identity component.
  - So every height lies in `(2/3)Z`, and every non-torsion section has height ≥ 2/3.
  - `Q(t)`-torsion is trivial: `−432D²` is neither a square, nor a cube, nor `−432` times a sixth power.
  - `M₀`, `M₁` and `M₀ − M₁` have height 4/3, and `⟨M₀, M₁⟩ = 2/3`. The Gram matrix is `(2/3)A₂`, with determinant 4/3.
  - Hermite's bound limits the index of `⟨M₀, M₁⟩` to 2. Index 2 would need a section of height 1/3 or 1, which is impossible.
  - So `E(Q(t)) = Z M₀ ⊕ Z M₁`.
- **Consequence.** On every closed fiber, the corner-type eight-cube families are exactly the lattice pairs: new row `n₀M₀ + n₁M₁`, new column `m₀M₀' + m₁M₁'`.
  - This settles the low-degree denominator ansatz. A section meeting the zero section at most twice has height ≤ 8, so it is one of the 18 lattice vectors with `n₀² + n₀n₁ + n₁² ≤ 4`.
  - On `μ = 3/4` their affine denominators `W` have degree 0 for norm 1 (`±M₀`, `±M₁`, `±(M₀ − M₁)`, the polynomial sections of §13), degree 4 for norm 3 (`±(M₀ + M₁)`, `±(2M₁ − M₀)`, `±(2M₀ − M₁)`) and degree 6 for norm 4 (`±2M₀`, `±2M₁`, `±2(M₀ − M₁)`). Each `W` is a quadratic times a quadratic or quartic, irreducible over `Q`. `WitnessFreshFamily.lean` gives `2M₁ − M₀`, `2M₁`, `2(M₀ − M₁)` and their column analogues explicitly.
- **Pending proposition** (not proved). For each of the 549 fibers, `E(Q(t)) = ⟨M₀, M₁⟩`. The missing lemmas, none of them in Mathlib:
  1. the Shioda–Tate formula;
  2. the Frobenius-equivariance and injectivity of the cycle class map `NS ⊗ Q_ℓ → H²(1)` (the Tate conjecture is not needed);
  3. `ρ(S_Q̄) ≤ ρ(S_F̄p)` at good reduction (specialization of Néron–Severi);
  4. the Lefschetz trace formula and the correctness of the point counts;
  5. Shioda's height formula with the type IV contributions 2/3, the torsion statement, and Hermite's bound in rank 2.

  Lemmas 1–4 give the rank, and lemma 5 gives the saturation.

**The next positive families** (`witness_search_fresh_family.py`; finite and exploratory).

- **Genus table** ([output](../evidence/witness_search_fresh_family.genus_mu34.jsonl)). On `μ = 3/4` there are 576 lattice pairs with coefficients ≤ 2. Of these, 71 can be positive and have no identically repeated cells.
  - The corner family `(1, −1; 1, −1)` is the only one of genus 4.
  - Next come genus 16 (four pairs), 22 (four), 28 (three), 34, and so on up to 130.
  - **Genus 16:** `(−1, 2; 1, −1)`, `(1, −2; 1, −1)`, `(1, −1; −1, 2)`, `(1, −1; 1, −2)`. They use `±(2M₁ − M₀)` or `±(2M₁' − M₀')`, of height 4.
  - **Genus 22:** `(0, 2; 1, −1)`, `(2, −2; 1, −1)`, `(1, −1; 0, 2)`, `(1, −1; 2, −2)`. They use `2M₁`, `2(M₀ − M₁)` or their column analogues, of height 16/3.
- **Deep sieve.** Each family is tested at every point of `P¹(Q)` of height ≤ 300, which is 109,592 points. The test is modulo 24 primes `p ≡ 1 (mod 3)`, with every survivor checked exactly.
  - Controls: a perfect cube survives everywhere, twice a cube survives nowhere, and `t ·` cube survives exactly at the 15 cube ratios.
  - **`μ = 3/4`, all 71 positive-capable pairs:** 7,781,032 points and no survivor ([output](../evidence/witness_search_fresh_family.mu34_all71.jsonl)).
  - **All 550 fibers of `μ`-height ≤ 8, the eight genus-16 and genus-22 pairs:** 4,392 families (`μ = 1` is degenerate), 481,328,064 points. The genus is 16 or 22 on every fiber; 116 families (on 23 fibers) have positive box points. The sieve leaves 695 survivors, all on 34 fibers (`μ` a rational square, or `7`, `1/7`). Exact checks classify them as 523 cube points with repeated cells (degenerate, as in §8) and 172 poles of the sections ([survivor classification](../evidence/witness_search_fresh_family.h8_survivors.jsonl)). No survivor is a non-degenerate cube ([output](../evidence/witness_search_fresh_family.h8.jsonl)).
- **Eight-cube examples** ([output](../evidence/witness_search_fresh_family.examples.jsonl)). There are 24 positive examples on `μ = 3/4`, three per pair.
  - Each has eight distinct positive cells.
  - Each records the obstruction it tests: its ninth value is not a rational cube. The certificate is the first prime `p ≡ 1 (mod 3)` at which `num(N)·den(N)²` is a nonzero non-cube; here `p` lies between 7 and 109.

**Proved in Lean** ([WitnessFreshFamily.lean](../lean/WitnessFreshFamily.lean), [check log](../evidence/witness_fresh_family_lean.log); 18 theorems, 45 s).

- **The six sections.** `row_R1`, `row_R2`, `row_R3`, `col_C1`, `col_C2` and `col_C3` show that `2M₁ − M₀`, `2M₁`, `2(M₀ − M₁)` and their column analogues are explicit points `(X/W, Y/W)` of the row and column curves. These are polynomial identities of degree up to 24.
  - `neg_point` gives the negatives.
  - With `rect`, `corner_row` and `corner_col`, every one of the eight sieved families is an eight-cube family.
- **The genus-16 family.** `WR1_ne_zero` and `family_R1`: the family `(−1, 2; 1, −1)` is an eight-cube grid at every rational `t`.
- **Its bounded exclusion.** `ninth_R1`, `GR1_hom` and `box_R1`: the ninth value is `GR1 t/(2368 WR1 t)³`. It is not a rational cube for any `t` with numerator and denominator ≤ 40 (1,959 points, kernel reflection `checkBoxR1_40`).
- **The example.** `example_family`, `example_eight_cubes` and `example_ninth_not_cube`: the first saved example (`t = 1`), scaled by 575843136, is the positive integer grid `[[6334274496, 27532499940, 34209167652], [25157147004, 33182960712, 38190461496], [80392692871, 81442244935, ·]]`. Its ninth value is `19 mod 31`, which is not a cube.
- **Open, stated exactly:** `FamilyR1OpenGoal`, that this family has no rational point at all.

No witness came out of this round.

- On the corner fibers there are no new sections over `Q(t)`.
- What remains on them is the lattice of pairs. Beyond the corner family, its positive members have genus ≥ 16.

## 15. Twisted cubics of Euler's surface; three row bases in one cube class (round 9)

**The pencil of twisted cubics** ([WitnessTwistedCubic.lean](../lean/WitnessTwistedCubic.lean), `witness_search_twisted_cubic.py`).

- **The pencil.** Euler's quartic parametrization has the rational simple base point `(p, q) = (1, 0)`. The line `(1 + Ls, s)` through it maps to a twisted cubic. Its cells are:
  - `aT = (8 − (L−1)³)s² − 3(L−1)²s − 3(L−1)`;
  - `bT = ((L+1)³ + 8)s² + 3(L+1)²s + 3(L+1)`;
  - `cT = −(L²+3)²s³ − 4L(L²+3)s² − 6(L²+1)s − 3(L−1)`;
  - `dT = (L²+3)²s³ + 4L(L²+3)s² + 6(L²+1)s + 3(L+1)`.
- **Proved in Lean.**
  - `euler_line`: Euler's cells are `s` times these.
  - `pencil_rect`: `aT³ + bT³ = cT³ + dT³` for all rational `L` and `s`.
  - `pencil_trivial`: `s = 0` gives the trivial rectangle.
- **The row curve.** Over each line with `L ≠ ±3`, the row curve `Y³ − X³ = cT³ − aT³` has `D = s · quadratic · quadratic · quartic`, of degree 9.
  - Its elliptic surface has `χ = 3`, so the rank over `Q̄(s)` is at most 10.
  - `M₀`, `M₁` and their `ζ`-images account for only 4 of that.
  - Positive rectangles lie near `s = 0`; for `L = 0` that is `|s| ≤ 0.4`.

**Sections over the lines of slope height ≤ 8** (computational). The specialization ranks below prove nothing about the generic rank; §16 settles it by reduction modulo a good prime.

- **Polynomial sections.** `witness_search_rank_jump.polynomial_sections` searches divisors of degree ≤ 3, on `L ∈ {0, 1/2, ±1/4, 5/4, 1/5}`.
  - The row curve has exactly `±M₀`, `±M₁` and `±(M₀ + M₁)`. On twisted cubics `M₀ + M₁` is a quartic polynomial, and the corner row `M₀ − M₁` has a denominator of degree 5.
  - The column curve has exactly `±M₀'` and `±M₁'`.
- **Specialization ranks** ([first stage](../evidence/witness_search_twisted_cubic.lines_h8.jsonl), [second stage](../evidence/witness_search_twisted_cubic.lines_close.jsonl)). The test covers all 85 slopes `L` of height ≤ 8 with `L ≠ ±3`.
  - On every line, both the row and the column curve have at least two specializations `s₀` with 2-descent rank bound 2.
  - Fourteen lines needed the second stage (`s₀` of height ≤ 6): `±1/4`, `±1/5`, `±5/4`, `±6/5`, `±7/4`, `±8` and `±8/7`.
  - On those lines most specializations have rank 3. That fits a root-number bias but does not exclude an extra section. For example, on `L = 1/4` the column curve has exact rank 2 at 7 of 32 specializations.
- **What the specialization ranks do not show.** A specialization with rank bound 2 bounds the generic rank only where the specialization map is injective. Silverman's theorem gives injectivity outside an unknown finite set, which says nothing about any particular `s₀`, and no injectivity certificate at a point `s₀` is known for these curves (the Gusić–Tadić criterion needs a rational 2-torsion point, and `y² = x³ − 432D²` has none over `Q(s)`). So these bounds are only consistent with generic rank 2. The generic rank itself is settled in §16 by reduction modulo a prime, not by specialization.

**On two twisted cubics, every lattice pair with coefficients ≤ 2 has genus ≥ 13** ([output](../evidence/witness_search_twisted_cubic.genus.jsonl)).

- **Genus table.** On `L = 0` and on `L = 1/2`, every lattice pair with coefficients ≤ 2 (576 on each line) has a cube cover of genus ≥ 13. On the conic fibers the minimum was 4.
  - 165 pairs on `L = 0` and 184 on `L = 1/2` can be positive.
  - The lowest positive ones have genus 13. They use the polynomial row `M₀ + M₁` with column `±(M₀' − M₁')`.
  - The corner family has genus 22 here.
- **Sieve** ([output](../evidence/witness_search_twisted_cubic.genus13_h4.jsonl)). The two genus-13 pairs were tested over all 21 slopes of height ≤ 4, at every `s` of height ≤ 300: 4,602,864 points.
  - 124 points survive: 84 poles and 40 cube points with repeated cells.
  - No witness.

**Specializations with extra rows** (`--rect-sieve`; [output](../evidence/witness_search_twisted_cubic.rect_sieve.jsonl)).

- **The rectangles.** Positive pencil rectangles with slope height ≤ 8 and `s` of height ≤ 10 give 512 primitive integer rectangles that neither the r4000 run nor the seeds run covered. Their largest roots run from 5,505 to 23,779,889.
- **The sieve.** Each rectangle goes through the rectangle-product sieve of §1: full Mordell–Weil bases and about 2,000 × 2,000 points of the row and column curves. This uses every independent row and column of the specialization, not only the lattice of `M₀`, `M₁`.
- **Coverage.** Round 9 sieved the first 236 of the 512 rectangles in order of largest root (941,233,084 pairs); round 10 continued to 350 (§16).
- **Kernel-checked example** (`third_row_rectangle`, `third_row_grid`, `third_row_ninth`).
  - At `(L, s) = (−4/5, 3/7)` the rectangle `3095³ + 5505³ = 3324³ + 5426³` has row rank 4.
  - A row from an extra generator (height determinant 260.4 with `M₀`, `M₁`) and a positive column give the positive eight-cube grid `[[118044850595, 126779025324, 4973530100574], [206950358426, 209963458005, 4973627371965], [105775108619, 116379221502, ·]]`.
  - Its ninth value is `18 mod 31`, so it is not a cube. That is the explicit criterion this example tests.

**Three row bases in one cube class** (`witness_search_row_classes.py`; [output](../evidence/witness_search_row_classes.n1200.jsonl)).

- **The criterion.** `PrimitiveRowFibers.official_iff_three_denominators` reduces the problem to three distinct admissible bases of one primitive shape whose denominators lie in one cube class.
  - Every primitive row `x < y < z` gives such a base. Its shape is `(H, K)/gcd(H, K)` and its base is `x³/gcd(H, K)`, with `H = y³ − x³` and `K = z³ − x³`.
- **The search.** It covers all 239,158,330 primitive rows with `z ≤ 1200`.
  - 4,065 shapes carry two or more rows, up to five.
  - 60 pairs share a cube class.
  - No shape has three rows in one class.
- **Nothing new.** All 60 same-class pairs have shapes among the 1,477 shapes of the integer seeds `seeds-20000.txt`. The control pair of `two_bases` (shape `(1147, 65624)`, denominators 133 and 3591) is among them. So the search finds no two-row seed outside the known ones.
- **Pending proposition** (finite, not kernel-checked). No primitive shape has three distinct admissible bases, from rows with `z ≤ 1200`, whose denominators lie in one cube class.
  - This covers every nine-cube grid whose three rows, each divided by its own gcd, have entries ≤ 1200, whatever their relative scales.

**Proved in Lean** ([WitnessTwistedCubic.lean](../lean/WitnessTwistedCubic.lean), [check log](../evidence/witness_twisted_cubic_lean.log); 8 theorems, 15 s): `euler_identity`, `euler_line`, `pencil_rect`, `pencil_trivial`, `pencil_example`, `third_row_rectangle`, `third_row_grid` and `third_row_ninth`.

No witness came out of this round.

- No new section over `Q(s)` on the twisted cubics: rank 2 on all 85 lines (§16, computational).
- On two of them, the lattice pairs with coefficients ≤ 2 have genus ≥ 13.
- Their extra rows at specializations, and the row classes up to 1200, give no ninth cube.

## 16. Round 10: the remaining specializations, streaming row classes, a kernel box on a twisted cubic

**Rank statements corrected.** §14 and §15 now say exactly what the computations give.

- A specialization with rank bound 2 bounds the generic rank only if the specialization map is injective there, and none is certified. The round-9 specialization bounds therefore prove nothing; the μ = 3/4 specialization check of §14 is a consistency check only.
- The μ = 3/4 rank statement of §14 rests on `ρ(S_Q̄) ≤ ρ(S_F̄p)` and the theorems listed there. The Tate conjecture is not needed (only the unconditional upper bound on `ρ(S_F̄p)` is used), and no specialization of sections is used.

**Generic rank by reduction modulo a prime** (`witness_search_ns_rank.py`; [output](../evidence/witness_search_ns_rank.lines_h8.jsonl)). This replaces the missing specialization-injectivity certificate.

- **The injective map.** For `p ≡ 1 (mod 3)` with `D` squarefree of full degree mod `p`, the surface `S: Y³ − X³ = D(s)Z³` has good reduction. Reduction then maps `E(Q(ζ)(s))` to `E(F_p(s))` injectively modulo torsion.
  - Specialization `NS(S_Q̄) → NS(S_F̄p)` is an injective isometry and carries the trivial lattice onto the trivial lattice.
  - Classes fixed by `Gal(Q̄/Q(ζ))` go to Frobenius-fixed classes, since `p` splits in `Q(ζ)`.
  - This is reduction of the base field, not specialization at a point `s₀` of the base curve, which is why it needs no exceptional-set argument.
- **The bound on `E(F_p(s))`.** The Frobenius-fixed part of `NS(S_F̄p) ⊗ Q` lies in the eigenvalue-`p` part of `H²` (cycle class map; Frobenius acts on `NS` through a finite group).
  - Point counts over `F_{p^k}`, `k ≤ 5`, give the characteristic polynomial `P` of Frobenius on the complement of the known classes: `O`, `F`, the `2 deg D` non-identity fiber components and `M₀, M₁, ζM₀, ζM₁`.
  - The functional equation has sign `+` because the complement is a `Q(ζ)`-space with `Q(ζ)`-linear Frobenius.
  - If `P(p) ≠ 0`, then `rank E(F_p(s)) = 4`. Hence `rank E(Q(ζ)(s)) = 4`, so `E(Q(ζ)(s)) ⊗ Q = Q(ζ)M₀ + Q(ζ)M₁`, and complex conjugation leaves exactly `QM₀ + QM₁` fixed: **`rank E(Q(s)) = 2`**.
- **Counting.** `#S(F_q) = Σ_s (N_aff(D(s)) + 3) + n₀(3q + 1) + (fiber at ∞)`.
  - The cube class of `v ∈ F_q*` is that of its norm in `F_p*`.
  - `N_aff(c) = q − 2 + 2·Re(χ̄(c)J_q)` with `J_q = −(−J_p)^k` (Hasse–Davenport), checked against direct counts for 8 pairs `(p, k)`.
  - The class histogram of `D(s)` comes from a C kernel that visits one element per Frobenius orbit; it matches the numpy count on 9 pairs `(p, k)`.
  - The whole count reproduces the independent K3 counts of §14 at `p = 13, 31` exactly, and every computed `P` satisfies the Weil bounds.
- **Hypotheses checked per curve:** good reduction at `p`; `M₀, M₁` independent (a nonzero height determinant at one specialization, enough because a relation over `Q(s)` would specialize); cube factors of `D` removed exactly (`L = ±1`: `D = s³·(sextic)`, so those two row curves are K3 surfaces).
- **Result: `rank E(Q(s)) = 2` for the row curve and for the column curve on all 85 lines of slope height ≤ 8** (170 curves, 0 open).
  - Certifying primes, row curves: 7 (35 lines), 13 (28), 19 (8), 31 (8), 37 (6). Column curves: 7 (33), 13 (34), 19 (10), 31 (4), 37 (4).
  - 16 row curves and 4 column curves first met a prime with an eigenvalue exactly `p` in the complement; each was certified at a later prime.
  - The Weil bounds hold for every computed polynomial, and the independence determinants are at least 2.95.
  - So on these lines every corner-type eight-cube family is a lattice pair `(n₀M₀ + n₁M₁, m₀M₀' + m₁M₁')` up to finite index (saturation is not checked here); there is no third independent row or column section over `Q(s)`.
- **What this rests on** (none of it in Lean): the Shioda–Tate formula, specialization of Néron–Severi groups at good reduction, the Frobenius-equivariant cycle class map, the Lefschetz trace formula, and the point counts. It is a computational certificate, not a proof.
- **Geometric rank, for information.** On 30 row curves and 22 column curves the certifying prime has no root `p·ω` at all, so `rank E(Q̄(s)) = 4` there as well. On the others the tried primes show eigenvalues `p·ω` with `ω ≠ 1` (on `L = 0`, at every prime up to 43 for the row curve). That leaves room for sections over a larger number field; by the certificate they are not defined over `Q(ζ)(s)` and give no rational family.

**The remaining twisted-cubic specializations** (`--rect-sieve 8 10 --points 2000 --timeout 900`, resuming from the 236-record checkpoint; [output](../evidence/witness_search_twisted_cubic.rect_sieve.jsonl)).

- **Covered:** rectangles 237–350 of the 512 (largest roots 313,420 to 1,112,825), 114 rectangles and 454,644,960 pairs. In total, every pencil rectangle of the box with largest root ≤ 1,112,825: 350 rectangles, 1,395,878,044 pairs.
- **Result: 0 survivors** of the modular sieve, so no exact check was needed. No rectangle hit the 900 s cap and no error occurred.
  - Row rank ≥ 3 at 175 specializations (3 on 119, 4 on 46, 5 on 8, 6 on 2) and column rank ≥ 3 at 225; their extra independent rows and columns are in the boxes.
  - Where 2-descent left the rank undetermined (26 row curves, 20 column curves), the box covers the subgroup generated by the points found, saturated at primes ≤ 50.
- **Stopped at the parent's request** (2026-12-01, a clean stop right after record 350). The remaining 162 rectangles have largest roots 1,132,285 to 23,779,889, starting with `(262745, 1132285, 857387, 943363)`. PARI `ellrank` took 20–350 s per rectangle near the boundary, so the rest needs about 13 hours of one worker.
- **Resume** (exact, from this folder; repeat until 512 records, each batch stays within two hours):

  ```text
  /tmp/wss-venv/bin/python -B witness_search_twisted_cubic.py --rect-sieve 8 10 --points 2000 --timeout 900 --limit 390 --out witness_search_twisted_cubic.rect_sieve.jsonl
  ```

  Raise `--limit` by about 40 per batch. The run skips every rectangle already in the output file.

**Three row bases in one cube class: a streaming design** (`witness_search_row_classes.py`, rewritten).

- **Key.** Rows of one shape have the same ratio `(y³ − x³)/(z³ − x³)`. For `z³ < 2⁵³` its float64 value is correctly rounded, so it serves as an exact collision key; distinct shapes that share a float are separated by the exact gcd check.
- **Passes.** Primitivity costs one gcd per `(x, y)` plus a mask per divisor of `x`, not one gcd per row.
  - Pass 1 streams the keys into value-range bucket files of about 25 million keys, 8 bytes per row on disk.
  - Pass 2 sorts one bucket at a time.
  - Pass 3 recomputes the rows and keeps those whose key repeats.
  - Memory stays below about 0.5 GB, and every row is computed twice instead of once per shard.
- **Controls.** The run at `N = 650` reproduces the round-9 hash design exactly (37,965,262 rows, 1,536 shapes, 26 same-class pairs) in 11 s instead of 39 s. The run at `N = 1200` reproduces it exactly (239,158,330 rows, 4,065 shapes, 60 same-class pairs; the `--control` comparison reports identical shapes and pairs) in 66 s instead of 766 s.
- **N = 3000** ([output](../evidence/witness_search_row_classes.n3000.jsonl)).
  - 3,740,943,967 primitive rows in 28 minutes.
  - 14,618 shapes carry two or more rows, and 176 pairs share a cube class.
  - **No shape has three rows in one cube class.**
  - All 176 same-class pairs again have shapes among the integer seeds `seeds-20000.txt`.
- **N = 4000** ([output](../evidence/witness_search_row_classes.n4000.jsonl)): 8,869,054,978 primitive rows in 95 minutes at reduced priority (427 buckets, 71 GB of temporary keys, deleted afterwards). 21,474 shapes carry two or more rows (23,107 duplicate float keys, so 1,633 float collisions of distinct shapes were separated exactly), 233 pairs share a cube class, **no shape has three rows in one cube class**, and all 233 same-class pairs have shapes among the integer seeds.
- **Relation to the integer search** (`search --seeds 20000` with `complete.py`, README). That search bounds two rows of the common-scale integer grid by 20,000 and completes the third row without bound. This one bounds each primitive row by 4,000 at any relative scale, so neither contains the other.
  - Up to 4,000 every same-class pair has one of the 1,477 seed shapes, so the box adds no new seed.
  - Its new content is the exclusion of triples whose rows, each divided by its own gcd, are at most 4,000, including those whose common-scale grid exceeds 20,000.
- **Pending proposition** (finite, not kernel-checked). No primitive shape has three distinct admissible bases, from rows with `z ≤ 4000`, whose denominators lie in one cube class. This excludes every nine-cube grid whose three rows, each divided by its own gcd, have entries ≤ 4000, whatever their relative scales.

**Kernel-checked coverage on a twisted cubic** ([WitnessTwistedCubic.lean](../lean/WitnessTwistedCubic.lean), [check log](../evidence/witness_twisted_cubic_lean.log); 14 theorems, 72 s).

- **The family.** `line_zero` and `family_T13`: over `L = 0` the lowest-genus positive lattice family is an eight-cube grid at every rational `s ≠ 0`. Its row is `M₀ + M₁`, a polynomial section; its column is `M₀' − M₁'`.
  - `ninth_T13` gives its ninth value as `GT s / (2s)³`.
  - `GT_hom` gives the integer form of degree 15.
- **The exceptions.** `degenerate_T13`: `s = −1` is a cube point with repeated cells (`c0 = vX/s`, `b0 = vY/s`, ninth value `(−1/2)³`). `s = 0` is the pole of the column.
- **The bounded exclusion.** `box_T13`: for no other `s` with numerator and denominator at most 40 is the ninth value a rational cube. That is 1,957 points, decided by kernel reflection (`checkBoxT_40`) with certificates modulo primes `p ≡ 1 (mod 3)`.
- **Open, stated exactly:** `FamilyT13OpenGoal`.

**Remaining candidates.**

- No nondegenerate survivor anywhere in this round.
- **Unsieved:** the 162 twisted-cubic rectangles above, which are not candidates, just not yet searched.
- **Open lines:** none for the rank (all 85 lines certified, §16).
- **Open goals:** `FiberOpenGoal`, `FamilyR1OpenGoal`, `FamilyT13OpenGoal` and the row-class statement beyond `z ≤ 4000`.

## 17. Fixed common sums in the original square: integral crossing completions (round 11)

**The method** (`witness_fixed_sum.py`; [WitnessFixedSum.lean](../lean/WitnessFixedSum.lean), [check log](../evidence/witness_fixed_sum_lean.log)).

- **Crossing identity** (`square_iff`, any commutative ring). Write the square in cube values as `[C U V; W F G; Z H K]`. Its six line sums all equal `S` exactly when
  - `U + V = W + Z`, so the corner's row and column partners form a taxicab equality, the *crossing*;
  - `G − H = U − W` and `F − K = V − W`;
  - `C = F + G − Z` and `S = C + U + V`.
- **Integral completion.** For a fixed crossing `u³ + v³ = w³ + z³`, every integral square is a pair of positive solutions of `g³ − h³ = u³ − w³` and `f³ − k³ = v³ − w³`, with corner `C = f³ + g³ − z³`.
  - Each difference `d` has finitely many representations. `a = g − h` is a divisor of `|d|` with `a³ < |d|`, and `12|d|/a − 3a² = (6h + 3a)²` (`diff_cube_divisor`).
  - So factoring the two differences lists all integral completions, with the corner and the other four cells unbounded.
  - The eight symmetries that fix the corner act transitively on the eight placements of one taxicab equality. So one placement per equality covers every square that has the equality as the crossing at some cell.
- **Overlap.** The crossing is the rectangle of §1 in the original-square coordinates (the README's index map sends it to an additive-grid rectangle). §1 searched rational completions in canonical-height boxes; this is the complete integral completion.
- **Literature.** Squares with all roots below `10⁶` are excluded by Morgenstern 2013 (not reproduced here).
- **Controls** (`--controls`, all passed):
  - difference and sum representations against brute force, and Ta(3);
  - exactly 4,017 primitive taxicab equalities with roots ≤ 4,000, as in §1;
  - the crossing 1729 has only its four degenerate completions;
  - the round-7 eight-cube grid is recovered in original-square coordinates (corner `1844553808`, `S = 2052433720`);
  - the per-S enumeration against brute force, and on that `S`.

**Coverage 1: every taxicab equality with roots ≤ 100,000** ([output](../evidence/witness_fixed_sum.crossings_100000.jsonl); 126 resumable bands, 22 minutes at nice 19).

- **Enumerated:** all 5,000,050,000 pairs `u ≤ v ≤ 100,000`, giving 898,947 taxicab equalities (238,300 primitive). Sums have at most 4 representations, and a difference has at most 6.
- **Completions:** 3,990,096 degenerate (a repeated cell), 503 with corner ≤ 0, **7,982 eight-cube squares** (841 primitive), and **0 witnesses**.
- **Size:** the eight-cube squares reach roots up to 7,215,832 and `S` up to `3.76 · 10²⁰`; 153 have `S ≥ 10¹⁸` (34 primitive).
- **Pending proposition** (computational, not kernel-checked). No integral 3 × 3 semi-magic square of nine distinct positive cubes has a cell whose two row partners and two column partners all have roots ≤ 100,000. Its other five cells are unbounded (in fact at most about `B^1.5`).
  - This reaches squares well beyond the literature box: a square with one small crossing can have roots in the millions.

**Coverage 2: fresh high-multiplicity sums** ([output](../evidence/witness_fixed_sum.fresh.jsonl)).

- **Seeds:** all 600 sums of two cubes with at least three representations and roots ≤ 20,000 (599 with three, Ta(4) with four; Ta(3) is among them), plus Ta(5) and Ta(6). The factoring enumerator gives Ta(5) and Ta(6) exactly 5 and 6 representations, with roots up to `2.9 · 10⁷`.
- **Multiples:** `N = λ³T` for every `λ ≤ 1000`, kept when `N` has a representation not divisible by `λ` (always for `λ = 1`).
  - 13,732 such `N` (up to 7 representations each) give 81,571 crossings.
  - These include all 10 crossings of Ta(5) and all 15 of Ta(6).
- **Completions:** 370,826 degenerate, 1 with corner ≤ 0, **1,132 eight-cube squares** (1,093 with `S ≥ 10¹⁸`, up to `2.5 · 10²⁵`, roots up to `2.9 · 10⁸`), and **0 witnesses**.
- **Pending proposition** (computational). None of these 81,571 crossings occurs in an integral square of nine distinct positive cubes.

**Kernel-checked** (`WitnessFixedSum.lean` as of round 11; §18 lists the additions, 33 theorems in all, standard axioms only).

- **General results.** `square_iff` and `diff_cube_divisor`, plus `diff_mem`: the certificate check `checkDiff` (decided by the kernel) lists every positive solution of `g³ = h³ + n`. It needs, for each divisor `a ≤ A` of `n`, only the floor root of `3h² + 3ah + a² = n/a` and two inequalities.
- **`no_square_74_592`.** No square of nine distinct positive integer cubes, of any size, has the crossing `333³ + 555³ = 74³ + 592³` at a cell. The proof checks three solutions per difference: eight completions repeat a cell, and the ninth has corner `1844553808 ≡ 6 (mod 13)`.
- **`fresh_eight_cube` and `no_square_16904`.** A fresh instance from the box, beyond the literature box: the eight-cube square `[[C, 24273, 31727], [16904, 1001970, 24550], [34596, 17463, 1001961]]`.
  - It has `S = 1005941276928879264 ≥ 10¹⁸` and corner `C = 1005895039320007264 ≡ 47 (mod 61)`, which is not a cube.
  - Every integral square with its crossing `24273³ + 31727³ = 16904³ + 34596³` is excluded. The kernel loops run over all `a ≤ 21157` and `a ≤ 30039`.

**Eight-cube examples and the claims they test** ([output](../evidence/witness_fixed_sum.eight_cube.jsonl): the 845 primitive ones, each with its `S`, its corner and the first prime `p ≡ 1 (mod 3)` at which the corner is not a cube).

- **C2, small-prime local obstruction:** "the corner of every integral eight-cube square fails a cube test modulo some prime `p ≡ 1 (mod 3)` below 100". **Refuted** by three primitive examples whose first failing prime is 103, 127 and 139. For example, `[[C, 512, 34336], [12720, 33783, 5328], [33744, 13024, 5111]]` has corner `284626012455`, a cube residue modulo every prime `p ≡ 1 (mod 3)` below 139. Sieves of this project use primes above 1,000, so they are not affected.
- **C3, per-S closure:** "for the sum `S` of an eight-cube square, the complete set of triples `x³ + y³ + z³ = S` contains no 3 × 3 square". Tested by complete per-S enumeration on the 34 primitive sums `S ≥ 10¹⁸` of the box: all 34 complete, `S` from `1.006 · 10¹⁸` to `4.95 · 10¹⁹`, 43,626,013 values of `x` in 106 resumable chunks ([output](../evidence/witness_fixed_sum.per_s.jsonl)).
  - Each `S` has 4 to 16 triples, and **no 3 × 3 square** occurs.
  - In every case exactly four roots lie in two triples, the cells `F, G, H, K` of the eight-cube square, and no root lies in three. So the representation sets are as sparse as an eight-cube square allows; a full square would need nine roots of degree 2.
  - **Pending proposition** (computational). No square of nine distinct positive cubes has one of these 34 sums as its common sum.

**Next experiment.** Port the band enumerator to C and extend the crossing box to roots ≤ `10⁶`: about `5 · 10¹¹` pairs in resumable bands, an estimated 5–7 hours of one worker. It would cover every square with one crossing inside the literature's root range, while its other five cells reach about `10⁹`. Second, seed the `λ³T` multiples with all sums of the `10⁵` box that have three or more representations, instead of the 600 seeds below 20,000. On the per-S side, the sample shows that random selected sums are hopeless: the representation sets never go beyond the eight-cube square's four forced incidences.

## 18. Round 12: placements in Lean, the C2 certificate, and fresh λ³T crossings from the census seeds

**The placement step, kernel-checked** ([WitnessFixedSum.lean](../lean/WitnessFixedSum.lean) §6, [check log](../evidence/witness_fixed_sum_lean.log)). The predicate `IsCubeSquare c u v w f g z h k` (nine distinct positive roots, six equal line sums of cubes) states one placement of a square with corner `c`.

- **Symmetries.** `isCubeSquare_swap_cols`, `isCubeSquare_swap_rows` and `isCubeSquare_transpose` are the symmetries that fix the corner.
- **`recorded_order`.** They move any placement to the order `witness_fixed_sum.py` records: `u < v`, `w < z` and `u < w`, with the row pair being the representation with the smaller root. The two pairs are kept.
- **`official_cells`.** It starts from the official statement's hypotheses (`m.Injective2`, cube entries, equal row and column sums). For every cell `(i, j)` the roots give a placement whose row pair is the cell's row partners and whose column pair is its column partners.
- **`official_recorded`, `official_to_recorded`.** So every cell of an official square occurs in recorded order. The latter is stated against `type_of% @MagicSquares.exists_semi_magic_square_cubes` itself.
- **`to_placement`.** Any placement reaches any other placement of the same two pairs.
- **Exclusions for official squares.** `official_no_74_592`, `official_no_16904` and `official_no_2233`: no official square has these crossings at any cell, in either role or order. The corner and the other four cells are unbounded.

**Conjecture C2, kernel-checked counterexample** (`c2_square`, `c2_residues`, `c2_not_cube`).

- **The square.** `[[C, 512, 34336], [12720, 33783, 5328], [33744, 13024, 5111]]` with `C = 284626012455` and `S = 40765561555239`.
- **Residues.** The corner is a cube residue modulo every prime below 139: all 33 of them, decided with `Nat.Prime` in the kernel. In particular this holds for every prime `p ≡ 1 (mod 3)` below 100.
- **Failure.** It is not a cube residue modulo 139 (residue 49), so it is not a cube.

**Seeds** ([output](../evidence/witness_fixed_sum.seeds_100000.jsonl)). All sums of two cubes with at least three representations and roots ≤ 100,000, re-extracted from the census bands.

- 3,870 sums: 3,843 with three representations and 27 with four.
- 600 have roots ≤ 20,000, exactly round 11's seeds. The other 3,270 are fresh.

**Fresh λ³T crossings** (`--fresh2`; [output](../evidence/witness_fixed_sum.fresh2.jsonl); 39 resumable blocks of 100 seeds, about 45 minutes at nice 19).

- **Scope.** Every seed `T` and every `2 ≤ λ ≤ 1000`: 3,866,130 numbers `N = λ³T`, the 4-representation seeds first.
- **Deduplicated against round 11.**
  - 1,326,617 numbers were skipped. Their `N` is `μ³` times a round-11 seed with `μ ≤ 1000`, tested through each seed's primitive normalization.
  - 29,946 repeated `N` were skipped.
  - 15 crossings were skipped because all four of their roots are ≤ 100,000 (census).
  - 82,038 pairs of two homothetic representations were counted and skipped; these are `λ` times a crossing of `T`.
- **Used:** 27,191 numbers `N` that have a representation not divisible by `λ` (up to 6 representations), giving **82,960 crossings** completed over the integers with the other five cells unbounded.
- **Result:** 357,010 degenerate completions, 1 with corner ≤ 0, 307 eight-cube squares (14 primitive forms, **5 new** against round 11), and **0 witnesses**. Roots reach 6.3 · 10⁹.
- **The five new primitive eight-cube squares** have `S` from 1.36 · 10²⁰ to 3.12 · 10²⁸ and roots up to 3.1 · 10⁹. Each is kernel-checked (`round12_example_1` to `_5`: equal sums, distinct positive roots, corner not a cube modulo 67, 73, 31, 31 and 79). They are appended to [the example file](../evidence/witness_fixed_sum.eight_cube.jsonl).
- **A crossing beyond the census box, kernel-checked** (`no_square_2233`, `official_no_2233`). The crossing is `70238³ + 86884³ = 2233³ + 100079³`, with largest root 100079.
  - Each difference has only its two trivial representations; the kernel checks every divisor up to 70,237 and 86,883.
  - All four integral completions repeat a cell, so no square of any size has this crossing at a cell. In this round's range, every crossing with largest root ≤ 125,000 has only trivial completions.
- **The crossing of `round12_example_1`**, `420280³ + 1327200³ = 74655³ + 1341025³`.
  - Its 12 integral completions are 10 degenerate and 2 eight-cube squares, whose corners are not cubes modulo 67. The difference `420280³ − 74655³` has a fourth representation, `456225³ − 276500³`.
  - The scan over all divisors up to 1,327,121 did not finish in the kernel in round 12. The factorization certificate of round 13 proves the exclusion (`no_square_74655`, §19).

**Pending list** (computational; none of this is kernel-certified, and none of it counts as proved).

1. **Census completeness (§17).** Every taxicab equality with all four roots ≤ 100,000 is among the 898,947 found by the numpy band sort, which covers all 5,000,050,000 pairs `u ≤ v ≤ 100,000`.
2. **Census completions (§17).** For each of the 898,947 crossings, the PARI factorizations of the two differences, and so the lists of integral completions, are complete. The criterion itself is proved (`diff_cube_divisor`, `diff_mem`).
   - Items 1 and 2 together would give: no official square has a cell whose four partners all have roots ≤ 100,000. The reduction to the recorded order is proved (`official_recorded`); the census is not. Kernel-certified differences: `check1`–`check6`, for the crossings of `no_square_74_592`, `no_square_16904` and `no_square_2233`.
3. **Fresh crossings.** The round-11 run (81,571 crossings) and the round-12 run (82,960 crossings): representations of `λ³T` (PARI factorization) and their completions.
4. **Seed extraction.** The 3,870 seeds are all sums with at least three representations and roots ≤ 100,000.
5. **Per-S enumerations (§17).** The 34 sums have exactly the listed triples (PARI factorization of `S − x³` for every `x`).
6. **Deduplication bookkeeping** against round 11.
7. **The crossing of `round12_example_1`** — resolved in round 13: kernel-checked by `no_square_74655` (§19).

## 19. Round 13: the crossing block (10⁵, 10⁶], and factorization certificates

All heavy work of this round ran in the original environment in the shared slot (`bin/slot`, portions of 100 s, the lock released between portions); nothing heavy ran on local machine.

**Factorization certificates, kernel-checked** ([WitnessFixedSumFactor.lean](../lean/WitnessFixedSumFactor.lean), [check log](../evidence/witness_fixed_sum_factor_lean.log); it imports `WitnessFixedSum`; built by `bin/build-module` against the pinned formal-conjectures `9097e2f`, Lean 4.33.1; 123 theorems, 60 s, standard axioms only).

- **Why.** `diff_mem` scans every `a ≤ A`. For the round-12 crossing with `A = 1,327,121` the kernel did not finish in 20 minutes.
- **`powMod_eq`.** Binary exponentiation `powMod b e m = b ^ e % m` for `e < 2⁶⁴`, evaluated by the kernel.
- **`prattStep_prime`, `prattChain_prime`, `chain_primes`.** Lucas–Pratt chains through Mathlib's `lucas_primality`. Each step `(q, a, F)` checks `q − 1 = ∏ p^e` over `F`, every `p` certified earlier in the chain (or `2`), `a^(q−1) ≡ 1` and `a^((q−1)/p) ≢ 1 (mod q)`.
- **`mem_divs`.** Every divisor of `∏ p^e` (all `p` prime) lies in `divs F`, the list of all `∏ p^j` with `j ≤ e`.
- **`diff_mem_fact`.** The factorization form of `diff_mem`: `checkList` walks `divs F` with the floor roots in the same order, so the kernel cost is the number of divisors.
- **Regression: `no_square_74655`, `official_no_74655`.** The crossing `420280³ + 1327200³ = 74655³ + 1341025³` of `round12_example_1` is excluded at every cell of every square, official or not. Its differences have 560 and 2,048 divisors (primes up to 733, an 11-step chain). 10 of its 12 integral completions repeat a cell; the other two have corners `≡ 50` and `≡ 44 (mod 67)`, which are not cubes. **Pending item 7 of §18 is now proved.**
- **`no_square_14661`, `official_no_14661`.** The first-band crossing `59141³ + 92914³ = 14661³ + 100194³`, with prime factors `248707` and `50326033` (a 17-step chain). All four completions repeat a cell.
- **`no_square_211792`, `official_no_211792`.** The block crossing `491383³ + 512945³ = 211792³ + 624974³` (largest root 624974), with prime factors `3118519` and `372859687` (a 23-step chain). All four completions repeat a cell.
- **Bulk eight-cube check: `eightOK_sound`, `eightOK_all`.** One `decide +kernel` over a list of records `(a, b, d, e, f, g, h, i, p)` proves, for every record, `EightCubeSquare`: eight distinct positive roots, a positive corner `C = d³ + e³ + f³ − a³ − b³` that is not a cube (no cube residue modulo `p`), and all six line sums equal. `known_eight_cube_squares` checks eight known squares; `round13_forms_0_squares` … `round13_forms_34_squares` check all 3,465 new primitive eight-cube squares of the block (35 lists of at most 100).

**The block** (`witness_fixed_sum_band.c` and `witness_fixed_sum.py --band-complete`; driver `witness_fixed_sum_r13_loop.sh`, 08:08–10:05 on 2026-12-01 after a first 900 s portion; the band file, 777 MB, sha256 `169897a7…`, stays in the remote `src/`).

- **Scope.** Every taxicab equality `u³ + v³ = w³ + z³` with all four roots ≤ 10⁶ and largest root > 10⁵, so disjoint from the census of §17. The sums run in increasing bands from `10¹⁵` to `2 · 10¹⁸`. Each crossing is completed over the integers, with the corner and the other four cells unbounded, so this reaches squares far outside the literature's box (all roots below `10⁶`).
- **Enumeration.** For every `u` a pointer to its next `v`; per band, the packed keys `((S − L) << 20) | u` are radix-sorted on the sum bits. 495,583,914,302 pairs: exactly `500,000,500,000 − 4,416,585,698`, the pairs `u ≤ v ≤ 10⁶` with `S > 10¹⁵`, checked against an independent count (`pairs_below`). 16,013,995 sums have two or more such representations, with at most 5 representations each. C time 3,453 s.
- **Completion.** PARI factors each difference as `(x − y)(x² + xy + y²)`. The divisor test is `diff_reps` in Python for the first bands, then the same test in C (`witness_fixed_sum_reps.c`, through ctypes). The two agree on 46,064 test differences, 571 of them with a third representation.
- **Controls.**
  - The C enumerator reproduces the numpy census of §17 exactly: 5,000,050,000 pairs and 898,947 equalities for roots ≤ 10⁵ (30 s).
  - At 4,000 it gives 11,761 equalities, 4,017 of them primitive, as in §1.
  - `--controls` passes with both divisor paths.
  - For every band, the number of equalities completed equals the C count.
- **No replay of rounds 11 and 12.** `prior_coverage` replays their rules exactly. Skipped: 2,200 crossings of round 11 (`λ³T` with a non-homothetic representation, `λ ≤ 1000`, Ta(5) itself) and 126 of round 12 (crossings with a non-`λ`-divisible representation of a processed `N`).
- **Results.** 16,103,184 equalities. Of these, 16,100,858 crossings were completed (3,651,396 primitive; a difference has at most 8 representations): 69,661,864 completions repeat a cell, 5,577 have corner ≤ 0, **83,676 are eight-cube squares** (roots up to 5.1 · 10⁸, `S` up to 1.36 · 10²⁶, 55,406 with `S ≥ 10¹⁸`), and **0 are witnesses**. The eight-cube squares have 4,306 primitive forms, 3,465 of them new against the 850 of §17–§18. All 3,465 are kernel-checked in bulk and appended to [the example file](../evidence/witness_fixed_sum.eight_cube.jsonl) ([forms](../evidence/witness_fixed_sum.band_1e5_1e6.forms.jsonl), [summary](../evidence/witness_fixed_sum.band_1e5_1e6.summary.jsonl), [per-band records](../evidence/witness_fixed_sum.band_1e5_1e6.jsonl.gz)).
- **C2, on primitive forms.** Scaling a square by `g` makes its corner divisible by `g³` and removes every cube obstruction at the primes of `g`. So C2-type records mean something only for primitive forms. The block contains, for example, the scale-31 square `[[C, 47182, 183024], [114948, 447516, 39153], [167710, 113801, 439704]]`, whose corner first fails at 151; its primitive form fails earlier. Results on the primitive forms:
  - First non-cube prime of the primitive corner, over the 4,306 forms: 7 (360), 13 (657), 19 (773), 31 (872), 37 (542), 43 (456), 61 (291), 67 (179), 73 (94), 79 (49), 97 (16), 103 (7), 109 (6), 127 (1), 139 (2), **193 (1)**.
  - **New record, kernel-checked: C2 fails up to 193** (`round13_c2_record`, `round13_c2_record_residues`). The primitive square `[[C, 94581, 848160], [277140, 3889260, 5300], [838581, 273419, 3876240]]` has `C = 58240576944847299059` and `S = 58851568452434120000`. Its corner is a cube residue modulo all 43 primes below 193, and not modulo 193 (residue 103). Its crossing `277140³ + 838581³ = 94581³ + 848160³` is excluded in all sizes (`no_square_94581`): of its 9 completions, 8 repeat a cell and the ninth is this square; the differences have 256 and 7,168 divisors.
  - **A second primitive counterexample to C2**, kernel-checked (`round13_c2_second`, `round13_c2_second_residues`): `[[C, 165699, 241812], [202203, 180413, 921216], [218430, 922674, 3266]]`, `C = 777230326902203693`, `S = 795919268483330120`. The corner is a cube residue modulo every prime below 139 and not modulo 139, like the §18 square. Its crossing `202203³ + 218430³ = 165699³ + 241812³` is excluded in all sizes (`no_square_165699`: 9 completions, 8 repeat a cell, the ninth is this square).
- **Local bias of the corners** (computational observation). The corners of eight-cube squares are cube residues far more often than random integers of the same size. On the 3,465 new primitive forms:

  | `p` | corner a cube residue | random integers | `C + 1` (control) |
  |---|---|---|---|
  | 7 | 92% | 43% | 49% |
  | 13 | 84% | 39% | 29% |
  | 19 | 77% | 37% | 50% |
  | 43 | 60% | 35% | 33% |

  The common sum `S` shows the same bias. The cube-free part of the corner is not small, so this is not "a cube times a small number". It fits the square's constraints modulo `p`: there `C = F + G − Z` with eight cube cells, and the cubes form a subgroup of index 3, so the corner concentrates in the cube classes. So small-prime obstructions are weak for these near-misses.
- **Heuristic yield.** A corner `C` is a cube with probability about `C^(−2/3)/3` times the local factor above, about `2 · 10³` from the primes below 200. Summed over the block's eight-cube squares, this gives about 5 · 10⁻⁴ (2.4 · 10⁻⁷ before the local factor) expected witnesses. Extending this blind search by another factor of two in the roots would add only about as much again.

**Pending list, continued** (computational; none of this is kernel-certified, and none of it counts as proved).

8. **Block enumeration.** Every sum `S` with `10¹⁵ < S ≤ 2 · 10¹⁸` and two or more representations with all roots ≤ 10⁶, one of them with a root > 10⁵, is in `witness_fixed_sum.band_1e5_1e6.txt`: the C band enumerator, checked against the census.
9. **Block completions.** For each of its 16,100,858 crossings, the PARI factorizations of the two differences, and so the lists of integral completions, are complete. The criterion itself is proved (`diff_cube_divisor`, `diff_mem_fact`). Kernel-certified crossings: `no_square_74655`, `no_square_14661`, `no_square_211792`, `no_square_165699` and `no_square_94581`.
10. **Deduplication against rounds 11 and 12** (`prior_coverage`), as items 3 and 6.
- Items 8–10 together with 1–3 would give: no official square has a cell whose four partners all have roots ≤ 10⁶. The reduction to the recorded order is proved (`official_recorded`).

**Next experiment.** Stop the blind extension. At the heuristic yield above, a 2·10⁶ box (about 4 slot-hours, with a 21-bit key packing) would add an expected yield of the same order, below 10⁻³ witnesses. Two better uses of the same tools:
- **Sort the 4,315 primitive eight-cube forms of the example file (§17–§19) into parametric families.** For instance, group them by the crossing's position on Euler's parametrization and fit the low-degree families. Then, for each new family, compute the genus of `C(t) = c³`, as in §8 and §14. The local bias says that many corners come from structured families. A family whose corner-cube curve has genus ≤ 1 would be the first real lead.
- **Use the factorization certificates to certify complete lists**, for example every crossing of the 10⁵ census that has a non-degenerate completion. That would turn part of pending items 2 and 9 into kernel facts.

## Reproduce

See the [Lean replay instructions](../LEAN.md).

Outputs: [witness_search_rectangle_product.r4000.jsonl](../evidence/witness_search_rectangle_product.r4000.jsonl), [witness_search_rectangle_product.seeds.jsonl](../evidence/witness_search_rectangle_product.seeds.jsonl) (one record per rectangle: ranks, height bounds, point counts, survivors, timing), [witness_search_parametric.log](../evidence/witness_search_parametric.log), and [witness_search_parametric_curves.d2.jsonl](../evidence/witness_search_parametric_curves.d2.jsonl) / [.d3.jsonl](../evidence/witness_search_parametric_curves.d3.jsonl) (one record per curve: counts, branch histogram, lowest-genus positive pairs, every cube hit with its exact cells).
