# Simultaneous arithmetic of the two gap directions

Use the [additive grid](README.md#equivalent-search-for-three-translated-triples) `r_ij³ = A_i + B_j` with positive integer roots, both offset lists increasing, so roots increase along every row and column. A row gap is `H = B_l − B_j`, a column gap is `V = A_k − A_i`.

**Outcome.** No nonexistence proof. The transposed lift adds no descent condition of its own (§1), and the modular data of the two axes are not linked by any identity (§2). The one new constraint is a phase pigeonhole across the three rows sharing a gap (§3). It bounds every prime factor of every gap by `3δ²`, where `δ` is the largest root spread within one line. It constrains flat grids only. A balanced grid, with spreads comparable to the roots, passes it.

## 1. The transposed lift is automatic

For a row `(x_i, y_i, z_i)` with gaps `p = B_1 − B_0`, `q = B_2 − B_0`, the point `P_i = (x_i³, x_i y_i z_i)` lies on `E_B: w³ = u(u+p)(u+q)`. The columns give `Q_j` on `E_A: w³ = u(u+p')(u+q')` with `p' = A_1 − A_0`, `q' = A_2 − A_0`. Two facts fix the interaction.

- The `u`-coordinates are cross-translates. The `P_i` have `u = r_00³ + {0, p', q'}`, and the `Q_j` have `u = r_00³ + {0, p, q}`.
- Any three rational points of `C10_{p,q}: y³ − x³ = p, z³ − x³ = q` form a grid. Their columns lie on `C10_{p',q'}` because `y_k³ − y_i³ = z_k³ − z_i³ = x_k³ − x_i³`. The lift of `Q_j` is the `j`-th column of the row lifts.

So the set of grids with fixed row gaps is `C10_{p,q}(Q)³` minus coincidences. Every column-side Selmer, descent or lifting condition is a function of the three row points and adds nothing.

On the row side, `C10 → E_B` has degree 9 and factors as `C10 → D_B → E_B`. Here `D_B: (q−p)X³ − qY³ + pZ³ = 0` contains `(1:1:1)`, and `D_B → E_B` is an unramified 3-isogeny. Take the rational point at infinity of `E_B` as origin. Then every row point lies in the image of `D_B(Q)` under this isogeny, which is a single descent class shared by all rows. The remaining condition is that the scale `(Y³ − X³)/p` be a rational cube. It defines a `μ_3`-cover ramified over the nine points of `D_B` above the three points at infinity of `E_B`. That cover is not the Kummer condition of any isogeny, so no Selmer group of `E_B` sees it. It survives only through the factors of `J(C10)`. Those factors have rank at least their dimension for the source gaps ([elliptic-chabauty.md](elliptic-chabauty.md)).

## 2. Modular and Frey data

The unramified degree-3 map `D_B → E_B` makes `E_B` isogenous to the Jacobian of the diagonal cubic `D_B`. That Jacobian is the classical `X³ + Y³ = Δ_B Z³`, which is `y² = x³ − 432Δ_B²`, with `Δ_B = pq(q−p)`. It is 3-isogenous to `y² = x³ + 16Δ_B²`. `simultaneous_arithmetic_twist.py` confirms that point counts of `E_B` match both models at every split prime below 128 of good reduction, for three gap pairs including the source pair. Thus the two axes carry cubic twists of one CM curve by `Δ_B` and by `Δ_A`.

- Each twist has the rational 3-torsion point `(0, 4Δ)`. Its mod-3 representation has semisimplification `1 ⊕ χ_3` for every gap tuple, so no mod-3 level lowering distinguishes grids.
- The mod-2 field is `Q(ζ, ∛(4Δ))`. On a fixed fibre `C10_{p,q}³`, the function `Δ_A = ∏(x_k³ − x_i³)` vanishes to order one along `x_i = x_k`. It is therefore not a constant times a cube, and no identity on the solution variety ties the cube classes of `Δ_A` and `Δ_B`.
- The ternary Frey curves of the rows, `Y² = X(X − (q−p)x³)(X + pz³)`, have exponent 3. Even where mod-3 level lowering applies, the target level is supported on the primes of `Δ_B`, and for gaps above `10^10` the newform spaces there are large. No contradiction mechanism is available at this exponent.

A shared modular invariant would need a relation between the two twists, and none exists.

## 3. A phase pigeonhole across three rows

**Lemma.** Let `(x_i, y_i)`, `i = 0,1,2`, be positive integers with `y_i³ − x_i³ = H` and `x_0 < x_1 < x_2`. Put `d_i = y_i − x_i`. For `i < k` put

```
e0 = x_k − x_i,   e1 = y_k − y_i,   m_ik = e0 − e1 = d_i − d_k,
M_ik = x_i y_k − x_k y_i,   Q_ik = e0² + e0 e1 + e1².
```

Let `p ≠ 3` be a prime with `p ∤ x_0 x_1 x_2` and `e = v_p(H) ≥ 1`.

1. Each row has a unique phase `ω_i ∈ μ_3(Z_p)` with `y_i ≡ ω_i x_i (mod p^e)`. If `p ≡ 2 (mod 3)`, every phase is 1.
2. The conditions `p | M_ik`, `ω_i = ω_k` and `p^e | M_ik` are equivalent. When they hold, `p^e | m_ik` if the phase is 1, and `p^e | Q_ik` otherwise.
3. `p^e` divides one of `d_0, d_1, d_2, Q_01, Q_02, Q_12`.

Moreover, `0 < d_i < H^(1/3)` and `0 < Q_ik < 3 e0² < 3 (x_k³ − x_i³)^(2/3)`.

*Proof.* In `Z_p`, `y³ − x³` is the product of `y − ωx` over the cube roots of unity `ω`. For `p ≡ 2 mod 3`, `x² + xy + y²` is a norm from the unramified quadratic extension. It is a unit unless `p | x, y`, so `p^e | y − x`. For `p ≡ 1 mod 3`, the three factors lie in `Z_p`. Their pairwise differences `(ω − ω')x` are units, so exactly one factor carries the full valuation `e`. This proves (1).

Modulo `p^e`, `M_ik ≡ x_i x_k (ω_k − ω_i)`. The difference `ω_k − ω_i` is zero or a unit, since `p ≠ 3`. Equal phases give `e1 ≡ ω e0`. Phase 1 then gives `p^e | e0 − e1`, and otherwise `Q_ik = (e1 − ω e0)(e1 − ω² e0) ≡ 0`. This proves (2).

If the three phases are distinct, `p ≡ 1 mod 3` and one phase is 1, so `p^e | d_i`. Otherwise two rows share a phase, and (2) applies. This proves (3).

For the bounds, `(y − x)³ < y³ − x³` when `x > 0`. The increments `d_i` strictly decrease, so `0 < e1 < e0`. Finally `e0³ < x_k³ − x_i³`. ∎

In Eisenstein terms, put `α_i = y_i − ζx_i`. A shared phase at `π | p` means `π^e | α_i, α_k`. Hence `π^e` divides `α_k − α_i = e1 − ζ e0`, which is built from the *column* increments. This is the step where the two axes interact. Every one-gap factorization `H = d_i N(α_i)` is used together with the transposed differences.

### Consequences for a grid

Apply the lemma to a row gap `H = B_l − B_j`, using the column-`j` and column-`l` roots of the three rows. Then `x_k³ − x_i³ = A_k − A_i`. Call a prime *good* for `H` if it is not 3 and divides none of `r_0j, r_1j, r_2j`. Let `H_good` be the good part of `H`. Transposition gives the same statements for column gaps.

- **Sinks.** `H_good` divides `lcm(d_0, d_1, d_2, Q_01, Q_02, Q_12)`. The same holds with the minors `M_ik` in place of `Q_ik`. The minors are the 2×2 minors of the root matrix, and so the entries of its adjugate. A single minor is the sink for the shared-phase primes of its row gap and its column gap at once.
- **Spread smoothness.** Increments decrease down columns and across rows. So the largest row spread is `δ_r = r_02 − r_00`, and the largest column spread is `δ_c = r_20 − r_00`. A prime `p ≠ 3` dividing a root of column `j` also divides the matching root of column `l`, hence divides some `d_i ≤ δ_r`. Therefore **every prime factor of a row gap is below `max(δ_r + 1, 3δ_c²)`**, and every prime factor of a column gap is below `max(δ_c + 1, 3δ_r²)`. Moreover `H_good < 27 δ_r³ δ_c⁶`.
- **Largest gap.** Let `G` be the largest of the six gaps. A row gap never equals a column gap, since equality would give two equal cubes in one rectangle. Hence the column spreads satisfy `δ_c³ < A_2 − A_0 < G` when `G` is a row gap, and symmetrically for a column gap. **Every good prime power dividing `G` is less than `3 G^(2/3)`, and every other prime factor `p ≠ 3` is less than `G^(1/3)`.** In particular, `G = k P` with `P` the full power of a good prime and `k ≤ G^(1/3)/3` is impossible. For good primes this is a quantitative form, for the largest gap, of the [two-prime-divisor result](prime_power_gaps_exclusion.md).
- **Inert part.** If `p ≡ 2 mod 3` is good for `H`, all phases are 1. The inert good part `H_inert` then divides every `d_i` and the mixed differences `m_01, m_12`, so `2 H_inert ≤ m_02 < min(H, A_2 − A_0)^(1/3)`. This also follows from identity (1) of [global_descent_mixed_differences.md](global_descent_mixed_differences.md). It extends that note's estimate (4) from primes of the common gcd of all gaps to primes of a single gap.

**Source example.** The source rows `(72,115), (165,178), (618,619)` share `H = 13·43·2053`, with `d = (43,13,1)`. Here 43 and 13 sit in `d_0` and `d_1`. The prime 2053 exceeds `H^(1/3)` and is absorbed by the first two rows: `M_01 = −3·2053`, `Q_01 = 9·2053`.

## 4. Verification

```
python3 -B simultaneous_arithmetic_phase.py      # -> simultaneous_arithmetic_phase.log
```

The script runs in about 4 seconds. It uses the gap enumeration of `minimum_gap.py` only as test data. It checks every one of the 7,539 gaps up to `10^12` with three positive pairs, which give 8,328 row triples. The checks are exact.

- Each good prime power, 30,735 in all, has a well-defined phase. A minor is divisible by `p` exactly when its two phases agree, and then by `p^e`.
- The lemma's sink holds in every case, along with the spread bound for all prime factors and the inert inequality.
- 776 prime powers exceed `H^(1/3)`. All are absorbed by `Q_ik` of a pair sharing a primitive phase.
- In 8,143 triples, `H_good` does not divide `lcm(d_0, d_1, d_2)`, so the minors carry real content.
- The sink is also checked, without factoring, for the source rows, the 28-digit elliptic seed (an 81-digit gap) and the `d = 7` example of [single_gap_limits.md](single_gap_limits.md).

## 5. What would still be needed

The lemma is consistent with every local construction. For example, the phases `ζ^(ij)` make the three row phases distinct, which forces only `p^e | d_0`. Its force is archimedean. It bites when the line spreads `δ_r, δ_c` are small compared with the gaps. A balanced grid, with spreads comparable to the roots, satisfies `3δ² > G^(2/3)` and passes.

Turning this into nonexistence would need one of two things:

- a lower bound on the good parts of the gaps in terms of the spreads, for which no global source is known;
- a Thue–Mahler classification of `x³ − y³` for all primes below `3δ²`, which is out of reach beyond the first six primes used in [smooth_gaps_exclusion.md](smooth_gaps_exclusion.md).

The concrete blocker for the requested routes is therefore §1 together with §2. The cube-scale condition lives only in the ramified `μ_3`-cover, and its Jacobian factors have rank at least their dimension.
