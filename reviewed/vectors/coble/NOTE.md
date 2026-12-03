# Semi-magic squares, the Segre cubic and the Igusa quartic

Working note, 2 December 2026. Status tags: **CHECKED** (exact computation in this folder),
**CLASSICAL** (standard algebraic geometry, cited from memory or search snippets; statements need
checking against the sources), **DERIVED** (hand derivation, not independently verified),
**CONJECTURAL**. Nothing is formalized.

## Setting

A 3×3 semi-magic square of nine distinct positive cubes is the same as an additive grid
`M[i][j] = P_i − Q_j = c_ij³` (i, j ∈ {0,1,2}); the semi-magic square is
`A[r][s] = M[(1+r+2s)%3][(r+s)%3]` (rows and columns of `A` are the six transversals of `M`),
magic sum `S = ΣP − ΣQ`. With `f = ∏(T−P_i)`, `g = ∏(T−Q_j)`, `h = g − f = S·T² − E2·T + E3`,
the grid discriminant is `D = Δ_h = E2² − 4·S·E3`. Earlier notes: `../GRID_MORDELL.md`,
`../foundations/REPORT.md`, `../kill/REPORT.md` (nine integral points `Z_ij` on `Y² = X³ + 16D`, six
on `Y² = X³ − 432D`).

## 1. Checked identities (`igusa_check.py`, `segre_check.py`)

1. **Jarlskog.** `B = A/S` has line sums 1. For any two rows (or columns) with
   `x, y, z = B[r][s]·B[r'][s]`, the Jarlskog invariant `J² = (4xy − (x+y−z)²)/4` satisfies
   `D = −4·S⁴·J²`. So `D < 0` iff `B` is unistochastic (the unitarity triangles, with sides
   `(c·c')^{3/2}/S`, close). Equivalent form: `D = (A00·A10 + A01·A11 − A02·A12)² − 4·A00·A10·A01·A11`.
2. **Six coordinates.** Put `y = (P_0+c, P_1+c, P_2+c, Q_0+c', Q_1+c', Q_2+c')` with
   `c = −(2ΣP − ΣQ)/3`, `c' = (ΣP − 2ΣQ)/3`, so `Σy = 0`. Then the ten sums `y_a+y_b+y_c` over the ten
   splits of `{1..6}` into two triples are `−S` (split P|Q) and `−M_ij` (mixed splits), and
   `D = σ_2(y)² − 4·σ_4(y)` exactly: **`D = 0` is the Igusa quartic** in its standard `S_6` form, and
   `S, M_ij` are its ten tropes. `S_6` acts by permuting the six `y_a`, mixing `P`s and `Q`s; in
   semi-magic coordinates a transposition of one `P` with one `Q` is the linear map
   `(S; A00; A01, A02, A10, A20; A11, A12, A21, A22) → (A00; S; −A01, −A02, −A10, −A20; A22, A21, A12, A11)`,
   which preserves `D`.
3. **Lift.** For any 3×3 matrix `V`, `A = V ∘ Cof(V)` (entrywise product with the cofactor matrix) is
   semi-magic with sum `det V`, and `D(A)` is a perfect square:
   `√D = V00·V11·C01·C10 − V01·V10·C00·C11`, the condition for the six points
   `e_1, e_2, e_3, v_1, v_2, v_3 ∈ P²` (columns of `[I | V]`) to lie on a conic. Cells are products of
   two complementary 3×3 brackets of these six points. Cauchy matrices (six points on a conic) give
   `D = 0`. For unitary `V` this is the unistochastic lift; in general it is the "combined matrix"
   `V ∘ V^{-T}`.
4. **Cubic surface.** For integer grids and primes `p ∤ 6·S·D·∏M_ij` the surface
   `Σ_y = { x ∈ P⁵ : Σx_a = 0, Σ y_a·x_a = 0, Σ x_a³ = 0 }` has `p² + (6 + (D/p))·p + 1` points over
   `F_p` (all tested cases). So `Σ_y` is a smooth cubic surface over `Q` whose 27 lines are defined
   over `Q(√D)`, with Frobenius acting by one reflection (15 lines rational, a double-six swapped).
   `Σ_y` is the hyperplane section `H_y` of the Segre cubic `{Σx = 0, Σx³ = 0}` (Cremona's hexahedral
   form); modulo `Σx = 0` the hyperplane is `Σ_i P_i·x_i + Σ_j (Q_j + S)·x_{3+j} = 0`.
5. `D` vanishes at the 15 special points (six permutation matrices and nine alternating 2×2 blocks);
   `D = −3` at the flat square (Fourier matrix, field `Q(√−3)`).

## 2. Classical context (to be verified against sources)

- The dual of the Segre cubic is the Igusa quartic; hyperplanes through its ten nodes are the ten
  tropes. The discriminant of the family of sections is `D · (S·∏M_ij)²` (degree 24).
- The double cover of `P⁴` branched along the Igusa quartic is Coble's fourfold, the moduli space of
  six ordered points in `P²`; the covering involution is association (Gale duality), with fixed locus
  "six points on a conic" (Dolgachev–Ortland; Hunt, *The geometry of some special arithmetic
  quotients*).
- Two uniformizations of that fourfold: (Gaussian) the type `I_{2,2}` domain via K3 double covers of
  `P²` branched along six lines, where ten theta constants have squares giving the map to `P⁴`
  (Matsumoto, Math. Ann. 295 (1993)); (Eisenstein) the complex 4-ball via cubic surfaces and the
  cyclic cubic threefold `w³ = F` (Allcock–Carlson–Toledo; Allcock–Freitag; Matsumoto–Terasoma),
  with arithmetic version by Achter (Trans. AMS 2014: smooth cubic surfaces embed in a unitary
  Shimura variety over `Z[ζ_3, 1/6]`).
- Local monodromy on `H³` of the cyclic cubic threefold around the nodal locus has order 6; around a
  trope in `P⁴` (discriminant vanishes to order 2) it has order 3.

## 3. Results of the two follow-up reports

Proofs are in `dictionary/REPORT.md` and `frey/REPORT.md` (written by sub-agents, not kernel-checked).

- **Correction to §1.1.** The unistochastic criterion for a nonnegative bistochastic matrix is
  `D ≤ 0`; the boundary `D = 0` is orthostochastic. For positive cube squares `D = 0` is excluded
  separately (Fermat, exponent 3).
- **Dictionary (proved there).** The discriminant of the family is `D·(S·∏M_ij)²`; `Q(√D)` is exactly
  the splitting field of the 27 lines; explicit inverse of the lift: with `ρ = (E2 + √D)/(2S)` a root
  of `h`, the matrix `V` is built from `P_i − ρ` and `ρ − Q_j`, the same elements as in the 3-descent
  on the grid Mordell curve. The Eckardt hyperplanes are `P_i = P_k`, `Q_j = Q_l`, `M_ij = S`.
- **Modular description (over `C`).** The grid variety `X` (a `(Z/3)⁸` Kummer cover of `P⁴` branched
  along nine tropes) is birational to the Baily–Borel compactification of the ball quotient for a
  congruence subgroup `Γ_X` of index `3⁸` in the hexahedral group, containing projective level 3. It
  has 621 cusps, keeps torsion (hexaflection at the conic, triflections at the omitted trope `S`), and
  every smooth resolution is simply connected, so its Albanese is trivial and no pencil with three
  multiple fibres exists.
- **No-go results.** No other double-six inherits the nine-cube condition; none of the 270 Cayley
  cross-ratios forces two cubes; `Br(Σ_y)/Br(Q) = 0`.
- **Frey object.** `T_y = {x_1³+…+x_7³ = 0, x_1+…+x_6 = 0, Σ y_a x_a = 0} ⊂ P⁶`, `A_y` its
  intermediate Jacobian (dimension 5, `Z[ω]`-action of signature (4,1)). For `p > 3`, `p ∤ D`: each
  vanishing trope `m` contributes 2 to the conductor exponent exactly when `3 ∤ v_p(m)`; so a
  nine-cube grid has good reduction away from `6·S·D`, also at primes dividing several cells. At
  `p | D` with all tropes units the exponent is 2 unless `6 | v_p(D)`. If `D` and a trope vanish
  together the reduction is toric of rank 2 (cusp). A test at `p = 19` on two eight-cube controls
  distinguishes the cube cell (good) from the non-cube cell (bad).
- **3-torsion field.** The earlier guess (quartet classes, `S`, `√D`) is false in both directions on
  the two full-grid controls; the correct description, after the fixed extension
  `Q(ω, ζ_9, ∛√−3)`, uses 15 bracket monomials (frey report §4).
- **Fixed-twist finiteness (two independent proofs).** For every class `d ∈ Q^×/Q^×6` only finitely
  many primitive positive cube squares have `D ∈ d·Q^×6`; no condition on `S`. Shapes `(a, b, c)` of a
  transversal with class `d` are the rational points with `a, b, c > 0` of the sextic surface
  `d·v⁶ = a⁶ + b⁶ + c⁶ − 2a³b³ − 2b³c³ − 2c³a³`. A class can carry four shapes (`d = 111524`).
- **Endgames.** Faltings–Shafarevich, Fontaine-type bounds, automorphy with level lowering,
  Lawrence–Venkatesh and the Dimitrov–Ramakrishnan theorem do not reach uniformity in `d` as they
  stand; the obstruction is the primes of `S` and `D`.
- **Novelty.** The geometry is classical (Coble, Elsenhans–Jahnel 2010 for these exact surfaces). No
  earlier link to semi-magic squares or unistochastic matrices was found in limited searches.

## 4. Controls

- 400 eight-cube grids: build as in `../classes.py` or `../kill/check.py` from
  `../../../evidence/seeds-20000.txt`
  (read-only).
- Real cubic field with all nine cells cubes: `P = (0, 1147627, 307173627)`,
  `Q = (−373248, −4492125, −236029032)`, missing cell `543202659`, field `Q(∛543202659)`.
- Full grid over `Q(ω)` and a sum-zero grid over `Q(√2)`: `../descent/controls.py`, `../rankone.py`.
- Any lemma that would also exclude the cubic-field control without using a property special to `Q`
  is wrong.
