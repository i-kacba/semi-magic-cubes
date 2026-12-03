# Uniformity in the twist data: what the dependence on (d, T) really is, and a second structure without D

> Use the referee’s all-slope proof of Lemma 3.3, the birational form of Proposition 3.1(2), and the revised reducible-algebra count. The monodromy result concerns geometric variations over the full complement. [Proof repairs and scope](../uniform-review/REVIEW.md)

3 December 2026. Status tags: **PROVEN** (proof written here, from cited published
theorems and results proven in sibling reports), **CHECKED** (exact or finite-field computation in this
folder), **LITERATURE**, **HEURISTIC**, **CONJECTURE**, **OPEN**. Nothing is formalized and nothing here
has been refereed.

Notation as in ideal/NOTE.md: additive grid `M_ij = P_i - Q_j = c_ij^3`,
`f = prod (T - P_i)`, `g = prod (T - Q_j)`, `h = g - f = S T^2 - E_2 T + E_3`, `D = E_2^2 - 4 S E_3`.
Column gaps `g_jl = Q_j - Q_l = M_il - M_ij`, row gaps `h_ik = P_i - P_k`. `omega(n)` is the number of
primes dividing `n` to an exponent not divisible by 3; `rho_3(d) = rk_3 Cl(Q(sqrt d))`.

## 0. Verdict

- **No mechanism that bounds d or T was found, and the problem stays OPEN.** What follows are exact
  statements about the shape of the obstacle, one new structure, and three negative results.
- **PROVEN (§2).** The count in the fixed-(d,T) theorem depends on `d` only through the 3-rank of the class
  group of `Q(sqrt d)` and on `T` only through `|T|`:
  `#{primitive positive grids, >= 4 distinct values, class d, defects in T} <= C^(1 + |T| + rho_3(d))`
  with an absolute `C`. This replaces `rank E(L(d,T))`, a rank over a field of unbounded degree.
- **PROVEN (§1).** A defect prime is a prime where `f` and `g` are tangent at a common root:
  `D = (g'(Q_j) - f'(P_i))^2 mod M_ij` for every cell. So `T` lies among the primes dividing
  `gcd(c_ij, g'(Q_j) - f'(P_i))`. On the 800 rational lines of the controls `|T| <= 3` and the largest
  defect prime is 103. The uncontrolled datum is `d`, not `T`.
- **PROVEN, new structure (§3).** Adjoining cube roots of two gaps of one axis maps a `(Z/3)^2` cover of
  `X` birationally onto a fourfold `W` inside `F^6`, `F: x^3 - y^3 = 1`. No `D`, no quadratic field, no
  defect set. Its positive-dimensional cosets are classified. Consequence: for fixed cube classes
  `(k_1, k_2)` of two gaps of one axis there are at most `C^(1 + omega(k_1) + omega(k_2))` rational grids
  with nine distinct cells no two of which are opposite. The twist datum is two cube-free integers.
- **PROVEN, negative (§4).** (i) "Fixed `T` alone" is false for the class of the theorem: a family of
  genuine positive cube grids with six distinct values has all defects in one finite set and infinitely
  many `d`. (ii) The same holds for the two rational lines of an eight-cube family with nine distinct
  positive values. (iii) A twisted six-line variety has no rational point from a grid that misses
  exactly one cube: six rational lines force nine cubes.
- **PROVEN, negative (§5).** There is no height relation between the six line points, the nine cell
  points and the six axis points: the three families lie in different Galois-isotypic parts and all
  cross pairings vanish.
- The two uniform bounds do not combine into finiteness, because each structure has infinitely many
  twist classes and the two sets of twist data are independent (§6).

## 1. Defect primes are tangency primes

**Lemma 1.1 (PROVEN).** For an integral grid and every cell `(i,j)`, with
`b_ij = prod_{l != j} M_il`, `e_ij = prod_{k != i} M_kj`:

1. `D = (b_ij - e_ij - S M_ij)^2 - 4 S M_ij e_ij`, hence `D = (b_ij - e_ij)^2 mod M_ij`, and
   `b_ij = g'(Q_j)`, `e_ij = f'(P_i) mod M_ij`. So `D = (g'(Q_j) - f'(P_i))^2 mod M_ij`.
2. If `p^k || c_ij` then `D = (b_ij - e_ij)^2 mod p^(3k)`; in particular `p | D` forces `p^2 | D`.
3. Let `p` not divide 6 and let `p` be a defect prime of a transversal. Then `p` splits in `Q(sqrt D)`,
   `p | D`, the primitive line `[a:b:c]` reduces mod `p` to a flex tangent, and `p` divides some cell
   root `c_ij` off the transversal with `p | g'(Q_j) - f'(P_i)`.
4. If `p` divides exactly one of the four arm roots of a cell, to the first power, `v_p(D) = 2` and `p`
   splits, then the cell class `z = (L + s)/2` has valuation row `(1, 2)`.

*Proof.* (1) is the identity of [kill/REPORT.md §1](../kill/REPORT.md) reduced mod `M_ij`; mod `M_ij`
one has `M_il = Q_j - Q_l` and `M_kj = P_k - P_i`. Equivalently: if `f` and `g` share a root `r` mod `p`
then `h = S (T - r)(T - r')` and `D = h'(r)^2`. (2) is (1) with `p^(3k) | M_ij`. (3) By
[etale/REPORT.md §2](../etale/REPORT.md) a non-zero valuation row of a cell class needs
`2 v_p(L) < 3 v_p(u)` and `3` not dividing `v_p(L) = v_p(s)`, so `p | L`, `p | s`, `p | D`, and `p`
divides the norm `u^3`. With `(a,b,c)` primitive and `A = a^3` etc., the cell norms are `AB, BC, CA`
and the traces `A + B - C` etc.; `p | AB` and `p | A + B - C` with `p` not dividing all three give
`A = 0, B = C mod p`, a flex tangent. A prime dividing the content of the pair products divides a cell
root; then (2) applies. (4) `z zbar = u^3` has valuation 3, `L^2 = D + 4 u^3` has valuation 2, so
`v_p(z + zbar) = 1`; two non-negative integers with sum 3 and minimum 1. ∎

**CHECKED** ([defects.py](defects.py)). On the 400 eight-cube controls the two transversals through the
non-cube cell give 800 rational lines. Statement 2 holds in 4,258 instances, statement 4 in 222. The
exact defect sets (odd `p != 3`, `p`-adic square roots to sufficient precision) have sizes
`0: 507, 1: 283, 2: 7, 3: 3`. The defect primes that occur are
`7, 5, 37, 19, 13, 17, 97, 103, 31, 29, 71, 61, 11, 43` (by frequency); every one has `p^2 | D`.
Statement 1 holds on all 3,600 cells ([gap_checks.py](gap_checks.py), check G4).

**HEURISTIC.** For a prime `p | c_ij` the extra condition `p | g'(Q_j) - f'(P_i)` has probability about
`1/p`, so the expected number of tangency primes above `Y` decays like `1/Y`. This matches the data.
`T` is generically a small set of small primes. It is not bounded on families: nothing prevents many
tangencies.

**Consequence.** In the obstacle "nothing relates d or T to anything bounded", `T` is the mild half.
It is tied to visible quantities by `prod_{p in T} p <= prod_ij gcd(c_ij, g'(Q_j) - f'(P_i))`.

## 2. The dependence on d is only through the 3-rank of a class group

**Theorem 2.1 (PROVEN, from [etale/REPORT.md §8.5](../etale/REPORT.md) and standard descent).** There is
an absolute constant `C` such that for every non-zero square class `d` and every finite set `T` of primes

    #{primitive positive rational cube grids with at least four distinct values,
      D in d Q^{x2}, all six line defects in T}  <=  C^(1 + |T| + rho_3(d)).

*Proof.* Put `K = Q(sqrt d)`, `F = K(w)` (degree 2 or 4), `w` a primitive cube root of unity.

*Step 1, the isotypic part is a cubic twist.* A line with class `mu in K^x`, `N(mu) = n^3`, has cubic
field `k` with `F k = F(mu^(1/3)) =: N'`. `E` (the Fermat cubic) has complex multiplication by `Z[w]`
defined over `F`. Under `Gal(N'/F) = Z/3` the non-trivial part of `E(N') (x) Q` splits into the two
eigenspaces on which the generator acts as `[w]` and as `[w^2]`; these are `E_mu(F) (x) Q` and
`E_{mu^-1}(F) (x) Q` for `E_m: X^3 + Y^3 = m Z^3`. The trace to `F` of a point of `E(k)` lies in
`E(F cap k) = E(Q)`, which is finite. Hence `rk E(k) <= rk E_mu(F) + rk E_{mu^-1}(F)`.

*Step 2, descent.* `lambda = sqrt(-3)` is an endomorphism of `E_m` over `F` whose kernel is the three
flexes on `Z = 0`, rational over `F`, so `H^1(F, E_m[lambda]) = F^x / F^{x3}`. `rk_Z E_m(F) = 2 rk_{Z[w]}
E_m(F) <= 2 dim Sel^lambda(E_m/F)`. `E_m` has good reduction at a prime `v` not above 3 with
`3 | v(m)`, so the Selmer group lies in `F(S,3) = {x : 3 | v(x) for v not in S}` with `S` the primes
above 3 and those with `3` not dividing `v(m)`. `dim F(S,3) <= |S| + rk_3 Cl(F) + 2`. For a line class
`S` lies above `T` and 3 by the definition of a defect, so `|S| <= 4|T| + 2`.

*Step 3, class groups.* For a biquadratic field and an odd prime the class group is the product of those
of its quadratic subfields, and `Q(w)` has class number one, so
`rk_3 Cl(F) = rho_3(d) + rho_3(-3d) <= 2 rho_3(d) + 1` by Scholz's reflection theorem.

*Step 4, counting.* By etale §8.5 the number of grids for a fixed six-tuple of cubic algebras is at most
`C_0^(1 + r_tw)`, `r_tw` the rank of the product of the six trace-zero targets, and
`r_tw <= sum_l rk E(k_l)`. Each algebra is determined by `d` and a class in `F(S,3)`, so there are at
most `3^(6 dim F(S,3))` tuples (times `6^6` labelings). Multiply. ∎

**LITERATURE.** Scholz, *Über die Beziehung der Klassenzahlen quadratischer Körper zueinander*, J. reine
angew. Math. 166 (1932). The Selmer-group bound is the classical descent for `X^3 + Y^3 = m Z^3`
(Selmer, Cassels); I state it over `F` with the class group term and did not find it written in exactly
this form, but each step is standard. Davenport–Heilbronn: the average of `3^{rho_3(d)}` over
fundamental discriminants is `4/3` (real) and `2` (imaginary). Both cited from pre-cutoff knowledge,
not re-read.

**What it gives.** The bound is the same for all `d` with a given `rho_3(d)`; the set of `d` with
`rho_3(d) <= R` has density tending to one as `R` grows. Only `|T|` enters, not the primes in `T`.

**What it does not give.** Finiteness. There are infinitely many `d` with `rho_3(d) <= R`. A grid forces
`rho_3` to be positive in the cases covered by forms/REPORT.md, so the bound is
not small on the classes that matter. The Selmer upper bound grows with `rho_3(d) + |T|` while the grid
forces only rank 2 per distinct line class, so "Selmer rank against forced rank" yields this theorem
and no contradiction.

**Controls.** The theorem is a corollary of the refereed fixed-(d,T) statement with the same hypotheses;
it excludes nothing that statement does not. The three-value families of etale §8.4 are outside it.

## 3. The gap variety: a second structure whose twist data are two cube-free integers

### 3.1 Construction

Each row of a cube grid gives rational points on two cubic twists of the Fermat cubic:

    (c_i1, c_i0) on x^3 - y^3 = g_01,      (c_i2, c_i1) on x^3 - y^3 = g_12,      i = 0, 1, 2.

Let `F: x^3 - y^3 = 1` with origin `O = (1:1:0)`, `F_k: x^3 - y^3 = k`. For a row, i.e. a pair
`(p, p') in F x F`, put `Phi(p, p') = y(p') / x(p)`. Define

    W = closure of {(p_i, p'_i)_{i=0,1,2} in (F x F)^3 : Phi(p_0,p'_0) = Phi(p_1,p'_1) = Phi(p_2,p'_2)}.

**Proposition 3.1 (PROVEN).**
1. `W` is an irreducible fourfold in the abelian sixfold `F^6`. The fibres of `Phi: F x F -> P^1` are
   the curves `C_phi: c_1^3 - c_0^3 = 1, c_2^3 - c_1^3 = phi^-3`, smooth of genus 10 for
   `phi^3 != 0, -1, infinity`; the fibre class is `3(f_1 + f_2)`, of self-intersection 18.
2. A point of `W` with finite non-zero coordinates determines a projective root grid
   `[c_i0 : c_i1 : c_i2] = [y(p_i) : x(p_i) : x(p'_i)/Phi]`, with gaps `g_01 : g_12 = 1 : Phi^-3`.
   `W -> X` is generically finite of degree 9 with group `mu_3 x mu_3` (simultaneous phase on all
   twelve coordinates; phase on the `p'_i`). It is birational to the normalization of `X` in
   `k(X)(g_01^(1/3), g_12^(1/3))`, ramified along the gap hyperplanes.
3. For `k_1, k_2 in Q^x`, let `W_k` be the twist in `(F_{k_1} x F_{k_2})^3`. A rational grid with
   `g_01 = k_1 u^3`, `g_12 = k_2 v^3` gives the rational point
   `((c_i1/u, c_i0/u), (c_i2/v, c_i1/v))_i` of `W_k`, with `Phi = u/v`; conversely a rational point of
   `W_k` with finite non-zero coordinates gives a rational cube grid with these gap classes.

*Proof.* (1) The equation `y(p') = phi x(p)` has poles along `I x F` and `F x I` (`I` the three points
at infinity), which gives the class and, by adjunction on the abelian surface, genus 10; the map
`(p,p') -> (y(p), x(p), x(p')/phi)` identifies the fibre with the stated complete intersection.
Every component of the fibre product has dimension at least 4 and a component over a fixed `phi` has
dimension 3, so irreducibility follows from that of the generic fibre. (2) and (3) are substitutions:
`c_i2^3 - c_i1^3 = (x(p'_i)^3 - y(p'_i)^3)/Phi^3`. ∎

**Remark (relation to the closed items).** `X` is simply connected and `W -> X` is ramified, so nothing
proven earlier is contradicted. But the sentence "every cover with an Albanese variety is ramified along
`D` or `S`" is not literally true: this one is ramified only along the six gap hyperplanes
`P_i = P_k`, `Q_j = Q_l` (the remaining hyperplanes of the braid arrangement on the six points). The
twist it costs lives in `Q^x/Q^{x3}`, and the base field of the descent is `Q(w)`, of class number one.
Earlier reports use single gap curves (descent/REPORT.md,
klein/REPORT.md, [special/REPORT.md §10](../special/REPORT.md)) and the genus-10
curve for fixed gaps; I found no statement about fixed gap *classes* or about `W` in `vectors/`.

**Equivalent form.** A grid is a triple collision: three points of the finitely generated group
`F_{k_1}(Q) x F_{k_2}(Q)` at which the single function `x(R)/y(R')` takes the same value.

### 3.2 Symmetries and the Klein partner

Let `tau(x,y) = (y/x, -1/x)`. It is the translation of `F` by the 3-torsion point `e = (1,0)`, and
`y o tau = -1/x`, `x o tau^2 = -1/y`.

**Lemma 3.2 (PROVEN).** `iota(p, p') = (tau^-1 p', tau p)` is an involution of `F x F` with
`Phi o iota = Phi`. On cell values with gaps `g = M_1 - M_0`, `g' = M_2 - M_1` it is

    (M_0, M_1, M_2)  ->  (-g M_2, -g g', g' M_0) / M_1 .

It is the lift of the Klein symmetry `t -> -g g'/t` of the four branch points `0, g, -g', infinity` of
`t = M_1` (potts/REPORT.md, "rapidity automorphisms"). The partner of a cube row
has cube classes `([g], [g g'], [g'])`, so it is a cube row only if both gaps are cubes, which Fermat
excludes over `Q`.

**CHECKED** (gap_checks.py, G2). On the 800 full cube rows of the controls the partner has the same gaps
and is an involution; no partner is positive; no gap is a cube.

### 3.3 Classification of cosets

Write `Lambda = F[1 - w] = I`. Then `div x = [-e + Lambda] - [Lambda]`, `div y = [e + Lambda] - [Lambda]`.
An elliptic coset through a point of `W` is `t -> (a_i + alpha_i t, b_i + beta_i t)_i`, `t in F`,
`alpha_i, beta_i in Z[w]`, and it lies in `W` iff the three functions
`Phi_i(t) = y(b_i + beta_i t)/x(a_i + alpha_i t)` coincide. For one row write
`Zy = beta^-1(e - b + Lambda)`, `Iy = beta^-1(-b + Lambda)` (cosets of `K_beta = F[(1-w) beta]`, empty if
`beta = 0`) and `Zx = alpha^-1(-e - a + Lambda)`, `Ix = alpha^-1(-a + Lambda)` (cosets of `K_alpha`), so
`div Phi = Zy - Iy - Zx + Ix`.

**Lemma 3.3 (two rows, PROVEN).** Let `r, r'` be two rows with `Phi_r = Phi_r'` non-constant. Then one of:

- **(R)** `r'` has the same three cell values as `r`;
- **(S)** `r'` has the cell values of `iota(r)`;
- **(Ch)** exactly one of the four slopes is zero, the other three are associate to one `nu`, and in the
  variable `s = nu t` the divisor of `Phi` is a single dipole `[B] - [C]`, `B, C` cosets of `Lambda`.

*Proof.* Equality of divisors is the multiset identity
`Zy + Ix + Iy' + Zx' = Iy + Zx + Zy' + Ix'`. The problem is invariant under exchanging the rows and under
applying `iota` to either row (which exchanges `Zy <-> Ix`, `Iy <-> Zx`); the formal inversion
`Z <-> I` exchanges the two sides and replaces `e` by `-e`, which does not affect the congruences below.
So we may assume `Zy` has maximal cardinality `3N(beta)` among the eight sets.

*Covering step.* `Zy` is disjoint from `Iy`, so it is covered by `Zx, Zy', Ix'`. A coset of `K_beta`
meets a coset of `K_sigma` in the empty set or a coset of `F[(1-w) gcd(beta, sigma)]`. If none of the
three equals `Zy`, each gcd is a proper divisor of `beta`, of norm at most `N(beta)/3`, so all three
pieces are needed, each of size `N(beta)`, and `alpha ~ beta' ~ alpha' ~ beta/(1-w)`. The remaining
identity gives `Ix` inside `Iy`. But `Zx = Ix + eps` with `alpha eps = -e mod Lambda`, so
`eps in F[3 alpha] = K_beta` and `Zx` lies in `Iy + K_beta = Iy`, against `Zx` inside `Zy`. Hence one of
`Zx, Zy', Ix'` equals `Zy`. In every later step the set to be covered is a coset of the same group `K`
as one of the candidates, so only "equal to one of them" survives.

*Case analysis.* Each of the three cases (`Zx = Zy`, `Zy' = Zy`, `Ix' = Zy`) cancels two terms and
repeats the covering step twice more. A leaf of this tree is of one of three kinds. (1) `Ix = Iy`
together with `Zx = Zy`: then `Phi_r` is constant, excluded. (2) A leaf that forces `Zx = Ix`,
`Zy' = Iy'` or `Zx' = Ix'` (or the same for `r`): possible only when that slope is zero; then the other
three groups coincide and `div Phi` is a single dipole, which is (Ch). (3) All four groups equal `K`, the four
slopes are `beta, u beta, v beta, v' beta` with units `u, v, v'`, and positions are measured in units of
`beta^-1(e)` modulo `K`, i.e. in `Z/3`; a unit `+-w^k` acts on `e mod Lambda` by its sign. With
`A = Zy`, `C = Iy`: `A = C + 1`, `Zx = Ix - sgn(u)`, `Zy' = Iy' + sgn(v)`, `Zx' = Ix' - sgn(v')`. Solving
the resulting congruence in `{+-1}^3` in each leaf of kind (3) leaves only configurations in which
`div Y_r' = div Y_r` and `div X_r' = div X_r`, or `div Y_r' = -div X_r` and `div X_r' = -div Y_r`.
(Example, leaf `Zy' = Zy, Iy' = Zx, Ix' = Ix, Zx' = Iy`: `1 - s_v' + s - s_v = 0 mod 3` has the three
solutions `(1,1,1), (-1,1,-1), (-1,-1,1)`, giving (R), (R), (S).)

*From divisors to cells.* In the first configuration `x(p_r') = c x(p_r)` and `y(p'_r') = c y(p'_r)` with
the same constant. If `c^3 != 1` then `m, m - 1, m - c^-3` are cubes in `k(F)` for the non-constant
function `m = x(p_r)^3` (or the analogous statement for `y(p'_r)^3`), a non-constant map from `F` to a
curve of genus 10. So `c^3 = 1` and the cells agree. In the second configuration
`M_1' = kappa G / M_1`, `G = Phi^-3`, and the same argument applied to `m, m - 1, m + kappa` forces
`kappa = -1`, which is `iota`. ∎

**Proposition 3.4 (cosets of W, PROVEN).** Let `U` be a point of `W` with finite non-zero coordinates
whose nine cell values are pairwise distinct and no two of which sum to zero. Then no translate of a
positive-dimensional abelian subvariety through `U` lies in `W`.

*Proof.* A positive-dimensional coset contains an elliptic one through `U`. If `Phi` is constant on it,
a moving row maps `F` non-constantly into a fibre of `Phi`, so the fibre is degenerate, `Phi^3 = -1`,
`g_12 = -g_01` and `M_i2 = M_i0`. If `Phi` is not constant, all three rows move, (R) is excluded for each
pair by distinctness, and two pairs sharing a row cannot both be (S). So two pairs are (Ch) and `Phi` is
a single dipole; after a translation and `s -> -s`, `Phi = c_0 y(s)`. By Lemma 3.3 every row with this
`Phi` has unit or zero slopes in `s` or the cells of such a row. These rows are: `r_Y` (only `p'`
moves, `M_1 = c_0^-3`), `r_X = iota(r_Y)`, and two rows with both points moving, which exist only for
`c_0^3 = -1` because their divisors force `Phi^3 = -y^3`:

    r_Y  = (-2, -1, -x^3/y^3)              r_X  = (-x^3/y^3, -1/y^3, -2/y^3)
    r_i  = (1/y^3, x^3/y^3, 1)             r_ii = (-y^3/x^3, 1/x^3, -1/(x^3 y^3))      (x^3 - y^3 = 1).

If `c_0^3 != -1` there are two rows only. If `c_0^3 = -1` any three of the four contain two of
`r_Y, r_X, r_i`, and `r_Y[2] = r_X[0]`, `r_i[1] = -r_Y[2]`, `r_i[0] = -r_X[1]` identically. ∎

The four rows above form an explicit elliptic curve of signed cube grids with nine generically distinct
cells over `Q(2^(1/3))`; its value image is defined over `Q`. It is never positive.

**CHECKED.** [ueno_gap.py](ueno_gap.py) enumerates all rows with slopes in `{0, units}` and all base
points over `F_p`, groups them by the function `Phi` (divisor and constant), and confirms: a constant
`Phi` on a moving row has `Phi^3 = -1`; a non-constant `Phi` has at most four distinct rows; three or
more occur only for a single dipole and only when 2 is a cube mod `p`
(`p = 73`: sizes `{1: 162, 2: 5670}`; `p = 109, 127, 157`: `{1, 2, 4}` with 216, 216, 288 four-row
classes); every triple of distinct rows has an equal or opposite pair of cell functions.
[ueno_gap2.py](ueno_gap2.py) samples 40 random rows with slopes of norm `0, 1, 3, 4` at `p = 109` and
scans all rows with the same `Phi`: 1,080 are of type (R), 1,080 of type (S), none unexplained.
gap_checks.py (G3) verifies the four-row coset at all 99 affine points with `xy != 0` over `F_109`.

### 3.4 The finiteness theorem with gap classes

**Theorem 3.5 (PROVEN, using Gao–Ge–Kühne).** There is an absolute constant `C` such that for every number
field `k` and all `k_1, k_2 in k^x` the number of projective root grids in `X(k)` with nine pairwise
distinct non-zero cell values, no two opposite, and `g_01 in k_1 k^{x3}`, `g_12 in k_2 k^{x3}` is at most

    C^(1 + rk F_{k_1}(k) + rk F_{k_2}(k)),        and for k = Q at most  C^(1 + omega(k_1) + omega(k_2)).

The same holds for any two gaps of the row axis. Positive distinct grids satisfy the hypotheses.

*Proof.* All pairs `(F_{k_1}^3 x F_{k_2}^3, W_k)` are isomorphic over the algebraic closure, with the
product of the plane-cubic polarizations, so dimension and degree are fixed. Apply the uniform
Mordell–Lang theorem in the coset-cover form used in etale §8.5 to `W_k` and
`Gamma = (F_{k_1}(k) x F_{k_2}(k))^3`, and use Propositions 3.1(3) and 3.4. Over `Q`,
`rk F_m(Q) = rk_{Z[w]} F_m(Q(w)) <= 2 omega(m) + 2` by the descent of §2 with class number one. ∎
[Gao–Ge–Kühne, arXiv:2105.15085](https://arxiv.org/abs/2105.15085)

**Controls.**
- Eight-cube grids have two full cube rows and are not points of `W`; the theorem is silent on them. Their
  twist data on the controls: `(omega(g_01), omega(g_12))` ranges from `(1,3)` to `(7,7)` (lower bounds,
  trial division to `10^6`; gap_checks.py G2).
- The statement is over every number field, so it must tolerate the full grids over number fields. It
  does: one grid per class is allowed. The quartic of [special/REPORT.md §13](../special/REPORT.md) gives
  infinitely many grids over `Q(i)`; by special §19 its six gap covers have genus 10, 4 and 4, so each
  gap class occurs finitely often on it (Faltings) and infinitely many classes occur. No conflict.
- Repeated-cell families (Klein's family on `y^3 - x^3 = 7`, the Latin families) violate distinctness and
  lie on the degenerate cosets `Phi^3 = -1` or on zero gaps.
- The opposite-cell exception is real: the four-row coset above.

**What it does not give.** Finiteness over all classes. Infinitely many pairs of cube-free integers have
`omega <= 2`.

### 3.5 The other factors of the genus-10 Jacobian are not isotrivial

**LITERATURE.** The Jacobian of a generalized Fermat curve of type (3,3) is isogenous to a product of ten
elliptic curves ([Carvacho–Hidalgo–Quispe, arXiv:1507.02903](https://arxiv.org/abs/1507.02903);
[arXiv:2303.18056](https://arxiv.org/abs/2303.18056)). The Jacobian of `y^2 = x^6 + a x^3 + 1` is
isogenous to the square of an elliptic curve
([Paulhus, Acta Arith. 2008](https://www.jenpaulhus.com/research/PaulhusActaArith08.pdf), by Kani–Rosen).
I read these through search summaries only.

**PROVEN / CHECKED.** For the gap-pair curve the ten factors are: the four cubic twists `F_m`,
`m = g_01, g_12, g_02, g_01 g_12 g_02`, and, for each of the three genus-two quotients
`H^2 = v^6 + (4c - 2a) v^3 + a^2` of potts/REPORT.md (`a, c` two of the gaps), two copies of

    E_{c/a}:  W^2 = (U + 2)(U^3 - 3U + 4c/a - 2),        U = v/a^(1/3) + a^(1/3)/v .

The quotient map is defined over `Q(a^(1/3))`, the curve `E_{c/a}` over `Q`, and its `j`-invariant is a
non-constant function of the gap ratio. So each row gives points of non-CM elliptic curves over the
pure cubic fields of the gaps. *Proof.* Kani–Rosen for `S_3 = <v -> w v, (v,H) -> (a^(2/3)/v, a H/v^3)>`,
whose cyclic quotient and full quotient have genus 0. [genus2.gp](genus2.gp) confirms
`#C(F_p) = p + 1 - a_p(E^+) - a_p(E^-)` and `|a_p(E^+)| = |a_p(E^-)|` at all 37 or 38 primes
`p = 2 mod 3` below 400 for four gap pairs, with `j = -28137753/1216` for `(a,c) = (7,19)`.

**Why it does not help yet.** `E_{c/a}` has bad reduction exactly at the primes of the three gaps of the
axis; it is the Frey curve of the triple `g_01 + g_12 = g_02`. The gaps are not perfect powers and the
relevant exponent is 3, where the residual representation is reducible, so there is no level lowering.
The twist data are again the pure cubic fields of the gaps.

## 4. Three natural strengthenings that are false

**Proposition 4.1 (PROVEN; fixed T does not bound d on cube grids with repeated rows).** Let
`(x_0,y_0) = (1,2)`, `(x_1,y_1) = (17/38, 73/38)` and let `(x,y)` run over the rational points of
`y^3 - x^3 = 7` with `x > 0`. The grids with `P = (0, 0, 7)`, `Q = (-x_0^3, -x_1^3, -x^3)` are positive
rational cube grids with six distinct values. All six lines of all these grids have their defects in one
finite set, and infinitely many square classes of `D` occur.

*Proof.* The moving cells lie in one column, so the cubed pair products of every transversal are affine
forms `alpha_s + beta_s X`, `X = x^3`, and `D = q(X)` is a quadratic polynomial. By Lemma 1.1(3) a
defect prime makes the primitive line a flex tangent, i.e. `A_s = 0`, `A_j = A_k`; with `X = n/m` in
lowest terms `p` then divides the determinant
`alpha_s (beta_j - beta_k) - beta_s (alpha_j - alpha_k)`, or, if `p` divides the content, the `2 x 2`
minors of `(alpha, beta)`. The product `N_0` of these integers over the six lines is non-zero (413
digits). So `T` lies in the primes of `6 N_0`. `disc q`, `q(0)`, `q(-7)` are non-zero, so `D` has 18
simple zeros on the gap curve and the double cover `s^2 = d D` has genus 10; each `d` occurs finitely
often (Faltings) while the curve has positive rank and one real component. ∎

**Proposition 4.2 (PROVEN; the two-line structure of eight-cube grids does not bound d).** In control 1
keep rows `(72, 165, 618)` and `(115, 178, 619)` and let the third row be `(x^3, y^3, y^3 + g_2)` with
`(x,y)` on `y^3 - x^3 = 165^3 - 72^3`. This gives infinitely many positive grids with nine distinct values
and eight cubes whose two rational lines have all defects in a fixed finite set, with infinitely many
square classes of `D`. *Proof.* Same argument; here `N_0` has 136 digits.

**CHECKED** ([family.py](family.py), points from [family_points.gp](family_points.gp)). The non-vanishing
statements are asserted exactly. On 6 positive sample points of the first family and 19 of the second
(`D` up to 461 digits) every prime at which a primitive line is a flex tangent divides `6 N_0`, the
sample discriminants lie in pairwise different square classes, and both signs of `D` occur.

**Consequence.** In the fixed-(d,T) theorem the hypothesis on `d` cannot be dropped for the class
"at least four distinct values". A mechanism that bounds `d` in terms of `T` must use that no axis is
repeated, and it cannot work on two lines only.

**Proposition 4.3 (PROVEN; no near-misses on the six-line varieties).** If all six transversal lines of a
rational additive grid with non-zero cells are rational, the nine cells are cubes up to one common
scalar. So no twist of the six-line variety has a rational point coming from a grid that fails to be a
cube grid in exactly one cell, and the question (b) of the brief has the answer "never" in its literal
form. *Proof.* Rationality of a line means its three cubed pair products lie in one class of
`Q^x/Q^{x3}`. This is an `F_3`-linear system of 18 equations in the nine cell classes and six line
classes; its rank is 14, so the solution space is the line of constant cell classes (gap_checks.py, G1). ∎

## 5. Ideas that fail, each in one paragraph

**Height relations between the three families of points.** The line points lie in the isotypic parts of
`E(Qbar) (x) Q` for cubic characters of `Gal(Qbar/F)` with Kummer class `mu`, of cube norm, hence
anti-invariant under the involution of `K`. Transported to the Fermat cubic, the cell points belong to
the character of `D^(1/6)`, whose cubic part has Kummer class `[sqrt D]`, invariant under the
involution; the axis points belong to `(S^2 D)^(1/6)`. The Néron–Tate pairing is Galois invariant, so
different isotypic parts are orthogonal: all cross pairings are zero and there is no exact relation
beyond those inside each family (`phî(R_pi) = Z_a + Z_b + Z_c`, the alternating relation, the
axis relation). The same holds between two line points with different classes. Inside a family heights
are tropical (wildcard §5); for a line point `ĥ(P) = (2/3) log max(|a|,|b|,|c|) + O(1)` in the
normalization `ĥ ~ h(x)`, because the three conjugates are a line section. **CHECKED**
([orthogonal.gp](orthogonal.gp)): for three pairs of lines with equal `d` and non-isomorphic cubic
fields the pairing is `< 10^-37` while the heights are between 9.7 and 14.9. PARI's height over a number
field is the absolute height times the degree (checked on `y^2 = x^3 - 2` over `Q`, `Q(i)`, `Q(2^(1/3))`);
divided by 9, the six heights agree with `(2/3) log max` within 0.22.

**Selmer rank against forced rank.** See §2: the upper bound grows, the lower bound is 2 per class.

**Gap principle across twists.** Images of grids in different twists lie in mutually orthogonal
subspaces of `E(Qbar) (x) R`; Mumford-type gap principles compare points of one finitely generated
group. The uniform Mordell–Lang constant is uniform per twist and says nothing about the number of
twists.

**Two complementary structures leaving finitely many cases.** The structure of §3 exists and its twist
data (two cube-free integers) are of a different kind from `(d, T)` (a quadratic class and cubic classes
over it). I found exactly one link, Lemma 1.1: a defect prime `p | c_ij` satisfies
`g_jl g_jl' = h_ik h_ik' mod p`. A second, trivial one: for `p | c_ij` the gaps `g_jl` and `h_ik` are
cubes mod `p`, so every prime `p = 1 mod 3` dividing a cell splits completely in the pure cubic fields
of its four adjacent gaps, and in `Q(sqrt D)`. For rational integers cubic reciprocity turns this into
no global condition (the cubic Jacobi symbol of two coprime rational integers is 1). Neither link bounds
either datum.

**A descent through the Klein partner.** `iota` maps cube grids to grids whose cells have cube classes
constant along columns, `([g_01], [g_01 g_12], [g_12])`, i.e. to a twist of `X`. Composing with the
row version multiplies classes. It never returns to `X(Q)`.

## 6. Where this leaves the obstacle

The obstacle can now be stated in two independent ways.

1. Line form: finitely many grids for each `(d, T)`, at most `C^(1 + |T| + rho_3(d))`; `T` lies among
   tangency primes; `d` is unconstrained beyond the known conditions.
2. Gap form: finitely many grids for each pair of cube classes of two gaps of one axis, at most
   `C^(1 + omega(k_1) + omega(k_2))`; no further hypothesis.

In the gap form the unknown is elementary: two cube-free integers below `Z^3`, against a quadratic class
of a number below `3 Z^12` plus classes in a class group. The Mordell–Weil groups are those of
`x^3 - y^3 = k` over `Q`, computable by descent over a principal ideal domain, and the points are integral
on `x^3 - y^3 = g` with `|x|, |y| <= sqrt(g/3)`, the regime of the height-band results of Fujita–Nara
(*Generators and integral points on twists of the Fermat cubic*, Acta Arith. 168 (2015); **LITERATURE**,
title and reference confirmed by search, statements not re-read).

**Most promising next step (my judgment; probability of full non-existence from it: low).** Work in the
gap form and prove rank floors and small-rank exclusions for the six gap curves:

- (a) have Theorem 3.5 and Lemma 3.3 refereed; the case analysis is the only long argument here;
- (b) for cube-free gaps, combine the Fujita–Nara height band with the triple-collision form to show that
  the three row points on each gap curve cannot all be small multiples of one generator; target:
  "every positive distinct cube grid has `rk F_g(Q) >= 2` for each of its six gaps", and then the
  exclusion of rank pattern `(1,1)` on an axis by a finite list of algebraic conditions;
- (c) by descent this converts into lower bounds for `omega` of the gaps, conditions on two integers that
  a search can test directly and that the 6,355 two-row seeds can calibrate.

This does not bound the twist data. It is the place where the remaining unknown is smallest and where
every group involved is computable.

**OPEN.** Any relation that bounds the cube-free parts of the gaps, or `d`, on positive distinct grids.

## 7. Reproduction and scope

Python 3 standard library plus numpy (ueno_gap*.py); PARI/GP 2.17.4 at the path given in the brief.
All runs used `nice -n 19`, one process.

```sh
python3 -B defects.py                 # §1, finished inside a 5 min limit (not timed)
gp -fq family_points.gp < /dev/null > family_points.txt ; python3 -B family.py     # §4
gp -fq orthogonal.gp < /dev/null      # §5, under 1 s
python3 -B ueno_gap.py 73 ; python3 -B ueno_gap.py 109 ; python3 -B ueno_gap.py 127 ; python3 -B ueno_gap.py 157
python3 -B ueno_gap2.py 109 40 1      # about 100 s
python3 -B gap_checks.py              # G1-G4, 5 s
gp -fq genus2.gp < /dev/null          # §3.5
```

All commands ran to completion with the outputs quoted above. [common.py](common.py) loads the controls
through the existing read-only loader `foundations/check.py`.

Not done or not verified:

- Nothing here was independently refereed. Lemma 3.3 was checked by exhaustive enumeration only for unit
  and zero slopes, and by sampling for slopes of norm 3 and 4; larger norms rest on the written proof.
- The Gao–Ge–Kühne constant is not explicit, so no bound in this report is numerical.
- Scholz, Davenport–Heilbronn and the Selmer bound are cited from memory; the Jacobian decompositions and
  the Fujita–Nara paper were located by web search on 3 December 2026 and not read in full.
- The literature search was three queries. I make no priority claim for `W`; I found no source for it and
  none in `vectors/`.
- The two full number-field grids and the Gaussian squares were used as logical controls (the statements
  hold over every number field and allow them); I did not recompute their gap classes.
- The rank floor in §6(b) is a target, not a result.
