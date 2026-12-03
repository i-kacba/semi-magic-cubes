# Fresh global hypotheses: descent rigidity and three-point curves

Design pass, 2026-11-30, with claim scopes corrected after review the same
day. The routes below were formed from the Lean statement and the A+B
equivalence alone; the README was read afterwards only to screen overlap. No
witness and no disproof was found. Nothing here goes to the checker. A
parallel, more detailed scoping of the general-type, descent and Brauer–Manin
statements is in [translated_pencil_review.md](translated_pencil_review.md).

**Verdict.**

- **Proved (Theorem 1).**
  - The full-grid variety V is of general type.
  - Its dominant rational self-maps are birational and form a finite group.
  - Over Q its automorphisms are the 72 cell permutations, which preserve the
    naive height H exactly.
- **What this rules out.**
  - Descent along moves drawn from dominant rational self-maps of V. On an
    invariant set of rational points where the moves are defined, H cannot
    strictly decrease at every step, because orbits are finite.
  - A decrease at a single step for some points is compatible with this.
- **What it leaves open.**
  - Assertion D as first posed also allows nondominant maps, and the
    general-type argument does not address them.
  - By well-ordering, D is equivalent to `G = ∅`, so it holds vacuously if G
    is empty. D is neither refuted nor established here.
  - Arithmetic choices of moves, correspondences and maps defined only on
    proper subvarieties are also outside the argument.
- **Specific mechanisms without a target.**
  - There is no nonconstant map from V to an abelian variety or to a curve of
    positive genus.
  - The resolution has no nontrivial finite étale cover; this rests on a
    sketched simple-connectivity argument.
  - `Br(Ṽ)` gives no Brauer–Manin obstruction to adelic points near one
    rational point, in the subgroup and topology stated in Theorem 1(6).
  - These statements concern those mechanisms only. They do not show that
    other methods fail, that a disproof is out of reach, or that an absolute
    height bound requires any particular input.
- **Three-point curves (Proposition 2).** Partial.
  - Configurations without free parameters were checked exactly for k = 2..6.
  - Families were only spot-checked.
  - k = 1 rests on the README's plane-curve exclusion, which covers positive
    points only.

## Exact target

The Lean statement holds if and only if

```
∃ x : (Z/3)² → Z_{>0} injective  with
  x(r,s)³ + x(0,0)³ = x(r,0)³ + x(0,s)³   for r, s ∈ {1, 2}.
```

This is the README's equivalence via the two orthogonal Latin squares
`(i+j, i+2j) mod 3`.  Write `L = {a_r + b_s}` (dimension 5) for additive grids
and

```
V = { [x] ∈ P^8 : x^{∘3} ∈ L }      (four rectangle cubics)
G = { [x] ∈ V(Q) : some representative has nine positive distinct entries }.
```

The target is `G ≠ ∅`.

## Three global routes and the overlap screen

| Route | Falsifiable intermediate assertion | Conclusion if true | README overlap |
|---|---|---|---|
| R1 descent | **D**: finitely many rational maps `φ_i : V ⇢ V` over Q with `∀P∈G ∃i: φ_i(P)∈G, H(φ_i P) < H(P)`. By well-ordering, D ⇔ `G = ∅`. The part analysed here is **D_dom**: D with every `φ_i` dominant | `G = ∅` | none; `global_descent_*` are divisibility constraints, not moves |
| R2 positivity is the obstruction | **S**: every positive-dimensional `Z ⊂ V` that is not of general type has `Z(R) ∩ V⁺ = ∅` (`V⁺` = positive distinct real points) | with the strong Bombieri–Lang conjecture, `G` finite | partial: lines, conics, plane curves, twisted cubics, tangent contact (positive case) |
| R3 auxiliary-form squeeze | **A**: a form `F` and integers `M(P)` with `M(P) ∣ F(P)` and `|F(P)| < M(P)` on `G` | `G ⊂ V ∩ {F=0}`; iterate | natural `F` (determinant, mixed differences) are locally unforced at split primes |

R1 was selected. It was the explicitly requested route, descent is a classical
technique for nonexistence proofs, and its version with dominant rational
self-maps can be analysed with current tools.

## R1: Theorem 1 (rigidity of the full-grid variety)

1. **Singularities.**
   - V is a normal, irreducible complete intersection of dimension 4.
   - V is singular exactly at points whose zero set contains a 2×2 rectangle.
   - Along that curve the transversal type is the cone over the Fermat cubic
     surface `x³+y³=z³+w³`, which is canonical.
   - The exceptions are **54 points** where two full rows or two full columns
     vanish. The surviving line then has three equal cubes, giving 9 points
     per line over Q̄.
   - At each of the 54 points V is the cone over the Calabi–Yau threefold
     `W = {two cubics in P⁵}` (the two-line grids). These points are log
     canonical but not klt; the only lc place is the exceptional divisor
     `E ≅ W`, with discrepancy −1.
   - The full stratum table with point counts is in
     translated_pencil_review.md, §Charts and all singular strata.
2. **General type.** `P_m(Ṽ) ≥ (6561 − 54·9)/24 · m⁴ + O(m³)`, so `κ(V) = 4`.
3. **Dominant rational self-maps.**
   - V has finitely many dominant rational self-maps.
   - They are birational, form the finite group `Bir(V)`, and each has finite
     order.
   - Nondominant rational self-maps are not covered.
4. **Automorphisms.**
   - Over Q̄, `Aut(V) = S ⋉ (μ₃⁹/μ₃)`, where S is the 72-element group of
     row and column permutations and transpose.
   - Over Q, `Aut_Q(V) = S`, which preserves `H(x) = max|x_rs|` on primitive
     integer grids exactly.
5. **Cohomology and maps.**
   - `H¹(Ṽ,O) = H²(Ṽ,O) = 0` and `Pic V = Z·O(1)`.
   - V has no nonconstant rational map to a curve of genus ≥ 1 or to an
     abelian variety.
   - Sketch: `π₁(Ṽ) = 1`, so `Ṽ_{Q̄}` has no nontrivial connected finite
     étale cover.
   - The G_m-torsor of `O_V(−1)`, which generates `Pic V`, is the punctured
     affine cone of primitive integer grids.
6. **Brauer–Manin, exact scope.**
   - **Subgroup and topology covered.** The group is `Br(Ṽ)`, the
     unramified Brauer group of a smooth projective resolution `Ṽ → V` over Q
     that is an isomorphism over the smooth locus. The topology is the
     product topology on `Ṽ(A_Q) = ∏_v Ṽ(Q_v)`.
   - **Statement.**
     - `Br(Ṽ)/Br(Q)` is finite, so `Ṽ(A_Q)^{Br(Ṽ)}` is open.
     - It contains the smooth rational point `P₀` whose columns all equal
       `(1,2,3)`, and hence a product neighbourhood of `P₀`.
     - That neighbourhood contains adelic points whose real component has nine
       positive distinct entries and whose finite components have nine
       distinct nonzero entries.
   - **Not covered.**
     - ramified classes in `Br(U)` for an open `U ⊂ V`, such as the locus of
       distinct nonzero cells;
     - the restricted-product topology on `U(A_Q)`, with integrality
       prescribed at all places outside a finite set;
     - infinite subgroups of `Br(U)`, and descent along covers of U;
     - approximation of these adelic points by rational points.
   - **Finite subgroups of `Br(U)`.** The statement via Harari's formal lemma,
     with its topology and limits, is in translated_pencil_review.md, §Formal
     lemma and scope of reciprocity.

### Proof

**(1) Local model.**
- Let Z be the zero set of a point, U its complement, and `K_Z ⊆ L^⊥` the
  cubics supported in Z.
- The `L^⊥`-directions that are nonzero on U are solvable by the implicit
  function theorem, because `x_c ≠ 0` on U.
- Locally, V is (smooth) × (cone over the subvariety of `P^{|supp K_Z|−1}`
  cut out by `K_Z`).
- For a cone over a variety with `K = O(−r)`: canonical iff `r ≥ 1`, lc iff `r ≥ 0`.

`fresh_global_hypotheses.rigidity_checks.py` enumerates every realizable zero
pattern (they are complements of disjoint row×column blocks, with at most six
cells):

- a rectangle or a rectangle plus a disjoint cell: `dim K = 1`, `r = 1`;
- a 2×3 block: `dim K = 2`, `r = 0`;
- every other pattern: `K = 0`, smooth.

Over the lc points, the blow-up is locally `W × A¹`, which is canonical.
Hence `a(F,V) + ord_F(m_P) = a(F, Bl) ≥ 0` for every divisor F over P, so E is
the unique lc place.

**(2) General type.**
- V is projectively normal of degree 81, so `h⁰(V,O(3m)) = 6561 m⁴/24 + O(m³)`.
- A section of `mK_V = O(3m)` lifts to `mK_Ṽ` once it lies in `m_P^m` at each lc
  point, by the inequality above. Canonical points impose nothing.
- The cone over W is generated in degree 1, so the colength of `m_P^m` is
  `Σ_{j<m} h⁰(W,O(j)) = 9m⁴/24 + O(m³)`.

**(3) Finiteness.**
- Kobayashi–Ochiai gives finitely many dominant rational self-maps.
- If `φ^s = φ^r` with `s > r`, cancelling the dominant `φ^r` gives
  `φ^{s−r} = id`. So each dominant self-map is birational of finite order.

**(4) Automorphisms.**
- Pic V = Z·O(1) (Grothendieck–Lefschetz, CI of dim ≥ 3) and V is linearly
  normal, so automorphisms are linear and preserve the 4-dimensional cubic
  span `W₃ = {Σ κ_c x_c³ : κ ∈ L^⊥}`.
- A diagonal cubic with k nonzero coefficients is a cone with vertex of
  dimension `8−k`. The minimal support in `L^⊥` is 4, attained only by the
  nine rectangles. So g permutes the rectangle cubics and their vertex spaces
  `Λ_R = {x_c = 0, c ∈ R}`.
- The coordinate point `e_c` is the intersection of the `Λ_R` over the five
  rectangles avoiding c. Hence g permutes coordinate points, so g is monomial.
- Brute force over S₉ shows that exactly 72 cell permutations preserve the
  rectangle family.
- A diagonal map preserving `W₃` has constant cube, by linear algebra in the
  script.

**(5) Cohomology.**
- `H^i(V,O) = 0` for `0<i<4` (complete intersection).
- At an lc point, `R^qπ_*O = ⊕_k H^q(W,O(k)) = 0` for q = 1, 2. Canonical
  singularities are rational.
- Leray gives the vanishing for Ṽ. A dominant map to a curve of positive
  genus, or to an abelian variety, would pull back a nonzero 1-form.
- **Simple connectivity (sketch, not checked against a precise reference).**
  - `π₁(V) = 1` by a Lefschetz theorem for local complete intersections. Two
    general hyperplanes cut a smooth complete-intersection surface, because
    the singular locus is a curve.
  - The fibres of `Ṽ → V` (resolutions of W and cubic surfaces) are simply
    connected, which should give `π₁(Ṽ) = 1`.

**(6) Brauer group.**
- `H¹(O) = H²(O) = 0` gives finite `Br(Ṽ_{Q̄})` and finitely generated
  `Pic(Ṽ_{Q̄})`.
- Hence `Br(Ṽ)/Br(Q)` is finite. Each evaluation map is locally constant and,
  for almost all places, vanishes on `Ṽ(Q_v)`.

### Consequences for R1, with scope

- **Automorphisms over Q.**
  - Every `φ ∈ Aut_Q(V)` permutes cells, so `H(φP) = H(P)` for every
    `P ∈ V(Q)`.
  - No Q-automorphism of V, in particular no semi-magic symmetry, lowers H at
    any point.
- **Dominant rational self-maps.**
  - Each is birational of finite order, and every defined composition of
    finitely many of them lies in the finite group `Bir(V)`.
  - On an invariant set of rational points where the chosen moves are
    defined, H therefore cannot strictly decrease at every step.
  - A decrease at a single step for some points is compatible with this.
- **D as first posed.**
  - D allows nondominant maps. Their image closures have dimension at most 3,
    and the general-type argument says nothing about them.
  - By well-ordering, D ⇔ `G = ∅`, so D holds vacuously if G is empty. D is
    not refuted.
- **Covers and torsors, exact scope.**
  - General type: every dominant rational self-map is birational, so V has no
    dominant rational self-map of degree > 1, the role an isogeny plays in
    descent on genus-one curves.
  - If `π₁(Ṽ) = 1` (sketch in (5)), torsors over Ṽ under finite étale group
    schemes are geometrically trivial, and the étale Brauer–Manin set of Ṽ
    equals its Brauer–Manin set.
  - `Pic V = Z·O(1)`: the G_m-torsor of `O_V(−1)` is the punctured cone, which
    only expresses primitivity.
  - **Not covered.**
    - torsors over open subvarieties, for example the Kummer covers adjoining
      cube roots of cell forms over the complement of the boundary;
    - torsors under other groups, and torsors attached to `Cl(V)` (V is not
      Q-factorial along its singular curves) or to `Pic(Ṽ)`;
    - ramified covers, and descent arguments that choose points by arithmetic.
- **Abelian varieties.**
  - Faltings/Mordell–Lang and Chabauty cannot be applied through a
    nonconstant map from V to an abelian variety or to a curve of positive
    genus, because none exists.
  - Fixed-parameter applications are untouched: fixed gap pairs, and the
    README's finiteness of normalized 2×2 blocks with fixed perpendicular gap
    ratio.

### Break attempts

- **The singularity claim broke and was repaired.** The first draft assumed
  canonical singularities. The zero-pattern enumeration found the 54 lc
  points, so ampleness of `K_V = O(3)` alone no longer proved general type.
  The plurigenus count with the cone correction (2) repairs it, and κ = 4
  survives.
- **Near-miss contrast.** The relaxations behave differently:
  - **Seven cubes.** The seven-cube variety `Y₇` is two cubics in P⁶, a Fano
    4-fold.
  - **Eight cubes.**
    - The eight-cube variety `Y₈` is three cubics in P⁷.
    - Projecting to two full columns makes `Y₈` birationally an elliptic
      fibration over the Calabi–Yau threefold `W`. The fibre is the third
      column's two cubes on `X³ − Y³ = −p λ³`.
    - So `κ(Y₈) ≤ 3`, and `Y₈` is not of general type despite `K = O(1)`. It
      also has cone-over-W singular points.
    - Fibrewise group-law moves are birational self-maps of `Y₈` that can
      change height in either direction. `elliptic_orbit.py`'s 199,764
      eight-cube grids and the README's secant construction of the
      `(675,678)` square use moves of this kind.
  - **Nine cubes.**
    - On V, `Bir(V)` is finite, so V has no birational self-map of infinite
      order.
    - Fibrewise moves of infinite order do not lift to V. A lift would induce
      an automorphism of infinite order of the fibre of V over two columns,
      the genus-10 curve `C_{p,q}`, whose automorphism group is finite.

## R2 data

**Signed relaxation** (`fresh_global_hypotheses.signed_search.cpp`):

- **Search.** Every grid with nonzero roots `|x| ≤ 20000` was enumerated, with
  negative roots allowed and nine distinct cubes required.
- **Result.** No grid was found. No gap pair even has three signed starts:
  1,167,705 pairs have two (log `-20000`; `-10000` agrees).
- **Controls.** The same code finds additive grids of distinct integers and of
  distinct squares (log `-controls`).
- **Reading.** In this range, the sign-blind and positive problems behave the
  same. This says nothing beyond the range.

**Proposition 2 (three-point curves, partial classification).**

- **Definition.**
  - A three-point curve is a curve on V whose image in `P(L)` is a rational
    curve meeting the nine boundary hyperplanes over only three points.
  - Every cell is then `Y_c w₁^{α} w₂^{β} w₃^{γ}`, with `w₁+w₂=w₃`.
  - Their components have genus at most 1, those of genus 1 have j = 0, and
    they are `(Z/3)²`-equivariant.
- **Degree bound, given the quoted Brownawell–Masser bound.**
  - At a point with nine nonzero, pairwise distinct and pairwise
    non-opposite cubes, every rectangle relation is a non-degenerate four-term
    S-unit equation with `|S| = 3`.
  - Brownawell–Masser, quoted as `H ≤ ½(n−1)(n−2)(|S|+2g−2)` and not
    re-derived here, bounds its reduced degree by 3.
  - Any two cells share a rectangle. After removing the common monomial,
    every exponent lies in `[0,3]` and `k ≤ 6`.
- **Case split, proved.**
  - A gap form with three starts is one of:
    - a monomial direction;
    - the intersection line of two distinct monomial planes (finitely many
      "regular" candidates);
    - a member `w^g·(s+ut)` of a pencil, for generic u.
  - Two pencils with the same g give a common factor `w^g`, which reduces to
    k = 1.
  - With different g they share at most one start monomial, so they cannot
    carry three columns.
- **Checked exactly (k = 2..6).**
  - Covered: all column triples without free parameters from pairs of regular
    candidates, and pencil–regular pairs whose λ-equations determine u.
  - Each such grid has a zero cell, two equal cells or two opposite cells.
  - These solution sets are cut out over Q with unique solutions, so the same
    holds over Q̄.
  - The grids with opposite cells among them all fail the rational cube-class
    test.
- **Spot-checked only, not proved.**
  - Two kinds of configuration were classified at two random rational
    specializations each:
    - column triples with free parameters;
    - pencil–regular pairs whose λ-equations hold identically in u.
  - This proves neither their generic behaviour nor their behaviour at
    special parameter values. Exceptional loci were not exhausted
    symbolically.
- **Not searched.** For k = 1 only the three monomial gap directions were
  checked. For positive distinct points, k = 1 is covered by the README's
  plane-curve exclusion, which uses positivity.
- **Status.** Partial.
  - "No three-point curve passes through a positive distinct point" is
    established for the exactly checked configurations, and for k = 1 via the
    README.
  - For the spot-checked families it is evidence, not proof.

**Side remark (checked by hand).** In `conic_exclusion.md`, the final Viète
step does not need positivity. Comparing the two non-base classes, both cubics
share the roots `u_l`, which forces `m³` and `b/m` to agree, so those two
classes coincide at P. The earlier steps there still use positivity.

## R3 status

**Why I did not pursue the squeeze:**

- **Rational targets.** The natural archimedean limits I examined are
  rational: `x₁/x₀ → 1`, and root-gap ratios tend to `q/p`. So I found no
  irrational algebraic target for Thue–Siegel–Roth. Other auxiliary
  constructions are not excluded.
- **Fiberwise only.** The approximation statement I found is fiberwise:
  columns approach `(1:1:1)` on `E_{q/p}`. Siegel turns this into finiteness
  of small-gap columns for each fixed ratio, ineffectively.
- **Local flexibility (heuristic).** My reading of the README's split-prime
  local grids is that a forced divisor of F would have to vanish to high order
  along the degenerate Calabi–Yau divisors (two equal rows or columns up to
  μ₃). I know of no auxiliary-polynomial construction of that kind for this
  variety. This is not an impossibility statement.

**Effective bound.** An effective Vojta inequality for V would give an
absolute height bound outside its exceptional set. It is one sufficient input,
not a necessary one. I found no unconditional route to such a bound.

## Next decisive experiment

The next class to test is lines in the eight-cube variety, which give genus-1
curves in V.

**Setup.**
- Fix the missing cell (2,2). Classify all lines `b + t·a ⊂ P⁷` with
  `b³, b²a, ba², a³ ∈ L₈`. Here `L₈` is L restricted to the other eight cells,
  and products are entrywise.
- The expected dimension of the Fano scheme is `2·7 − 2 − 3·4 = 0`, so finitely
  many non-degenerate lines are expected.
- For each such line the ninth value is a cubic polynomial `N(t)`. Unless it
  is a cube, `y³ = N(t)` is a j = 0 elliptic curve in V.

**Decision rule.**
- **Witness.** Some line has a t-interval with nine positive distinct roots,
  and its curve has positive Mordell–Weil rank. Rational points are then dense
  in the real locus, which has one component, so there are infinitely many
  witnesses for the checker.
- **Exclusion.** If the classification of lines is complete and no line
  qualifies, the class is excluded at every height.

**Method (planned).** The README's tangent-matrix argument should transfer.
The matrices `M_c = [[b³, b²a],[b²a, ba²]]_c` form an eight-cell additive
pattern of null vectors of `det`, and only the pairing `⟨u₂, v₂⟩` is lost. A
finite case split would follow, then exact solving.

**Novelty.** To my reading of the README, no result covers this class. Its
lines and tangent-contact results are for nine cells, and its fixed-corner and
constant-ratio results do not apply because corners and gaps vary.

**Recommendation (a judgment, not a consequence of the theorems above).** If
this class is also empty, release the problem rather than continue fiberwise
exclusions.

## Files

- `fresh_global_hypotheses.rigidity_checks.py` / `.log`: zero patterns,
  singularity types, the 54 lc points, plurigenus coefficient, 72-element
  symmetry group, and diagonal scalings.
- `fresh_global_hypotheses.signed_search.cpp` and logs `-10000`, `-20000`,
  `-controls`: the signed relaxation.
- `fresh_global_hypotheses.three_point_curves.py` / `.log`: Proposition 2,
  a partial classification with two sampled specializations of each free family.
