# The full magic proof and what transfers to the semi-magic case

**Verdict.** A 3-by-3 *magic* square of distinct positive cubes is impossible because magic squares
satisfy three-cell relations `2v=u+w`, and three distinct cubes are never in arithmetic progression.
The semi-magic family satisfies no relation on fewer than four cells, so this mechanism must be
supplied by an extra hypothesis. This note classifies every such hypothesis that reduces to three
cells. Only arithmetic progressions are obstructed: for every other zero-sum three-term relation
the cubes lie on an elliptic curve of positive rank with infinitely many positive points. The
nonzero defects are the coordinates of a rational point of infinite order on that curve, not
necessarily a generator of its Mordell–Weil group. **Over the Eisenstein field `Q(ω)` the magic
proof still works, yet semi-magic squares of nine distinct cubes exist there with roots of norm
at most 100** (§4). So no argument that remains valid for those `Q(ω)`-points can settle the
target. No witness over `Q`, no proof of the Lean target, and no claim of novelty beyond the
sources checked here. The follow-up [eisenstein_rationality.md](eisenstein_rationality.md)
classifies the `Q(ω)` examples.

Grid notation is that of [README.md](README.md#equivalent-search-for-three-translated-triples):
entries `v[i][j]=A_i+B_j`. The original square's rows and columns are the six grid
transversals. Its six transversals are the three grid rows and three grid columns, with defects
`β_j=3B_j−ΣB` (grid column `j`) and `α_i=3A_i−ΣA` (grid row `i`) as in
[one_magic_transversal.md](one_magic_transversal.md).

## 1. Published derivations for the magic square

- **Center argument.** The center `z³` of a 3-by-3 magic square is the mean of each opposite pair,
  so `x³+y³=2z³`. Christian Boyer, *Some notes on the magic squares of squares problem*, Math.
  Intelligencer 27(2), 2005, 52–64, Part 6, quoted on
  [multimagie.com](http://www.multimagie.com/English/SquaresOfCubes.htm). Guy, *Unsolved Problems
  in Number Theory*, 3rd ed., D15, p. 270, says it is implicit in Carmichael's work.
- **The lemma `x³+y³=2z³` has only trivial solutions.** Euler, *Vollständige Anleitung zur
  Algebra*, vol. 2, Art. 247 (Dickson, *History* II, ch. XXI, p. 572, footnote 182). Legendre,
  *Théorie des nombres* (1798), p. 409; Carmichael, *Diophantine Analysis* (1915), pp. 67–72,
  for `x³+y³=2^m z³`; Mordell, *Diophantine Equations* (1969), ch. 15, Thm 3. Secondary
  confirmations: Elkies' comment on [OEIS A230564](https://oeis.org/A230564) and Garcia,
  Rajkhowa and Sarma, *The matrix equation X³+Y³=2Z³*, Amer. Math. Monthly 132 (2025),
  [doi:10.1080/00029890.2024.2409065](https://doi.org/10.1080/00029890.2024.2409065). I did not
  read Euler's original.
- **Alternative proofs of the lemma.** Monsky's elementary 3-descent in `Z[ω]` gives
  `x³+y³=2` only for `x³=y³=1`, **even over `K=Q(ω)`**: Theorem 1.3, Corollaries 2 and 3
  ("Legendre: three distinct non-zero cubes cannot lie in arithmetic progression").
  [arXiv:2309.00162](https://arxiv.org/abs/2309.00162). In elliptic-curve form, progressions of
  three cubes correspond to points of `y²=x³−27` (`X_0(36)`), whose Mordell–Weil group over `Q`
  is finite. González-Jiménez, Arch. Math. 95 (2010) 233–241,
  [arXiv:0909.0227](https://arxiv.org/abs/0909.0227). For all exponents: Dénes (1952, `p≤31`)
  and Darmon–Merel, Crelle 490 (1997).
- **Proofs without the center** (computed, `supports` below). A 3-by-3 magic square satisfies
  exactly eight three-cell relations, all progressions. Four pass through the center. The other
  four are broken: each corner is the mean of the two cells adjacent to the opposite corner, e.g.
  `2m00=m12+m21`. Semi-magic plus one diagonal already gives three of them:
  `2m00=m12+m21`, `m01+m10=2m22` and `m02+m20=2m11`. Thus one magic diagonal also makes the other
  diagonal a progression. Any one relation together with the lemma excludes the square. I found no
  published source for the one-diagonal form. It is the result in
  [one_magic_transversal.md](one_magic_transversal.md).

## 2. Larger orders are different

Exact linear algebra (`supports`) on families with free common sum gives the following results.

| family | dim | smallest forced relation |
|---|---|---|
| 3×3 semi-magic | 5 | 4 cells; in grid coordinates exactly the 9 rectangles `u+w=u'+w'` |
| 3×3 semi-magic + one diagonal | 4 | 3 cells, three progressions |
| 3×3 magic | 3 | 3 cells, eight progressions |
| 4×4 semi-magic | 10 | none on ≤4 cells |
| 4×4 magic | 8 | 4 cells, ten relations, all `u+w=u'+w'` |
| 5×5 magic | 15 | none on ≤4 cells |

For cubes a rectangle relation reads `x³+y³=z³+w³`, which has rational parametrizations
(1729 = 1³+12³ = 9³+10³). So only the 3×3 magic case has a single-relation contradiction. Known
status, per [multimagie.com](http://www.multimagie.com/English/SquaresOfCubes.htm): 4×4
semi-magic squares of cubes exist (Morgenstern 2006, `S=1729·4104`). For 4×4 magic, none has
`S<2·10^18`, and none has entries below `(10^6)^3` (Morgenstern 2013). Morgenstern also found a
magic example with 14 of 16 entries cubes. 5×5 semi-magic squares exist (Boyer, `S=1,408,896`).
No 5×5 magic square has `S<4·10^8` (Rouanet 2018), and none of the 44 semi-magic examples has a
magic diagonal. The smallest known magic square of positive cubes is 7×7 (Miquel 2015).
Rome and Yamagishi (2024, [arXiv:2406.09364v2](https://arxiv.org/abs/2406.09364v2)) prove that
`n×n` magic squares of `d`-th powers, with distinct positive entries, exist for every `n≥n₀(d)`.
Their formula (1.1) gives the explicit sufficient value `n₀(3)=4·min{2³,3·4}+20=52`. The proof
uses the circle method and is not constructive. The 3×3
semi-magic case is open. It has no solution below `300000³` (Rubin 2006) or `(10^6)^3`
(Morgenstern 2013). Hollerbach (2008) and Roberts (2015) ran method-specific searches.

## 3. Every three-cell transfer, classified

**Zero-sum lemma.** A linear condition `Σa_iα_i+Σb_jβ_j=0` on the defects is `r·A+s·B=0` with
`r=3a−(Σa)1` and `s=3b−(Σb)1`, so `r` and `s` sum to zero. A cell functional `c` restricts to the
grid as `(row sums of c)·A+(column sums of c)·B`. This representation is unique, so the condition
reduces to a set of cells exactly when some `c` has row sums `r` and column sums `s`. Its
coefficients then sum to `Σr=0`. Conversely, every zero-sum cell relation is a defect condition,
since the defects span the four translation-invariant functionals.

**Arithmetic progressions** (`ap`). The 252 progressions `2v_x=v_y+v_z` on three grid cells fall
into six symmetry types. In terms of grid gaps:

| type | condition | status |
|---|---|---|
| three cells of a grid line | a defect is `0` (magic transversal) | in one_magic_transversal.md |
| grid transversal (original row or column) | `α_i+β_j=0` | in one_magic_transversal.md |
| rectangle corner and its two neighbours | forces `v_{00}=v_{11}` | excluded by distinctness |
| `v_{01}+v_{11}=2v_{00}` | a difference inside one family's transversal is ±2 times a difference inside the other family's | **new, excluded** |
| `v_{01}+v_{12}=2v_{00}` | a defect is ± a difference of two entries on a transversal of the same family | **new, excluded** |
| `v_{11}+v_{12}=2v_{00}` | a defect is ±2 times such a difference | **new, excluded** |

These complete the list of consequences of the cubic progression lemma for single linear
conditions on three cells. As the parent's 18 certificates show for single defects, none of
these conditions bounds a defect or a gap.

**Every other zero-sum three-cell relation is unobstructed.** Let the relation be
`c₁u³+c₂v³+c₃w³=0`, with `Σc=0`, all `c_i≠0`, and `u<v<w`. Then
`λ=(w³−u³)/(v³−u³)=−c₂/c₃=m/n`, so the condition requires `λ>1`. The roots form a positive
point of

```text
C_λ : (m−n)X³ − mY³ + nZ³ = 0,      O = (1:1:1) ∈ C_λ(Q).
```

**Theorem.** For every rational `λ>1` with `λ≠2`, `C_λ(Q)` is infinite. Its rational points are
dense in the positive arc `0<X<Y<Z`. For `λ=2`, `C_λ(Q)={(1:1:1),(1:0:−1)}`.

*Proof.* The Hessian of a diagonal cubic is proportional to `XYZ`, so `O` is not a flex. The
residual point of the tangent `aX+bY+cZ=0` at `O` is `T=(b−c:c−a:a−b)`. With
`(a,b,c)=(m−n,−m,n)` this gives

```text
T = (−(m+n) : 2n−m : 2m−n) ≠ O.
```

`C_λ` has a rational point, so it is isomorphic to its Jacobian `x³+y³=N` with `N=mn(m−n)`
(Selmer 1951; the `ranks` script cross-checks point counts at eight primes). On
`y²=x³−432N²` the torsion order divides 6. A rational 2-torsion point needs `2N²` to be a cube,
which means `N≡2` modulo cubes. A rational 3-torsion point needs `N≡1`. Compare the argument in
[single_gap_limits.md](single_gap_limits.md). Since `m,n,m−n` are pairwise coprime, `N≡1` would
make all three cubes, contradicting FLT(3). `N≡2` would make two of them cubes and the third twice a
cube, giving `2a³=b³+c³` or `a³=b³+2c³` in positive integers. By the lemma, which covers
both curves (Jacobian `x³+y³=2`, two points), the only case is `m=2n`, i.e. `λ=2`. Otherwise
the torsion is trivial and `T` has infinite order. `E(R)` is connected because `x³−432N²` has
one real root. An infinite subgroup is therefore dense, and the arc `Y>X>0` is open and nonempty
for `λ>1`. ∎

Exact 2-descent (`ranks`; PARI `ellrank` lower bound equals upper bound) confirms the theorem
for every coprime `m/n` with `m≤12`. All ranks are 1 or 2, except `2/1`, which has rank 0.

**The nonzero defects are a point of infinite order.** For grid-column gaps `P=A_1−A_0` and `Q=A_2−A_0`, the
defects are `(α_0,α_1,α_2)=(−(P+Q),2P−Q,2Q−P)`. This is exactly `T` on `C_{Q/P}`, the curve
carrying all three grid-column triples. Equivalently, `α_2³−α_0³=(Q/P)(α_1³−α_0³)` identically
(`identity`). The magic case is the single specialization `λ=2`, where `T=(−1:0:1)` is torsion,
and this happens exactly when a defect vanishes. For every nonzero-defect configuration, `T` has
infinite order. It need not generate `C_λ(Q)`, and the proof does not need it to. Hence fixed defect ratios, the parametrized arithmetic-progression route,
exclude nothing beyond `λ=2`. A single line of the grid is unobstructed, as the parent's
representation certificates also show.

**Row-wise transformations to the progression curve do not exist.** A nonconstant
`Q`-morphism `C_λ→C_2` would induce a `Q`-isogeny between their Jacobians, which preserves
rank. But the rank is at least 1 for `λ≠2` and 0 for `λ=2`. For fixed gaps, the configuration
curve `Y³−X³=pW³`, `Z³−X³=qW³` has the quotients `E_p`, `E_q` and `E_{q−p}`, which have
positive rank ([literature_sumsets.md](literature_sumsets.md)). Eliminating `W` gives a fourth
quotient, `C_{q/p}`, whose Jacobian is `x³+y³=pq(q−p)`. By the theorem it also has positive
rank. A rank-zero, progression-type quotient that could force a diagonal at smaller height can
therefore only lie in the remaining part of the Jacobian. That part is the genus-two quotients of
[h2_rank.md](h2_rank.md) and [h3_rank.md](h3_rank.md), which depend on the gaps. No uniform
transformation was found.

## 4. Signed and field checks

- **A no-go over `Q(ω)`.** With `ω²+ω+1=0`, the square

  ```text
  (−10)³      (−2+2ω)³    (2−2ω)³
  (4−4ω)³     (−7+ω)³     (−8+ω)³
  (−4+4ω)³    (1−8ω)³     (1−7ω)³
  ```

  has nine distinct entries. Every row and column sums to `−1000`. In grid form, the starts are
  `−1000, −489−168ω, −321+168ω` and the gaps are `297−216ω, 513+216ω`. An independent
  rebuild through the Latin-square arrangement checks the row and column sums. The progression
  lemma holds verbatim over `Q(ω)`: Monsky's Theorem 1.3 gives `x³+y³=2` only with
  `x³=y³=1`. So three distinct cubes of `Q(ω)` in progression must be `−v,0,v`, which fits in
  at most one of three disjoint progressions. Over `Q(ω)`, then, a magic square of distinct
  cubes and a semi-magic square with one magic transversal are impossible, yet semi-magic squares
  exist. The `eisenstein` search finds 120 such (gap pair, start triple) records with roots of
  norm at most 400, many equivalent under symmetry. [Log](../evidence/magic_literature_transfer.eisenstein.log)
  **Consequence:** no argument whose every step remains valid for these `Q(ω)`-points can
  exclude a semi-magic square. This covers linear algebra plus the progression lemma, and any
  rational map defined over `Q(ω)` that preserves distinctness and sends semi-magic grids to grids
  with a magic diagonal. Eisenstein descent is not excluded as a tool. Only a descent that would
  also apply verbatim to these points is excluded. A proof over `Q` must use some step that fails
  for them: the real place (order and positivity), complex-conjugation invariance of the
  entries, or Mordell–Weil data over `Q` rather than over `K`. The signed searches suggest that
  signs alone still give no `Q`-grids. [eisenstein_rationality.md](eisenstein_rationality.md)
  sharpens which of these the examples violate.
- **Positivity is not what the magic proof uses.** The lemma holds over `Z` with signs, apart
  from `(−a³,0,a³)`, which can occur in at most one of the three disjoint progressions. It also
  holds over `Q(ω)` (Monsky). The signed search in [literature_sumsets.md](literature_sumsets.md)
  reaches nonzero roots of absolute value at most 12,000. To cover zero roots as well,
  [magic_literature_transfer.cpp](../evidence/magic_literature_transfer.cpp) searches all roots in
  `[−8000,8000]`, zero included. It finds no gap pair attained at three starts, even allowing
  overlaps. Its control on first powers finds grids.
  [Log](../evidence/magic_literature_transfer.signed.log)
- **Not checked.** Four-cell zero-sum hypotheses give diagonal cubic surfaces through
  `(1:1:1:1)`. Smooth cubic surfaces with a rational point are unirational, so no
  single-relation obstruction is expected; this was not checked case by case. Nor did I look for
  a parametric family behind the `Q(ω)` grids. Four of the nine entries in the example come in
  `±` pairs.

## Reproduce

```text
python3 -B magic_literature_transfer.py supports
python3 -B magic_literature_transfer.py ap
python3 -B magic_literature_transfer.py identity
python3 -B magic_literature_transfer.py eisenstein 400
python3 -m venv /tmp/mltvenv && /tmp/mltvenv/bin/pip install cypari2
/tmp/mltvenv/bin/python -B magic_literature_transfer.py ranks
c++ -std=c++17 -O3 -o /tmp/mlt-signed magic_literature_transfer.cpp
/tmp/mlt-signed 6 1 && /tmp/mlt-signed 8000
```

Logs: [supports](../evidence/magic_literature_transfer.supports.log) ·
[AP types and identity](../evidence/magic_literature_transfer.ap.log) ·
[ranks](../evidence/magic_literature_transfer.ranks.log) · [signed](../evidence/magic_literature_transfer.signed.log) ·
[Eisenstein](../evidence/magic_literature_transfer.eisenstein.log)
