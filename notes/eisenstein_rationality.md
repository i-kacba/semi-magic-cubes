# Rationality in the `Q(ω)` examples

**Outcome.** Up to symmetry, the small Eisenstein grids of
[magic_literature_transfer.md](magic_literature_transfer.md#4-signed-and-field-checks) fall into
11 classes. Eight are rational points of *Galois-twisted forms* of the very same `Q`-variety. In
each of them complex conjugation acts on the square as a permutation of its cells, so the magic sum
is rational, and one, two or three cells are rational cubes. Only the untwisted form, which is the
target, has no known point. A short proposition shows that conjugation invariance together with
`Q`-proportional gaps on both axes forces a rational grid. So a grid with rational gaps and an
irrational base must be non-invariant. None was found. The sharpest per-candidate consequence is
a three-row counterexample to the twisted version of SF2 for one explicit non-split gap pair. A
per-candidate proof must therefore use that both gaps are rational individually. No witness over
`Q` and no proof.

Notation: `K=Q(ω)`, `ω²+ω+1=0`; grid `v[i][j]=A_i+B_j` as in [README.md](README.md). Grid
lines are the original square's transversals, and grid transversals are its rows and columns.

## 1. Classification

`eisenstein_rationality.py classify 1500` enumerates all grids of nine distinct cubes of
integral roots of norm at most 1500. There are 480 records, which form 80 distinct grids. It
reduces them by row and column permutations, transposition, complex conjugation and homotheties
`v↦c³v` with `c∈K*`. These homotheties include all rational ones and `−1`.
`extend 1500` shows every one of the 80 grids is maximal: none extends to a 3×4 grid.
[Log](../evidence/eisenstein_rationality.classify.log) · [extension log](../evidence/eisenstein_rationality.extend.log)

| type | Galois action on cells (`conj(v)=s(v)` after homothety) | rational cells | classes |
|---|---|---|---|
| a | fixes one grid line, swaps the two parallel lines | a grid line: three rational cubes on an original broken diagonal; gaps on that axis rational | 2 |
| b | swaps two rows and two columns | one cell | 3 |
| c | transposition (swaps the axes) | a grid transversal: an original row or column of three rational cubes | 3 |
| none | `conj(v)` is not equivalent to `v` | — | 3 |

`G=S₃≀Z/2` has four conjugacy classes of involutions: the identity, `a`, `b` and `c`. Every
twisted class has a trivial plain stabilizer, so its twisting element is a unique involution. Its
cocycle `μ`, defined by `conj(v)=μ·s(v)`, is a cube of `K` in all eight cases. A homothety
therefore makes `conj(v)=s(v)` exactly, and the script asserts this cell by cell. The magic sum is
`G`-invariant, so it is rational in all eight, and the log records each value. No class has its
four axial gaps pairwise proportional over `Q`.

Smallest representative of each type (cube roots shown):

```text
a: (−12−2ω)  (−10+2ω)  (−2)        c: (−15−9ω)  (−20−10ω)  (−6)
   (−16−15ω) (−15−16ω) (17ω²)         (−10−17ω) (−6−6ω)    (−10−20ω)
   (−10−4ω)  (−6+4ω)   (10ω²)         (−12−12ω) (−17−10ω)  (−9−15ω)

b: (−15−9ω)  (−20−10ω) (−15−6ω)
   (−6)      (−17−7ω)  (−12)
   (−12−12ω) (−17−10ω) (−6−6ω)
```

## 2. Twisted forms

Let `X⊂P⁸` be the semi-magic cube variety over `Q`, with `G` acting on the cells. Every
involution `s∈G` defines a twisted form `X_s` over `Q`. Its rational points are the `K`-points
`v` with `conj(v)=s(v)`. The target is `X_id(Q)`, with nine distinct nonzero coordinates. The
classes above are rational points of `X_a`, `X_b` and `X_c` whose cube roots have norm at most
1500. Positive searches up to `(10⁶)³` and signed searches up to root 12,000 have found none on
`X_id`. All four forms are isomorphic over `K`. Any proof
must therefore use the trivial Galois action on cells, and not only the geometry of `X` or the
existence of rational structure.

## 3. A per-candidate counterexample to twisted SF2

In type `a` with column 2 fixed, row `i` is `(c_i³+β, c_i³+β̄, c_i³)` with `c_i∈Q` and
`β∈K∖Q`. The rows are rational, and the gap pair `{β,β̄}` is Galois-stable but not split. Take
`β=−1584−720ω`. Then

```text
T(β) = {t∈Q : t∈Q³, t+β∈K³} ⊇ {−8, 1000, 4913}
     (−2)³+β = (−12−2ω)³,   10³+β = (−10−4ω)³,   17³+β = (−16−15ω)³.
```

`tbeta` finds exactly these three rational `c` with `|c|≤60` (roots with coordinates in
`[−60,60]`). Equivalently, the `Q`-form `D_β`
of the genus-10 gap curve `C_{β,β̄}` (Galois swapping its `Y` and `Z` coordinates) has at least three
affine rational points with distinct `X³`. Conjecture SF2 in
[literature_sumsets.md](literature_sumsets.md) asks for at most two rows when both gaps are
rational. Its natural extension to a Galois-stable gap pair is false at this single explicit
candidate. A per-candidate argument for a rational pair `(p,q)` must therefore use that `p` and
`q` are *individually* rational. It cannot rest only on the genus-10 geometry, local
conditions, or bounds that hold uniformly over `Q`-forms of the family. `D_β` is also a positive
control for per-candidate sieves: every local test must pass on it.

## 4. Rational gaps force a rational grid, under invariance

**Proposition.** Let `v` be a grid of nine distinct cubes of `K` with `conj(v)=μ·s(v)` for some
`s∈G` and `μ∈K*`. Suppose its four axial gaps lie in `γQ` for one `γ∈K*`. Then `v` is
homothetic to a grid of rational cubes.

*Proof.* First suppose `s=(σ,τ)` without transposition. Subtracting the equations for two
rows gives `conj(A_i−A_k)=μ(A_{σi}−A_{σk})`. Write `A_i−A_k=γa_{ik}` with `a_{ik}∈Q`.
Then `a_{ik}=ρ·a_{σi,σk}` for the rational constant `ρ=μγ/γ̄`. An affine map
`x↦ρx+const` sends the three distinct points `A_i` onto themselves. A finite set forces
`|ρ|=1`. If `ρ=1`, then `σ=id`. If `ρ=−1`, `σ` fixes a midpoint, so every grid column is an
arithmetic progression of distinct `K`-cubes. Monsky's Theorem 1.3 allows only `(−u,0,u)`, and
there is only one zero, so this is a contradiction. Likewise `τ=id`, so `conj(v)=μv` with
`μ=γ̄/γ`, and every `v_{ij}/γ` is rational. Dividing by the cube `v_{00}` gives rational
values that are cubes in `K`. Rational cubes of `K` are rational cubes: if `x=r³` with `r∈K`,
then `x²=N(r)³`, so `x` is a cube.

Now suppose `s` involves the transposition, `conj(v_{ij})=μv_{πj,π′i}`. Row and column
differences give `a=ρ·b∘π′` and `b=ρ·a∘π`, hence `a=ρ²·a∘(ππ′)`, so `ρ²=1`. If `ρ=1`, then
`v_{i,π′k}` is symmetric in `i,k`, which repeats an entry. If `ρ=−1`, the three cells
`(i,π′i)` are equal. ∎

So a grid with rational gaps on both axes and an irrational base is *never* invariant. Its nine
cubes share one nonzero `ω`-coefficient `k=3xy(x−y)`, where `x+yω` is a root. Equivalently, it
is a non-invariant 3×3×2 box `{v, v̄=v−k(1+2ω)}` of `K`-cubes. For fixed rational gaps
`(p,q)`, its rows are six non-real points of the `Q`-curve `C_{p,q}` with `Im(X³)=±k`. Two
searches found nothing ([log](../evidence/eisenstein_rationality.realgap.log)):

- All integral roots with `|x|,|y|≤200`: no value of `k` has more than 10 distinct cubes.
- For the twelve smallest `m≤600` with rank at least 2, the curve
  `xy(x−y)=m≅y²=x³+16m²` was sampled with generator coefficients in `[−4,4]` (80 real parts
  each). Not even one gap had three starts.

The real parts are the image of the elliptic curve under a degree-9 map, and nothing in this
structure gave a shortcut. The case where rational gaps do not imply a rational base remains
open. It is a problem of the same type as the target.

## 5. What a proof over `Q` must use

- **Not enough.** Each of these is satisfied by a found `K`-grid:
  - a rational magic sum together with an original row of rational cubes (type c);
  - a rational original broken diagonal with rational gaps on its axis (type a);
  - Galois stability of a gap pair as a set (§3);
  - any argument whose every step is valid for points of `X_a`, `X_b` or `X_c`.
- **Enough to land in `Q`.** Conjugation invariance plus `Q`-proportional gaps on both axes
  (§4). The remaining gap between "rational gaps" and "rational grid" is the non-invariant
  common-imaginary-part case, for which no example is known.
- **Still legitimate.** Eisenstein descent is a valid tool. What is excluded is only a descent
  whose steps would also go through for these points, for example one that never uses that both
  gaps are rational, or that the base is rational.

## Not done

- A parametric family behind the twisted classes. Nothing seen so far points to a `Q`-descent
  obstruction, so the search was not pursued.
- Cocycles `μ` that are not cubes, which give further twisted forms; none occurred.
- Other quadratic fields.
- An explanation of the three non-invariant classes.

## Reproduce

```text
python3 -B eisenstein_rationality.py classify 1500
python3 -B eisenstein_rationality.py tbeta
python3 -B eisenstein_rationality.py extend 1500
python3 -B eisenstein_rationality.py realgap 200
/tmp/mltvenv/bin/python -B eisenstein_rationality.py realgap-elliptic 600 4
```
