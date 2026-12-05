# The Mordell curve of a 3×3 additive grid of cubes

Working note, 2 December 2026. Status of each item is marked: **checked** (exact computation or
short proof below), **derived** (hand derivation, not yet independently verified), **conjectural**.
Nothing here is formalized.

## Setting

A 3×3 semi-magic square of nine distinct positive cubes is equivalent to an additive grid
`g[i][j]^3 = P_i − Q_j` (i, j ∈ {0,1,2}) with all `P_i > Q_j`. Put

    f(T) = ∏ (T − P_i),   g(T) = ∏ (T − Q_j),   h(T) = g(T) − f(T) = S·T² − E2·T + E3,
    S = e1(P) − e1(Q)  (the magic sum),  E2 = e2(P) − e2(Q),  E3 = e3(P) − e3(Q),
    Δ_h = E2² − 4·S·E3,   line products  v_i = ∏_j g[i][j],  w_j = ∏_i g[i][j].

## 1. The curve and its six integral points (checked)

`h(P_i) = g(P_i) = v_i³` and `h(Q_j) = −f(Q_j) = w_j³`. With `X = 4S·y`, `Y = 4S(2S·T − E2)` the curve
`y³ = h(T)` becomes

    E_K :  Y² = X³ + K,   K = 16·S²·Δ_h,

with six integral points, one per line of the grid:

    A_i = (4S·v_i, 4S(2S·P_i − E2)),    B_j = (4S·w_j, 4S(2S·Q_j − E2)).

Equivalently `m² − 4S·v³ = Δ_h` has the six solutions `(m, v) = (2S·T_σ − E2, line product)`.
Cells are differences of ordinates: `Y(A_i) − Y(B_j) = 8S²·g[i][j]³`.
Only the product conditions (`g(P_i)`, `f(Q_j)` cubes) are needed for the points to be rational; in an
eight-cube grid four of the six points are rational. Scripts: `mordell.py`, `classes.py`.

- Both signs of `Δ_h` occur (143 negative, 257 positive among 400 eight-cube grids).
- No universal Z-linear relation with coefficients in [−2,2] holds among the six points
  (random data over F_p, `relations.py`). Consistent with the six sections
  `T = P_i, y = t·v_i` and `T = Q_j, y = s·w_j` of the K3 surface `y³ = t³·g(T) − s³·f(T)` being
  pairwise disjoint (geometric height matrix 2(I+J), rank 5).

## 2. Dictionary (derived; first item checked on one example)

- Denominators: `X(A_i − B_j)` has denominator `d²` with `d = g[i][j]` up to primes dividing `6·S·Δ_h`
  and common factors of the grid. (Example in the manuscript: d·37·2^k = g.)
  Reason: at a prime p | g[i][j], both A_i and B_j reduce to the 3-torsion point X = 0, and
  `Y_A − Y_B = W(A−B)·N(W(A−ωB))` with all three factors equal.
- `W((1−ω)A_i) = 4S·v_i`, `W(A_i + B_j)·g[i][j] = 4S·(w_j − v_i)` (up to bad primes).
- At primes p ∥ S all six points reduce to the same non-identity component.
- 3-descent: with `ρ` a root of `h` and `F = Q(√Δ_h)`, the class of the point over `T_σ` in
  `E_K(Q)/φ̂(E'(Q)) ↪ F*/F*³` is `[2S(T_σ − ρ)]`, and `N(T_σ − ρ) = (line product)³/S`.
  So `α_i = P_i − ρ`, `β_j = Q_j − ρ` satisfy `α_i − β_j = g[i][j]³` and have norms `v_i³/S`, `w_j³/S`.
- Exact identity `∏_i (P_i − ρ) = ∏_j (Q_j − ρ)` (because `f(ρ) = g(ρ)`), hence
  `δ(A_0)+δ(A_1)+δ(A_2) = δ(B_0)+δ(B_1)+δ(B_2)`: the point `ΣA_i − ΣB_j` lies in `φ̂(E'_K(Q))`.
- Ideal form: `(2S(T_σ − ρ)) = 𝔖·𝔠_σ³` with `N(𝔠_σ) = ` line product, and `𝔠_{A_i} = ∏_j 𝔤_ij`,
  `𝔠_{B_j} = ∏_i 𝔤_ij` for ideals `𝔤_ij` of norm `g[i][j]`.

## 3. Gap lemma (corrected after independent verification)

The first version of this section claimed an absolute constant. That is false; see
`foundations/REPORT.md`, §3, which has the proofs and explicit counterexamples. Correct statements:

- The descent representative is `4S·μ_T` with `μ_T = 2S(T − ρ)`; the factor matters for trivial and
  inverse classes.
- Write `Δ_h = q²·d` with `d` squarefree and `N = v_σ·v_τ`. If two line points have the same class,
  there is an algebraic integer `γ = (r + b√d)/2` of norm `N` with
  `T_σ − T_τ = (b/q)(3N + d·b²)`, `b ≠ 0`.
  - `Δ_h > 0`: `|T_σ − T_τ| > 3N/q`.
  - `Δ_h < 0`: `|T_σ − T_τ|/N = (|b|/q)·|3 − 4 sin²θ|`, `θ = arg γ`; with the principal branch and
    both `m` of the same sign the bound is `2N/q`; branch-free bound `min(N/q, √(2N/|Δ_h|))`.
- Positive grids satisfy `|T_σ − T_τ| < v_σ·v_τ` for every pair of lines (proved for same-axis and
  cross pairs).
- Hence: for squarefree `Δ_h > 0` no two lines share a class. In general a shared class forces a
  square factor `q > 3·v_σ·v_τ/|T_σ − T_τ|` of the discriminant (on the eight-cube data that means
  `q > 10⁶`). The loss is real: the lattice is that of the maximal order, not of the order of
  discriminant `Δ_h`, and same class does not mean the same integral cubic form.
- Opposite classes: the test uses the reflected parameter and can pick up a denominator from `S`.
- Data (exact tests): on 400 eight-cube grids all four available classes are nonzero and
  independent (span of dimension 4). One control has a certified trivial class group with four
  independent classes, so class-group 3-rank bounds do not follow from the class span alone; the
  valuation map at bad primes and units must be subtracted.
- A point of trivial class is `φ̂(R)` and has height `3·ĥ(R)`; Voutier–Yabuta bound `ĥ(R)` below
  logarithmically in the sixth-power-free parameter. This is scale-invariant and does not by itself
  give a gap that is linear in `T`.

Other corrections from the verification: `d(A_i − B_j)` equals the cell root only away from primes
dividing `2·Δ_h` (exact equality in 13 of 1600 cases); the common component at `p ∥ S` needs `p ≥ 5`
and `p ∤ E2`; the ideal dictionary holds at good primes only.

## 4. What is open

The framework gives one elliptic curve that sees all nine cells and both axes, and a tool that is
uniform over all grids (canonical height lower bounds on Mordell curves, cubic Thue gap principles).
Missing: a forced coincidence. Any mechanism that puts two small points of `⟨A_i, B_j⟩` into one class,
or produces a point of trivial class with small predicted height, yields a contradiction.
