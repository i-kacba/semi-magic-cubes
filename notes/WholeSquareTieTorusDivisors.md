# The divisor step on a coset of the tie torus

On `E_D : x³ + D y² = 1` put `Y = √D·y`. Then `Y² = 1 − x³`, or `Y² = X³ + 1` with `X = −x`. Put `t = (1+Y)/(1−Y)`. The tie relation `w₀+w₁+w₂+D·w₀w₁w₂ = 0` is `t(P₀)t(P₁)t(P₂) = 1`, since `∏(1+Yᵢ) − ∏(1−Yᵢ) = 2(Y₀+Y₁+Y₂+Y₀Y₁Y₂)`. This note covers the divisor argument for a positive-dimensional coset of `E³` inside this surface. The Lean file proves it on an abstract abelian group with explicit inputs. [Lean](../lean/WholeSquareTieTorusDivisors.lean) · [Kernel](../evidence/WholeSquareTieTorusDivisors.kernel.log)

## Checked statement

`three_translations` takes the following inputs.

- `G` is an abelian group with `MultiplicationData G` from [WholeSquareMixedCubicDivisors](../lean/WholeSquareMixedCubicDivisors.lean). Each `[n]` with `n > 0` is surjective, and `G[n]` is finite of order `n²`.
- `A ∈ G` satisfies `3A = 0` and `A ≠ 0`.
- `c : Fin 3 → G` and `m : Fin 3 → ℤ` describe a curve `Q ↦ (cᵢ + mᵢQ)`.
- `hdiv : ∀ Q, ∑ᵢ ord A cᵢ mᵢ Q = 0`, where `ord A c m Q = [c+mQ = −A] − [c+mQ = A]`.

Under these inputs, some `mᵢ = 0`, or `m₀ = m₁ = m₂` and `(c₁, c₂)` is `(c₀−A, c₀+A)` or `(c₀+A, c₀−A)`. In the second case each point of the curve is a triangle `(P, P∓A, P±A)`.

`translations_balanced` gives the converse at the divisor level for both orientations. Thus neither alternative can be dropped.

## Proof

1. **Top level.** Let `M = max |mᵢ|`, with every `mᵢ ≠ 0`. A fibre with `|mᵢ| = M` is constant on each coset `Q + G[M]` (`ord_add_torsion`). Suppose the top-level sum is positive at `Q`. Then every point of `Q + G[M]` lies on a pole fibre `c_j + m_jQ' = A` with `|m_j| < M`. On that coset such a fibre is empty or a translate of `G[M] ∩ G[|m_j|] = G[gcd]` (`common_kernel`). Since `gcd` is a proper divisor of `M`, `4·gcd² ≤ M²` (`quarter_fibre`). Three such fibres give `4M² ≤ 3M²`, which is impossible (`top_nonpos`). The case `A ↦ −A` gives the other sign (`top_balanced`).
2. **Levels one and two.** A lone fibre with `m ≠ 0` has a zero (`exists_ord_one`, using `A ≠ −A`). If one or two fibres are at the top, either the top part or the lower part is a single fibre with zero divisor. This is impossible, so `|m₀| = |m₁| = |m₂| = M`.
3. **Level three.** Write `mᵢ = εᵢM` with `εᵢ = ±1`. Fibre `i` then depends only on `u = M·Q`. Its zero is `zᵢ = εᵢ(−A−cᵢ)` and its pole is `pᵢ = εᵢ(A−cᵢ)` (`ord_of_sign`). Here `zᵢ ≠ pᵢ`, and `[M]` is surjective. Three zeros cancel three poles only through a cyclic derangement (`three_cycle`). Summing the cycle gives `(ε₀+ε₁+ε₂)·2A = 0`. A mixed sign would force `2A = 0`, and then `A = 0`. So all signs agree, and the two cycles give the two orientations (`cycle_translations`).

## Independent checks

- **Divisor of t.** `(1+Y)(1−Y) = x³`. So `1+Y` vanishes only at `−A = (0,−1)`, to order `3·ord(x) = 3`. The function `1−Y` vanishes only at `A`. Both have a triple pole at `O`, and `t(O) = −1`. Hence `div t = 3(−A) − 3(A)`. The flexes satisfy `2A = −A`. For `mᵢ ≠ 0`, the map `cᵢ + [mᵢ]` is étale in characteristic 0, so its pullback multiplies orders by one at each point of a fibre. That gives `hdiv` as one third of the order of the product.
- **The triangle is a genuine component.** At 1002 random points of `Y² = 1 − x³` over `F_p` with `p = 10⁹+7`, `t(P)·t(P+A)·t(P−A) = 1` holds identically. The same points satisfy `x(P+A) + x(P−A) = −4/x(P)²`. Hence the coset `{(P, P+A, P−A)}` lies in the surface over `ℚ̄`. Only the real lemma on positive abscissas can remove it.
- **Signs.** An exponent `−1` uses `t(−P) = 1/t(P)`, because negation is `Y ↦ −Y`. `ord_neg` gives `ord A (−c) (−m) Q = −ord A c m Q`, so it moves into `(cᵢ, mᵢ)`. After this, the multipliers agree *with sign*. The original multipliers then agree up to sign, and the triangle is formed by `eᵢRᵢ`. Since `x(−R) = x(R)`, the abscissas are `x(P), x(P∓A), x(P±A)` in both orientations. The orientations are exchanged by `√D ↦ −√D` in the `(x,y)` model.
- **From the direction to the coset.** Work on `E_D` itself, where `A = (0, 1/√D)`. Faltings gives `X(ℚ) ∩ Γ` as a finite union of `γ + (B ∩ Γ)` with `γ + B ⊆ X`. Here `Γ = E_D(ℚ)³` and `B ∩ Γ` is dense in `B`. Galois fixes `Γ`, so `B` is defined over `ℚ`. An automorphism `τ` that moves `√−3` acts on `Hom(E_D,E_D³) ⊗ ℚ = K³`, with `K = ℚ(√−3)`, by coordinatewise conjugation. A conjugation-stable `K`-subspace is spanned by its `ℚ`-points. Hence `B` contains `Q ↦ (m₀Q, m₁Q, m₂Q)` with `m ∈ ℤ³`. If no projection of `B` vanishes, avoiding finitely many hyperplanes gives every `mᵢ ≠ 0`. For any rational point `γ'` of the coset, the curve `γ' + (mᵢQ)` lies in `X`. On it the polynomial relation gives `∏(1+Yᵢ) = ∏(1−Yᵢ)`. Each `1−Yᵢ` is nonconstant, so the product of the `t`s is identically `1`, which gives `hdiv`. The surface also contains boundary cosets such as `{A}×{−A}×E`. They have constant projections, which `projectionCover` accepts.
- **Rational triangles for nonsquare D.** For `D ∉ ℚ×²`, the conjugation `σ : √D ↦ −√D` fixes `E_D(ℚ)` and sends `A = (0, 1/√D)` to `−A`. If `P₁ = P₀ + A` with both points rational, applying `σ` gives `P₁ = P₀ − A`, hence `2A = 0`. So for nonsquare `D` the triangle alternative has no rational points at all. The real lemma is uniform and needs no case split. This remark does not use any rank-zero input.

## Inputs that remain written

The Lean proof is complete for the abstract group. The following inputs are written rather than formalized: `MultiplicationData` for `E(ℚ̄)`, `div t` and the étale pullback, Faltings' theorem, and the Galois descent to an integer direction.

## Index

| Declaration | Content |
| --- | --- |
| `ord` | One third of the order of `t ∘ (c + [m])` at `Q` |
| `ord_neg`, `ord_neg_point`, `ord_add_torsion` | Exponent sign, `A ↦ −A`, `G[m]`-periodicity |
| `exists_ord_one` | A nonconstant fibre has a zero |
| `quarter_fibre` | A smaller fibre meets a `G[M]` coset in at most `M²/4` points |
| `top_nonpos`, `top_balanced` | The top level of a zero divisor with at most three fibres is balanced |
| `three_cycle` | Three zero–pole pairs cancel only as a 3-cycle |
| `ord_of_sign`, `cycle_translations` | The top fibres see `M·Q`, equal signs, `c` differs by `±A` |
| `three_translations` | Main step: a constant projection or `(P, P∓A, P±A)` with equal `m` |
| `translations_balanced` | Both triangles have zero divisor |
