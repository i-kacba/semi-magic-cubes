# The two-line bound is a bound on the sextic class and on two cofactors

Status tags: **PRIOR** (already in this project or in the side-group reports), **DERIVED** (hand derivation in this note, not formalized), **LITERATURE**, **OPEN**.

No absolute bound `B` with `H₁H₂ ≤ B` was obtained. The target is equivalent to finiteness of primitive grids, and every mechanism examined stops at the same point: nothing bounds the sixth-power-free class of the Heron discriminant uniformly over grids. This note records a sharper form of the two-line inequality, an exact formula for the gap in it, a proof that a grid of nine distinct cubes has at most one orientation with a primitive reconstruction table, qualitative finiteness of the grids with bounded table content at two orientations of one axis, the exact shape of the missing inequality, and where each attempted mechanism stops. The new claims in this note are hand derivations.

## Setting

`g` is a primitive labelled grid of nine distinct positive integer roots in the original square order, `Z` its largest root. An admissible orientation fixes an axis and a shared row 0. Put

```
g_0j·g_1j = c₁·a_j,   g_0j·g_2j = c₂·b_j      (j = 0, 1, 2),
```

with `c₁, c₂` the gcds, so `a`, `b` are primitive, and `H₁ = max a_j`, `H₂ = max b_j`. The Heron form is `F(x) = 2Σx_j⁶ − (Σx_j³)²`, and `D = F(g_0j·g_1j)` is the common Heron discriminant of the grid.

Prior results used:

- **PRIOR.** `D` is the same for all six lines, `D ≠ 0`, and `|F(x)| ≤ 3·max(x)⁶` for nonnegative `x`. [WholeSquareHeronLineScales.lean](../lean/WholeSquareHeronLineScales.lean)
- **PRIOR.** `common_scale_height`: if `g_0j·g_1j = δ·A_j` and `g_0j·g_2j = δ·B_j` with one common `δ > 0` and `A_j, B_j ≤ M`, then `Z³ < 4M⁶`. `projective_pair_height`: `Z³ < 12(H₁H₂)⁶`. [WholeSquareHeronTwoLineHeight.md](WholeSquareHeronTwoLineHeight.md)
- **PRIOR.** For each sextic class only finitely many primitive grids have `D` in that class. The proof uses Faltings and is not effective. [WholeSquareHeronFixedTwist.md](WholeSquareHeronFixedTwist.md)
- **PRIOR.** Finiteness of all grids is equivalent to a finite set of primes carrying every exponent of `D` that is not divisible by six. [WholeSquareHeronGlobalMenu.md](WholeSquareHeronGlobalMenu.md)

## A sharper two-line inequality

Write `D = d·u⁶` with `d` sixth-power-free and signed, and `u ≥ 1`.

**DERIVED.** For every grid and every admissible orientation:

```
(1)  c₁ | u and c₂ | u.   Put f_i = u/c_i.   Then F(a) = d·f₁⁶ and F(b) = d·f₂⁶.
(2)  |d|·f_i⁶ ≤ 3·H_i⁶,   hence   |d|·(f₁f₂)³ ≤ 3·(H₁H₂)³.
(3)  Z³ < 4·max(f₂H₁, f₁H₂)⁶.
(4)  |d|·Z³ < 12·(H₁H₂)⁶.
(5)  H₁H₂ ≤ Z⁴/(c₁c₂) = Z⁴·f₁f₂/u².
```

*Proof.* `F` is homogeneous of degree six, so `D = c₁⁶F(a) = c₂⁶F(b)`. For a prime `p`, `6v_p(c₁) ≤ v_p(d) + 6v_p(u) ≤ 5 + 6v_p(u)`, so `v_p(c₁) ≤ v_p(u)`. This gives (1). The bound `|F(a)| ≤ 3H₁⁶` gives (2). Let `δ = gcd(c₁, c₂)`. Then `c₁c₂/δ = lcm(c₁, c₂)` divides `u`, so `c₁/δ` divides `u/c₂ = f₂` and `c₂/δ` divides `f₁`. Hence `A_j = (c₁/δ)a_j ≤ f₂H₁` and `B_j = (c₂/δ)b_j ≤ f₁H₂`, and `common_scale_height` gives (3). By (2), `(f₂H₁)⁶ ≤ 3(H₁H₂)⁶/|d|`, and the same holds for `f₁H₂`. This gives (4). Finally `c_iH_i` is the largest of three products of two roots, which gives (5). ∎

Line (4) improves `Z³ < 12(H₁H₂)⁶` by the factor `|d|`. Lines (2) and (5) bracket the target:

```
(|d|/3)^(1/3)·f₁f₂  ≤  H₁H₂  ≤  Z⁴·f₁f₂/u².
```

So `H₁H₂ ≤ B` forces `|d| ≤ 3B³`, `f₁f₂ ≤ B·(3/|d|)^(1/3)` and `Z³ < 12B⁶/|d|`. The class `d` is an invariant of the grid and does not depend on the orientation. The freedom to choose the pair of lines acts only on the two cofactors `f₁, f₂`.

## The gap between `H₁H₂` and `|d|^(1/6)·Z^(1/2)` is exact

Fix one orientation. Put `m_i = max_j g_0j·g_ij` for `i = 1, 2`, `δ = gcd(c₁, c₂)`, `P = g_00·g_01·g_02`, and

```
k = P/δ²,      ν = u/lcm(c₁, c₂),      Σ = (m₁m₂)⁶ / (|D|·P³·Z³).
```

The reconstruction table of the two-line note has rows `e_k·e_l`, `A_j·e_j`, `B_j·e_j` with `e_j = g_0k·g_0l/δ`, `A_j = g_0j·g_1j/δ`, `B_j = g_0j·g_2j/δ`.

**DERIVED.**

```
(6)  k and ν are positive integers. The table is k times the grid, and k is the gcd of its nine entries.
(7)  k³·Z³ < 4·max(A_j, B_j)⁶.
(8)  (H₁H₂)⁶ = Σ·ν⁶·k³·|d|·Z³.
(9)  Σ > 1/12.
```

*Proof.* `δ² | P` and `δ²·table = P·grid` are the prior primitive cancellation and balance steps, and the grid is primitive. `lcm(c₁, c₂) | u` by (1). This gives (6). In the prior proof every table entry has cube below `4·max(A_j, B_j)⁶`, and the largest table entry is `k·Z`. This gives (7). For (8), `H₁H₂ = m₁m₂/(c₁c₂)` and `c₁c₂ = δ·lcm(c₁, c₂) = δ·u/ν`, so `(c₁c₂)⁶ = δ⁶·|D|/(|d|·ν⁶)`, and `P³/δ⁶ = k³`. For (9), multiply (7) by `δ⁶` to get `P³Z³ < 4·max(m₁, m₂)⁶`, and use `|D| ≤ 3·min(m₁, m₂)⁶`. ∎

`Σ` depends only on the real shape of the grid. Line (4) is (8) with `Σ > 1/12`, `ν ≥ 1` and `k ≥ 1`. So with `M(g)` the least value of `H₁H₂` over the six orientations,

```
M(g)⁶ = |d|·Z³·min over orientations of Σ·ν⁶·k³.
```

**DERIVED.** A saving `M(g) ≤ K·|d|^(1/6)·Z^(1/2−ε)` for all grids, combined with (4), gives `Z^(6ε) < 12K⁶`. So it would bound `Z`, which is its purpose. By (8) the saving at a grid is the statement `Σ·ν⁶·k³ ≤ K⁶·Z^(−6ε)` at some orientation, and by (9) no grid with `Z^(6ε) ≥ 12K⁶` satisfies it. Proving the saving for all grids is therefore the same task as proving that no grid exceeds that threshold. Formula (8) shows what a proof has to control: the shape factor and the two integers `ν` and `k` at one orientation.

An upper bound for `M(g)` is an upper bound for `Σ·ν⁶·k³` at one orientation, that is, a lower bound for the common factors `δ` and `lcm(c₁, c₂)`. A nonzero integer `N` with a divisor `Q` gives `Q ≤ |N|`. Applied to the differences that nine distinct roots keep nonzero, this bounds common factors from above. For example `δ = gcd_j(g_0j·h_j)`, where `h_j` is the gcd of the four neighbours of cell `(0, j)` in its row and column, and `h_j` divides every difference of two neighbours. So `k ≥ g_0k·g_0l/(g_0j·Δ_j²)` with `Δ_j` the least such difference. This strengthens (4) when `g_0j·Δ_j² < g_0k·g_0l` for some `j`. It raises the lower bound and gives no upper bound for `M(g)`.

## A three-value family with `k = 1` at every orientation

**DERIVED.** Let `e₀ < e₁ < e₂` be pairwise coprime and put `X = e₁e₂`, `Y = e₀e₂`, `W = e₀e₁`. The square with rows `(X, Y, W)`, `(W, X, Y)`, `(Y, W, X)` is a primitive positive semi-magic square of cubes with three distinct roots. For the shared first row the two triples are `e₀e₁e₂·(e₁, e₂, e₀)` and `e₀e₁e₂·(e₂, e₀, e₁)`. So `c₁ = c₂ = δ = e₀e₁e₂`, `P = δ²`, `k = 1`, `H₁ = H₂ = e₂`, `Z = e₁e₂` and `D = δ⁶·F(e₀, e₁, e₂)`. Here `F(e) ≠ 0`: a vanishing factor `±e₀^(3/2) ± e₁^(3/2) ± e₂^(3/2)` would make the coprime `e_j` squares and give a solution of Fermat's equation for exponent three. The same holds at all six orientations. Hence, with `ν⁶` the sixth-power part of `F(e)`,

```
(H₁H₂)⁶ / (|d|·Z³) = Σ·ν⁶,      Σ = e₂⁹/(|F(e)|·e₁³).
```

So on this family the factor `k³` of (8) is 1 at every orientation, and `Σ` is bounded when `e₁/e₂` and `|F(e)|/e₂⁶` stay away from zero. Inequality (4) is attained up to that bounded factor on the members with `F(e)` sixth-power-free. This holds for `e = (1, 2, 3)` and `(2, 3, 5)`, where `F(e) = 292 = 2²·73` and `7236 = 2²·3³·67` and the quotient is `19683/2336` and `1953125/195372`. An infinite sequence of such members with bounded shape was not proved here. What is proved is that `k` cannot be improved in (8) without using that the nine roots are distinct.

## Nine distinct cubes: at most one orientation has a primitive table

Call an orientation *efficient* if `k = 1`. Write `R_i` and `C_j` for the products of the roots in row `i` and in column `j`.

**DERIVED.** In a grid of nine distinct cubes no row product equals a column product, and `ΣR_i³ = ΣC_j³`.

*Proof.* If `R_i = C_j`, divide by `g_ij`. The two other roots of row `i` and the two other roots of column `j` then have equal products. Their cubes have the same sum `S − g_ij³` and the same product, so they are the same unordered pair, and two cells are equal. For the second claim, the additive table `u` with `g = square(u)` has rank at most two, so `det(u³) = 0`. With the project's cell permutation the rows of the square are the even transversals of `u` and the columns the odd ones. ∎

**DERIVED.** A primitive grid of nine distinct positive cubes has at most one efficient orientation among its six.

*Proof.* Let the orientation with shared row 0 be efficient. Then the grid is its table: `g_0j = e_k·e_l`, `g_1j = A_j·e_j`, `g_2j = B_j·e_j`. The `e_j` are pairwise coprime: a prime dividing two of them divides row 0 and four more entries, then `S ≡ 0` modulo its cube, and the two remaining entries are divisible by it through the sums of rows 1 and 2. This contradicts primitivity.

*Shared row 1 also efficient.* Then `g_1j = ε_k·ε_l` with pairwise coprime `ε`, and `ε_j` divides `g_0j` and `g_2j`. So `e_j | ε_k·ε_l` and `ε_j | e_k·e_l`. A prime dividing `e_a` divides exactly one `ε_b`, to the same power, so `e₀e₁e₂ = ε₀ε₁ε₂` and `R₀ = R₁`. Also `e_j` and `ε_j` are coprime and both divide `g_2j`, so `g_2j = t_j·e_j·ε_j` with integers `t_j ≥ 1`. Then `C_j = t_j·R₀` and `R₂ = t₀t₁t₂·R₀`, and `ΣR_i³ = ΣC_j³` reads

```
t₀³ + t₁³ + t₂³ = 2 + (t₀t₁t₂)³.
```

If all `t_j ≥ 2` the right side is larger. So some `t_j = 1`, and then `C_j = R₀`.

*Shared column 0 also efficient.* Then `g_00 = φ₁φ₂`, `g_10 = φ₀φ₂`, `g_20 = φ₀φ₁` with pairwise coprime `φ`, and `φ₀` divides `g_01` and `g_02`. So `φ₀ | gcd(e₀e₂, e₀e₁) = e₀` and `e₀ | gcd(φ₀φ₂, φ₀φ₁) = φ₀`. Hence `e₀ = φ₀`, `A₀ = φ₂`, `B₀ = φ₁` and `A₀B₀ = g_00 = e₁e₂`. Since `A₀B₀/(e₁e₂) = C₀/R₀`, again `C₀ = R₀`. The other columns are the same after relabelling. ∎

## Two orientations on one axis with bounded table content

Let `k₀` and `k₁` be the table contents for the orientations with shared rows 0 and 1, and let `δ₀, δ₁, δ₂` be the three common contents on that axis. `G = gcd(δ₀, δ₁, δ₂)` is the gcd of the eighteen products of two roots in one line of the square, which is the `G` of [WholeSquareCanonicalPrimitive.md](WholeSquareCanonicalPrimitive.md). The two tables are

```
k₀·g_0j = e_k·e_l,    k₀·g_1j = A_j·e_j,    k₀·g_2j = B_j·e_j,
k₁·g_1j = ε_k·ε_l,    k₁·g_0j = A'_j·ε_j,   k₁·g_2j = B'_j·ε_j.
```

**DERIVED, prime by prime.** Fix a prime `p` and write `s = v_p(k₀)`, `s' = v_p(k₁)`, `x_j = v_p(e_j)`, `y_j = v_p(ε_j)`.

```
(a)  At most one x_j exceeds s, and at most one y_j exceeds s'.
(b)  x_j ≤ s − s' + y_k + y_l   and   y_j ≤ s' − s + x_k + x_l.
(c)  |v_p(R₁) − v_p(R₀)| ≤ 3(s + s').
(d)  v_p(C_j) − v_p(R₀) ≥ −(2s + s').
(e)  v_p(δ₀) − v_p(G) ≤ s + 2s'.
```

*Proof.* (a) Suppose `x_a, x_b > s` and let `c` be the third index. Then `v_p(g_0c) = x_a + x_b − s`, `v_p(g_0a) = x_b + x_c − s` and `v_p(g_0b)` are positive, and `v_p(g_1a), v_p(g_2a) ≥ x_a − s > 0`, likewise for `b`. Row 0 gives `p³ | S`, and rows 1 and 2 give `p | g_1c` and `p | g_2c`. All nine roots are divisible by `p`, against primitivity.

(b) `k₁·A_j·e_j = k₀k₁·g_1j = k₀·ε_k·ε_l` and `k₀·A'_j·ε_j = k₁·e_k·e_l`.

(c) Put `X = Σx_j`, `Y = Σy_j`. Then `v_p(R₀) = 2X − 3s` and `v_p(R₁) = 2Y − 3s'`. If all `x_j ≤ s` then `X − Y ≤ 3s`. Otherwise one `x_a > s`, `X ≤ x_a + 2s`, and (b) gives `Y ≥ x_a − s + s'`, so `X − Y ≤ 3s − s'`. Thus `X − Y ≤ 3s` and by symmetry `Y − X ≤ 3s'`.

(d) `C_j/R₀ = g_1j·g_2j/(g_0k·g_0l)`. Here `v_p(g_0k·g_0l) = 2x_j + x_k + x_l − 2s`, `v_p(g_1j) = y_k + y_l − s' ≥ x_j − s` by (b), and `v_p(g_2j) ≥ max(x_j − s, y_j − s')`. If `x_k, x_l ≤ s` the denominator has valuation at most `2x_j` and the numerator at least `2x_j − 2s`. If `x_k > s` the denominator has valuation at most `x_k + s`, and the numerator at least `(y_l − s') + (y_j − s') ≥ x_k − s − s'` by (b) for the index `k`. The case `x_l > s` is the same.

(e) `v_p(δ₀) = X − 2s`, and (c) gives `v_p(δ₁) ≥ v_p(δ₀) − s − 2s'`. `δ₂` is the gcd of the products `g_2j·g_0j`, `g_2j·g_1j` and `g_2k·g_2l`. The first have valuation at least `v_p(δ₀)` and the second at least `v_p(δ₁)`. For the third, `v_p(g_2k·g_2l) ≥ x_k + x_l − 2s = v_p(δ₀) − x_j`, which is enough if `x_j ≤ s`. If `x_j > s`, then `v_p(δ₀) ≤ x_j` and `v_p(g_2k·g_2l) ≥ y_k + y_l − 2s' ≥ x_j − s − s'` by (b). ∎

Consequently

```
R₁/R₀ = n/m with n and m dividing (k₀k₁)³,    k₀²k₁·C_j/R₀ ∈ ℤ,    R₀/G² divides k₀³k₁⁴.
```

**The projective coordinates.** Let `u` be the additive table of roots with `g = square(u)`, where `square(u)` has rows `(u₁₂, u₀₁, u₂₀)`, `(u₀₀, u₂₂, u₁₁)`, `(u₂₁, u₁₀, u₀₂)`. With `T_σ = Π_i u_{iσ(i)}`,

```
R₀ = u₀₁u₁₂u₂₀,   R₁ = u₀₀u₁₁u₂₂,   R₂ = u₀₂u₁₀u₂₁      (σ = 3-cycle, identity, 3-cycle),
C₀ = u₀₀u₁₂u₂₁,   C₁ = u₀₁u₁₀u₂₂,   C₂ = u₀₂u₁₁u₂₀      (σ = (1 2), (0 1), (0 2)).
```

So `[R₀ : R₁ : R₂ : C₀ : C₁ : C₂]` is the point `[T_σ]` of six projective transversal products. Sorting the additive table permutes these six coordinates.

**DERIVED.** Put `r₁ = R₁/R₀`, `r₂ = R₂/R₀`, `T_j = C_j/R₀`, `N = k₀²k₁`. Then

```
1 + r₁³ + r₂³ = T₀³ + T₁³ + T₂³,        r₁·r₂ = T₀·T₁·T₂,
```

`r₁` has numerator and denominator dividing `(k₀k₁)³`, and each `T_j` lies in `(1/N)·ℤ`. Order the columns so that `T_a ≤ T_b ≤ T_c`. If `(T_aT_b/r₁)³ ≥ 3` the left side exceeds the right, so `T_a·T_b < 3^(1/3)·r₁`, and `T_a, T_b` lie in `(1/N)·ℤ ∩ (0, 3^(1/3)·r₁·N)`. Then

```
T_c³·((T_aT_b/r₁)³ − 1) = T_a³ + T_b³ − 1 − r₁³.
```

If `T_aT_b = r₁` this forces `(T_a³ − 1)(T_b³ − 1) = 0`, a column product equal to `R₀`, which is excluded. So `T_c` is determined. Hence for `k₀, k₁ ≤ κ` the point `[T_σ]` lies in a finite set `𝒫_κ` that can be listed from `κ`.

**DERIVED from PRIOR.** For every `κ` only finitely many primitive grids of nine distinct positive cubes have two orientations on the same axis with `k ≤ κ`. No bound on `d` is assumed.

*Proof.* By the above `[T_σ] ∈ 𝒫_κ`, after transposing if the axis is the column axis. The grids with a given value of `[T_σ]` are the rational points of one curve, whose smooth projective model has genus 82 whenever it contains an eligible grid. This is the complete transversal fibre of [WholeSquareCanonicalPrimitive.md](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) and [WholeSquareRectangleTorus.md](WholeSquareRectangleTorus.md). Faltings gives finitely many rational points on each of the finitely many fibres. ∎

A second proof: by (e), `R₀/G² ≤ κ⁷` and `R₁/G² ≤ κ⁷`, and at least one of the two rows is not the identity transversal of the sorted additive table, so the prior theorem on one bounded transversal score applies.

**Explicit and qualitative parts.**

- Explicit: the constants in (a) to (e), the bound `R₀/G² ≤ κ⁷`, and the finite set `𝒫_κ`.
- Qualitative only: the finiteness of the grids. It rests on Faltings and gives no bound for `Z`.
- **DERIVED.** Local divisibility on a fibre with bounded multiplier. On the fibre through a grid `q`, with marked points `s_i`, `t_j` and pole `z = n/m` as in the prior note, the primitive grid `x` satisfies `x_ij³·(n − m·s_i)(n − m·t_j) = c·m²·q_ij³` in the indices of the additive table. Let `p` divide neither `m` nor any cell or gap of `q`. Then `p` divides at most one of the six numbers `n − m·s_i`, `n − m·t_j`. If it divides one of them to the power `v`, then `3 | v`, the three cells of that additive row or column, which form a transversal of the square, are prime to `p`, and `p^(v/3)` divides the other six. A prime dividing `m` and no cell or gap of `q` divides no cell of `x`. So away from the primes of `q` every rational point of the fibre gives a grid whose prime factors all have this pattern, and the scores `T_σ/G²` are supported on the primes of the cells and gaps of `q`. The primes of the large common factors are the primes where `z` meets a marked point. This local calculation does not supply an effective set of primes fixed in advance for an S-unit argument.
- An explicit bound would follow from an explicit list of the rational points on the finitely many genus-four curves `u³ + v³ = 1 + r³u³v³`, with `r` a ratio `R_i/C_j` or `C_j/R_i` read from `𝒫_κ`. The prior four-axis reconstruction then gives `Z³ < 2B¹²` for a height bound `B` on those points. No such list is available in general.

**One orientation.** Suppose only `k₀ ≤ κ`. Then `R₀/G² = k₀·χ₀²` with `χ₀ = δ₀/G`. The prior theorem gives finiteness on any set of grids where `k₀·χ₀²` is bounded and row 0 is not the identity transversal of the sorted additive table. Nothing found here bounds `χ₀`, and (c), (d) and (e) all use the second table.

**DERIVED.** For a prime `p` not dividing `k₀`, `p` divides exactly one `e_a` or none. If `p^m` exactly divides `e_a`, then `p ∤ g_0a`, `p^m` exactly divides the other two cells of row 0, and `p^m` divides the two other cells of column `a`. In the complementary block the cubes satisfy `g_1k³ ≡ g_2l³`, `g_1l³ ≡ g_2k³` and `g_1k³ + g_1l³ ≡ g_0a³` modulo `p^(3m)`, so one diagonal of the block is prime to `p`. With `p^w` the largest power dividing both cells of the other diagonal,

```
v_p(χ₀) = max(0, m − w).
```

So the obstruction in the one-orientation case is the part of `δ₀` carried by the four neighbours of a single cell of the shared row and not by a diagonal of the complementary block. Such a prime divides the contents of the two lines through the shared row to a higher power than the content of the third line. No argument found here bounds it or excludes it, and it was not decided whether a grid of nine distinct cubes with one orientation of bounded `k` and unbounded `χ₀` exists.

## One line suffices qualitatively, two lines are needed for an explicit bound

**DERIVED from PRIOR.** Suppose there is `B` such that every grid has one line, among its six, with primitive height at most `B`. Then by (2) every grid has `|d| ≤ 3B⁶`, so only finitely many sextic classes occur, and the fixed-twist theorem gives finiteness of all grids. The converse is clear. This implication is not effective.

**DERIVED from PRIOR.** Suppose there is `C` such that every grid has an admissible orientation with `|F(a)| ≤ C` and `|F(b)| ≤ C`. For `{j, k, l} = {0, 1, 2}`,

```
(a_k³ + a_l³ − a_j³)² − 4·(a_k·a_l)³ = F(a),
```

so `(4a_k·a_l, 4(a_k³ + a_l³ − a_j³))` is an integral point of `y² = x³ + 16F(a)` with `0 < 16|F(a)| ≤ 16C`. Effective bounds for integral points on Mordell curves bound `a_k·a_l`, hence `H₁`, in terms of `C`. The same holds for `H₂`. Then (3) or the prior inequality gives an explicit box for `Z`. The explicit form of such a bound already used in this project is in [WholeSquareHeronSubpowerScale.md](WholeSquareHeronSubpowerScale.md).

## The missing inequality

**OPEN.** The following statements are equivalent to each other and to finiteness of primitive grids. The first is the weakest to state. The third is the form that yields an explicit `B`.

```
(M1)  there is C with |d_g| ≤ C for every grid g;
(M2)  there is C such that every grid has a line ℓ with |D_g| ≤ C·c_ℓ⁶;
(M3)  there is C such that every grid has an admissible orientation with
      |D_g| ≤ C·c₁⁶ and |D_g| ≤ C·c₂⁶.
```

Since `|F| ≥ 1` on physical lines, `c_ℓ⁶ ≤ |D_g|` always. So (M3) says that the Heron discriminant is within a bounded factor of the sixth powers of two parallel contents. Equivalently `|d|·f₁⁶ ≤ C` and `|d|·f₂⁶ ≤ C`.

(M3) implies the two-line bound by the second statement of the previous section. (M1) implies finiteness by the fixed-twist theorem. Finiteness implies all three trivially.

No inequality weaker than these was found that still implies a bound. In particular nothing relates `d` to a quantity that is bounded on all grids.

## What a proof of (M1) must use

- **PRIOR.** (M1) is false for cube grids with six distinct values: an explicit family has infinitely many square classes of `D`. So a proof must use that all six axial gaps are nonzero. [uniform/REPORT.md §4](../reviewed/vectors/uniform/REPORT.md)
- **PRIOR.** Infinitely many real quadratic fields carry a grid with nine distinct roots positive in both embeddings. So an argument that holds uniformly over real quadratic fields cannot give an absolute bound. [WholeSquareLowDegreePoints.md](WholeSquareLowDegreePoints.md)
- **PRIOR.** The nine Heron marks are independent sections: the Mordell–Weil group over the function field of the root fourfold is `ℤ⁹`. [genericmw/REPORT.md](../reviewed/vectors/genericmw/REPORT.md)
- **DERIVED from PRIOR.** A grid whose nine marks have rank at least six lies in no algebraic subgroup of codimension four of `E⁹`. Bounded-height theorems of unlikely-intersection type say nothing about such a point. For ranks four and five every physical point is anomalous by the frozen-cross curve. So that method cannot cover all ranks. [WholeSquareHeronHabegger.md](WholeSquareHeronHabegger.md)

## Mechanisms examined in this pass and where each stops

All are **DERIVED** unless marked. None gives a bound on `d`, on a cofactor or on `Z`.

1. **Heights on the Mordell lattice.** A bound `H₁H₂ ≤ B` is equivalent to bounded canonical heights of the six marks of two parallel packets, because the canonical height of a mark in packet `ℓ` is `(1/6)·h(4a_k³a_l³/F(a_ℓ))` up to an absolute constant (PRIOR, wildcard report §5). The Gram matrix of the nine marks is positive semidefinite, and the pairing of two marks is governed by how the primes of `u_v − u_w` split between `Z_v ≡ Z_w` and `Z_v ≡ −Z_w`. Positivity gives lower bounds for heights in terms of unbalanced splits. It gives no upper bound, and the generic rank-nine structure is consistent.
2. **Class group of the order of discriminant `D`.** Take `D < 0` and `|D| > 4Z²`, and assume the nine cell ideals of norm `c_ij` of the forms report (PRIOR) are defined. A primitive ideal of norm below `√|D|/2` gives a reduced form, so the nine cell ideals are pairwise inequivalent, and so are any two distinct primitive products of them of norm below `√|D|/2`. This gives a number of classes that is polynomial in `log Z`, against a class number of order `|D|^(1/2)`. Every principal relation supplied by the grid has norm at least `|D|/4`, which is the minimum for a non-rational generator. No contradiction arises.
3. **Runge units on the two-gap curve.** On `z₁³ − z₀³ = c`, `z₂³ − z₁³ = d'` the nine forms `z_k − ω^a·z_j` are units outside `3cd'(c + d')` and satisfy nine three-term relations. Rows are solutions of an `S`-unit equation in `ℤ[ω]` with `|S|` of the size of the number of primes of `cd'(c + d')`. Bounds for such equations are exponential in `|S|`. They do not show that fewer than three rows exist.
4. **abc on the Mordell relation.** Take a mark with `L_v² = 4u_v³ + D`, where `u_v ≤ Z⁴` is the product of four roots, and put `g = gcd(4u_v³, D)`. The three terms divided by `g` are pairwise coprime, with radicals at most `2u_v`, `|d|·u` and `|L_v|`. In the range `|D| ≤ 4u_v³` the abc conjecture would give `g·|d|·u ≫ u_v^(1/2−ε)`, up to `ε` in the other exponents. This is a lower bound. It is satisfied in the generic range with `|d|` near `Z¹²`, and also when `|d|` is bounded and `u` is near `Z²`. It does not bound `d` from above.
5. **Diophantine approximation.** In the flat range the Thue–Siegel and Hermite–Padé gates are closed (PRIOR, [ThueSiegelGate.md](ThueSiegelGate.md), [PrimitiveColumnGate.md](PrimitiveColumnGate.md), [WholeSquareHermitePade.md](WholeSquareHermitePade.md)). In the steep range no linear form is small.
6. **The two-line map.** The map from semi-magic value matrices to pairs of value triples, `A ↦ ([A_0j·A_1j], [A_0j·A_2j])`, has degree 2: after eliminating the two scalars the first row satisfies one linear and one quadratic equation in the products `x_k·x_l`. The two sheets are exchanged by the sign of `√(λ(α)λ(β))`, where `λ` is the Heron quadratic form. Hence the map from the root fourfold to `P² × P²` has degree `2·3⁴ = 162`. Grids are the rational points of `P² × P²` that lift. This is a thin set, and counting in thin sets gives polynomial bounds in `B`, not finiteness. The degree was not checked against every earlier note.
7. **Modular and Shimura methods.** Closed by the side-group wildcard report (PRIOR): no Frey object is unramified at the primes of `S` and `D`, and the residual representation is reducible.

## Scope

- No bound on `d`, on the scale `u`, on a rank or on `Z` is proved.
- Lines (1) to (9) are elementary consequences of prior theorems. They sharpen the two-line inequality and do not change which grids it covers.
- The statement on efficient orientations excludes two of them at once. It gives no bound on `H₁H₂`, on `Z` or on `d`.
- The finiteness for two orientations with bounded `k` is qualitative. Its explicit part is the finite set of projective line products. It rests on the prior genus-82 fibre theorem and on Faltings, and it gives no bound for `Z`. The case of one orientation is open, with the obstruction `χ₀` described above.
- The equivalences (M1) to (M3) rest on the fixed-twist theorem and on effective bounds for Mordell curves, both external to this note.
- The earlier Lean bridge for [SevenPointPoleExchange.md](SevenPointPoleExchange.md) was not built. Its combination step remains **DERIVED**.
