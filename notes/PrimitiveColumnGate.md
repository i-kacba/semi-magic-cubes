# Primitive column gates on the two difference forms

Status tags: **PROVEN** (Lean, pinned axioms), **DERIVED** (hand derivation, not formalized), **OPEN**.

This note continues [ThueSiegelGate.md](ThueSiegelGate.md). Each column's pair is reduced to a primitive solution separately, and the question is when Siegel's hypothesis `ab ≥ 314928·c⁸` can hold for two columns at once. Where it holds, Siegel's theorem forbids that pair of columns. [Lean](../lean/PrimitiveColumnGate.lean) · [Pinned audit](../evidence/PrimitiveColumnGate.kernel.log)

Result: the lower pair of lines is never in the gate. For the upper pair the hypothesis is an explicit scale-free inequality in primitive coordinates. It forces the column to be steep, and it forces the larger of two columns to carry a common factor above `48·ξ⁵`. No pair is shown to be in the gate, and no pair in the remaining range is excluded here.

## The two forms

Sort the three lines of one direction so that every column has roots `x < y < z`, with `d = y³ − x³` and `h = z³ − y³`. Then `h·x³ − (d + h)·y³ + d·z³ = 0`. **DERIVED.** Two difference forms have positive solutions:

- upper pair: `(d + h)·Y³ − d·Z³` at `(y, z)`, with value `h·x³`;
- lower pair: `(d + h)·Y³ − h·X³` at `(y, x)`, with value `d·z³`.

The outer pair `(x, z)` gives the sum form `h·X³ + d·Z³`, to which the difference criteria do not apply. So of the six pairs of parallel lines in a grid, only the two upper pairs, one per direction, can carry a gate.

## Lower pair

**PROVEN.** Let `u` be any common factor of `x` and `y`, so `u ≤ x` and `x + u ≤ y`, and let `g ≤ d`. Then

```
(d + h)·h·g⁶·u²⁴ < 314928·d⁸·z²⁴                (lower_pair_gate_closed)
```

This is the negation of Siegel's hypothesis for the reduced lower pair, for a single column and every normalization. The reason is `d ≥ 3u³` and `z > u`.

## Upper pair in primitive coordinates

Normalization, with every assumption on `g` stated:

- Put `t = gcd(x, y, z)`, `u = gcd(y, z)`, `υ = u/t`, `ξ = x/t`, `Y = y/u`, `Z = z/u`. **DERIVED.** Then `gcd(ξ, υ) = 1` and `gcd(Y, Z) = 1`.
- Put `δ = (υY)³ − ξ³` and `H = Z³ − Y³`, so `d = t³δ` and `h = t³υ³H`.
- **PROVEN.** `gcd(d, h) = t³·gcd(δ, υ³H)` (`gcd_scale`). For `gcd(ξ, υ) = 1` the number `γ = gcd(δ, υ³H)` divides `H` (`primitive_gamma_dvd`). So `γ = gcd(δ, H)`. Without `gcd(ξ, υ) = 1` this fails.
- The form uses `g = gcd(d, h)`, so `a = (d + h)/g` and `b = d/g` are coprime. **DERIVED.** A smaller common divisor `g/λ` multiplies `ab` by `λ²` and `c⁸` by `λ⁸`, so it is less favourable.
- The reduced value is `c = h·x³/(g·u³) = (H/γ)·ξ³`.

**PROVEN.** With `g = t³γ` and `u = tυ`, Siegel's hypothesis at the common scale is equivalent to

```
314928·H⁸·ξ²⁴ ≤ δ·(δ + υ³H)·γ⁶                  (gate_scale_iff)
```

It does not depend on `t`. It holds for `(ξ, υ, Y, Z) = (1, 15, 1, 2)`, where `δ = 3374`, `H = 7` and `γ = 7` (`primitive_gate_example`).

**PROVEN.** If the hypothesis holds with any `γ ≤ H`, then

```
198·ξ¹² < υ³·Y                                  (gate_forces_steep)
```

Hence `(υY)³ > 125·ξ¹²`, so the primitive middle root exceeds `5ξ⁴` and `y/x > 5ξ³ ≥ 5` in that column. The constant comes from `8·198² = 313632 < 314928` and the bound `Y·Z³ ≤ 8H²` (`mid_cube_le`).

## The larger of two columns

**PROVEN.** Let `x < x'` be the smallest roots of two columns on a common gap `d`, and let the larger column be `x' = tξ`, `y' = t·υ·Y` with `gcd(ξ, υ) = 1`. If the primitive hypothesis holds for it with `γ = gcd(δ, υ³H)`, then

```
48·ξ⁵ < t                                       (gated_larger_column_content)
```

*Proof.* The column is steep, so `η = υY ≥ 5ξ⁴ + 1`. Cube spacing gives `3y² < x'³ = t³ξ³` and `y' < x' + y`, where `y` is the middle root of the smaller column. Hence `t·(η − ξ) < y` and `3t²(η − ξ)² < t³ξ³`. With `η − ξ ≥ 4ξ⁴ + 1` this gives `48ξ⁸ < tξ³`. ∎

The Lean statement holds for any common factor `t` of `x'` and `y'` with `gcd(x'/t, υ) = 1`. It uses `z'` only through `H`. In particular a larger column with `gcd(x', y', z') ≤ 48` is never in the gate.

## Scope

- The statements are about the hypothesis of Siegel's theorem. The theorem applies to a pair of columns exactly when both columns satisfy the primitive inequality, and it then forbids the pair.
- **OPEN.** Pairs in which both columns are steep and the larger column is `t·(ξ, η, ζ)` with `t > 48ξ⁵`. Then `t³` divides both gaps and the smaller column has `t³(η³ − ξ³) < y₀³ < t³η³`. No elementary exclusion of this range was found. Siegel's theorem excludes it when the hypothesis holds for both columns.
- **DERIVED, special case.** The reduced value is 1 exactly when `ξ = 1` and `H` divides `δ`. Bennett's theorem forbids two such columns on common gaps.
- Whether any rational grid has a pair of columns in the open range is not decided. Nothing here shows that some pair must enter a gate, and nothing shows that none does.
- The real and local conditions alone do not force a gated pair. Near the flat boundary point all ratios `y/x` are close to 1, so no column is steep there. This concerns the local and real hypotheses only. It gives no information about which shapes rational grids occupy.
- The count of column pairs, or of grids, in the open range was not estimated.
