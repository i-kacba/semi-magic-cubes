# Finitely many grids with split gap primes in a fixed set

## Statement

Fix a finite set `S` of primes. Consider primitive sorted positive integer root grids. Assume every prime `p ≡ 1 (mod 3)` dividing any of the three horizontal cube gaps `b³−a³`, `c³−b³`, `c³−a³` lies in `S`. Then there are only finitely many such grids.

Nothing bounds the size of the gaps, the inert primes `p ≡ 2 (mod 3)` and 3 in the gaps, their exponents, or the vertical gaps. The gaps are the same on every row, so the hypothesis can be read on the first row.

Assuming the S-unit equation theorem, the number of grids is at most `exp(3·30¹⁵·(3s+1))`, where `s` is the number of split primes in `S`. This count is explicit. It gives no bound on the height of the grids.

## Formal status

[RowUnitFiniteness.lean](../lean/RowUnitFiniteness.lean) imports [RowUnitEquation.lean](../lean/RowUnitEquation.lean) and [PrimitiveRootGrid.lean](../lean/PrimitiveRootGrid.lean). Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. Compiler output is in [RowUnitFiniteness.log](../evidence/RowUnitFiniteness.log).

| Declaration | Content |
| --- | --- |
| `supportedGrids_finite` | `SUnitEquationFinite → (SupportedGrids S).Finite` for every `S : Finset ℕ`. `SupportedGrids S` contains the grids `g : Grid ℤ` satisfying `SortedRootGrid g`, `Primitive g` and `SplitGapSupport S g`. |
| `supportedGrids_ncard_le` | `(SupportedGrids S).ncard ≤ (Sol (modulus S)).ncard ^ 3` whenever the solution set `Sol` is finite. |
| `norm_prime` | For coprime `x,y`, each prime factor of `x²+xy+y²` is 3 or `1 (mod 3)`. |
| `phase_sUnit` | `R(x,y)` is a unit of `ℤ[ζ][1/M]` with `M = 3·∏_{p∈S prime} p` if every prime `p ≡ 1 (mod 3)` dividing `y³−x³` lies in `S`. |
| `phase_inj` | `R(x,y)=R(x',y')` with `y,y'≠0` implies `xy'=x'y`. |
| `rowTuple_solution` | The parent's `nondegenerate` gives a nondegenerate solution of `a₁x₁+⋯+a₅x₅=1` for every rational row `0<a<b<c`. |
| `rowMap_injOn` | The row ratios `U,V` of the three rows determine the primitive grid. |

**The formal proof stops at the S-unit equation theorem.** `SUnitEquationFinite` is a `Prop` hypothesis that is used but not proved. It states that for every `M ≥ 1` and nonzero `a : Fin 5 → E`, the equation `∑ aᵢxᵢ = 1` has finitely many solutions with each `xᵢ` a unit of `ℤ[ζ][1/M]` and no vanishing nonempty subsum. Here `E = QuadraticAlgebra ℚ (−1) (−1)` is `ℚ(ζ)`. Mathlib has no S-unit equation theorem and no Subspace Theorem. Every other step is kernel-checked.

To discharge the hypothesis, note `ℤ[ζ] ⊆ 𝓞_K`, so a unit of `ℤ[ζ][1/M]` lies in `O_S^×`, where `S` consists of the infinite place and the primes over `M`. Therefore `SUnitEquationFinite` is exactly the `n = 5` case of the cited theorem for this field. It follows from ESS Theorem 1.1 with `Γ = (O_S^×)⁵`. That group has finite rank by the Dirichlet–Chevalley–Hasse S-unit theorem, which is also not in Mathlib.

Check the file from `.oma/formal-conjectures` after building `ResearchClaims`, `AdditiveGrid`, `SortedRootGrid`, `PrimitiveRootGrid` and `RowUnitEquation` into `$out`:

```bash
lake env bash -c 'export LEAN_PATH="$out:$LEAN_PATH"; lean -R ../semi-magic-cubes ../semi-magic-cubes/RowUnitFiniteness.lean'
```

## Proof

Let `K = ℚ(ζ)` with `ζ²+ζ+1=0`, and let `R(x,y) = (x−ζy)/(x−ζ²y)`. For a row `a<b<c` put `U=R(a,b)`, `V=R(b,c)`, `W=R(a,c)`.

1. **Prime support** (`norm_prime`, `phase_sUnit`). Write `x=gx'`, `y=gy'` with `gcd(x',y')=1`. Then `R(x,y) = α/ᾱ`, where `α = x'−ζy'` and `αᾱ = N = x'²+x'y'+y'² > 0`. Let `p` be a prime dividing `N`. Then `p ∤ y'`, and `t = x'/y' (mod p)` satisfies `t²+t+1 = 0`, so `t³ = 1`. Either `t = 1` and `p = 3`, or `t` has order 3 in `(ℤ/p)^×` and `p ≡ 1 (mod 3)`. Therefore no inert prime divides `N`. A split divisor `p` of `N` divides `N ∣ y'³−x'³ ∣ y³−x³`, so it lies in `S`. Hence `N ∣ M^N`. The identity `M^N·α/ᾱ = (M^N/N)·α²` shows that `M^N·R` lies in `ℤ[ζ]`. The identity for `M^N·R⁻¹` uses `ᾱ²` instead. Common factors of `x,y` cancel in the ratio, so split primes dividing the roots themselves are harmless. The prime over 3 is included in `M`. This is harmless because `R` is a unit at that prime: the ideal `(1−ζ)` is fixed by conjugation.
2. **Relation and nondegeneracy** (parent, `RowUnitEquation.nondegenerate`). `1+UVW+ζUW+ζVW+ζ²U+ζ²V = 0`, and no proper nonempty subsum vanishes for rational `0<a<b<c`. With `x = (UVW,UW,VW,U,V)` and `a = (−1,−ζ,−ζ,−ζ²,−ζ²)`, this is `∑aᵢxᵢ = 1`. A vanishing subsum of the five terms would be a proper subsum of the six. `U,V,W` are S-units, so `x` is a nondegenerate solution in S-units.
3. **Cited finiteness.** By the S-unit equation theorem there are finitely many such `x`.
4. **Injectivity to a normalized row** (`phase_inj`). `R` is the Möbius map `t ↦ (t−ζ)/(t−ζ²)` in `t = x/y`. Its determinant is `ζ−ζ² ≠ 0`. The coordinates `x₄ = U` and `x₅ = V` therefore recover `a:b` and `b:c`, hence the primitive row shape `(a:b:c)`.
5. **From row shapes to grids** (`rowMap_injOn`, `eq_of_proportional`). Suppose two primitive supported grids `g,g'` have the same `U,V` on every row. Then each row of `g'` is `λᵢ` times the same row of `g`. The common horizontal gap gives `λᵢ³ = H'/H` for every `i`, so all `λᵢ` are equal. This yields `g'₀₁·g = g₀₁·g'` entrywise. Divide out `gcd(g₀₁,g'₀₁)`. A prime dividing either remaining factor would divide every entry of one grid, which is impossible. Therefore `g = g'`. The map from grids to triples of solutions is injective, and the grid set is finite.

## Cited theorem and count

**Evertse–Schlickewei–Schmidt, Theorem 1.1.** Let `K` be a field of characteristic 0. Let `Γ ⊆ (K*)ⁿ` have finite rank `r`, meaning `Γ/Γ₀` is torsion for a finitely generated `Γ₀` of rank `r`. Let `a ∈ (K*)ⁿ`. Then `a₁x₁+⋯+aₙxₙ = 1` has at most `A(n,r) = exp((6n)^{3n}(r+1))` solutions `x ∈ Γ` with `∑_{i∈I} aᵢxᵢ ≠ 0` for every nonempty `I`. The qualitative finiteness for S-units of a number field is due to Evertse and to van der Poorten–Schlickewei, as cited in the same introduction. [Ann. of Math. 155 (2002) 807–836, arXiv:math/0409604](https://arxiv.org/abs/math/0409604) · Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984) 225–244 · van der Poorten and Schlickewei, *The growth condition for recurrence sequences*, Macquarie Univ. Math. Rep. 82-0041 (1982)

**Application, with `n = 5`.** Let `Γ₁ = {z ∈ O_S^× : zz̄ = 1}`. It contains `U,V,W`. Its rank is at most `s`, the number of split primes in `S`. Consider the map `z ↦ (v_π(z))` over one prime `π | p` for each split `p ∈ S`. Its kernel is torsion, because `zz̄ = 1` forces `v_π̄(z) = −v_π(z)`, and valuations at the prime over 3 and at inert primes vanish. The tuples `(UVW,UW,VW,U,V)` lie in the image of `Γ₁³`, which has rank at most `3s`. By step 4, distinct row shapes give distinct solutions. Hence there are at most `exp(30¹⁵(3s+1))` row shapes, where `30¹⁵ ≈ 1.43·10²²`. Grids inject into ordered triples of shapes, so there are at most `exp(3·30¹⁵(3s+1))` grids. The formal `supportedGrids_ncard_le` proves the corresponding cube bound with the full group `(ℤ[ζ][1/M]^×)⁵`. That group has rank at most `5(2|S|+1)`. This sharper count is written out here only.

**Ineffectivity.** For `n = 5` the theorem rests on the Subspace Theorem. It bounds the number of solutions but gives no height bound. No effective bound on the roots is claimed.

## Scope and exceptions

- **Primitivity is essential.** Multiplying a grid by any `d` whose prime factors are all inert or 3 keeps the split support of the gaps. Without primitivity the set would be infinite.
- **No exceptional prime.** The prime 3 lies in `M` but adds nothing to `U,V,W`. Inert primes and split primes dividing the roots cancel in the ratios.
- **The third gap is needed.** The support of `W` is controlled by `c³−a³`, the sum of the other two gaps, whose split primes are not determined by theirs.
- **Degenerate solutions.** The parent's kernel-checked nondegeneracy covers every rational row with `0<a<b<c`. Degenerate solutions occur outside this range. For example, `a = 0` gives `U = W = ζ²`, and the subsum `1+ζUW+ζ²U` vanishes.
- **Corollary.** Applying the theorem to the transposed grid gives the same statement for vertical gaps. Any infinite family of primitive grids therefore has an unbounded set of split primes dividing its horizontal gaps, and likewise for its vertical gaps. This corollary is not formalized.
- **Case `S = ∅`.** No grid exists. For coprime `0<a'<b'` one has `N ≥ 7` and `v₃(N) ≤ 1`, so `N` has a split prime factor. Every axial gap therefore has one. This agrees with the README results.
