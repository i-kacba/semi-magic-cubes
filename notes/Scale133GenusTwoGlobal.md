# Global two-descent for the scale-133 H₁ quotient

The pinned kernel proves that `E(F)[2] = 0` and identifies `E(F)/2E(F)` with a set of cubic-field square classes described by two ternary quadrics. The number of globally soluble classes is still open. In particular, the bound of four remains an input to the height argument. All new declarations are in `OMA.SemiMagicCubes.Scale133Global`. [Exact equivalence](../lean/Scale133GenusTwoGlobalQuadrics.lean) · [Kernel transcript](../evidence/Scale133GenusTwoGlobal_kernel.log)

## Model and rational two-torsion

Let `D=152551`, `N=4(8727992−D)`, `k=N/D=257908/1147` and `F=ℚ(τ)`, with `τ³=D`. The curve is the existing first elliptic quotient `E : Y² = X³ + (3X−k)²`, in the Weierstrass model `[0,9,0,−6k,k²]`. The earlier affine quotient map uses `X=kτu/(u+τ)²` and `Y=kh/(u+τ)³` where `u+τ≠0`. The new file proves irreducibility of the defining cubic for F, its degree and the nonvanishing of the elliptic discriminant. [Earlier quotient map](../lean/Scale133GenusTwoPoints.lean) · [Sieve model](../lean/Scale133GenusTwoLocalGroup.lean) · [Field and curve](../lean/Scale133GenusTwoGlobalField.lean)

Hensel lifting at `τ≡1 (mod 5)` gives an embedding `F → ℚ₅`. If `f(x)=x³+9x²−6kx+k²` vanishes, then `z=Dx` satisfies the monic integral equation `z³+9Dz²−6NDz+N²D=0`. Its five possible residues modulo 5 all fail. This excludes every affine point of order two and proves that doubling is injective. The relevant theorems are `cubeRoot5`, `noRootPadic`, `embedding5`, `noRoot`, `two_torsion` and `double_injective`. [5-adic certificate](../lean/Scale133GenusTwoGlobalPadic.lean) · [Elliptic conclusion](../lean/Scale133GenusTwoGlobalField.lean)

## Exact image of the descent

The cubic `f` is irreducible over F. Put `L=F(θ)` with `f(θ)=0`. Its degree is three over F and nine over ℚ. The descent map sends the origin to 1 and sends an affine point `(x,y)` to the class of `x−θ` in `Lˣ/Lˣ²`. The norm of this representative is `f(x)=y²`. Evaluating the chord or tangent at θ proves multiplicativity in square classes. Conversely, from a square root of `x−θ` its characteristic polynomial supplies a tangent line at an explicit half. Thus `square_iff_double`, `descent_kernel` and `kummer_injective` compute the kernel and inject the actual quotient into the cubic square classes. [Norm and characteristic polynomial](../lean/Scale133GenusTwoGlobalCubic.lean) · [Halving](../lean/Scale133GenusTwoGlobalHalves.lean) · [Kummer map](../lean/Scale133GenusTwoGlobalKummer.lean)

For a fixed `u ∈ Lˣ` of square norm, expand

```
u (z₀ + z₁ θ + z₂ θ²)² = q₀(z) + q₁(z) θ + q₂(z) θ².
```

The square class of u occurs precisely if u is square in L or if `q₁(z)=−1` and `q₂(z)=0` have a common solution in `F³`. For such a solution write `r=z₀+z₁θ+z₂θ²`. The elliptic abscissa is `x=q₀(z)`. If `N(u)=s²`, an ordinate is `s N(r)`. The theorems `image_iff_quadrics`, `globalEquiv` and `upper_iff_quadrics` give an exact equivalence with this arithmetic counting problem, without finite generation or a rank assumption. [Two quadrics and exact equivalence](../lean/Scale133GenusTwoGlobalQuadrics.lean)

## Local restrictions and the remaining computation

Let S consist of the primes of L above **2, 3, 7, 13, 31, 37, 61, 151 and 631**. At a valuation away from their product, θ is integral and `f′(θ)` is a unit. The identity `y²=(x−θ)((x−θ)²+(3θ+9)(x−θ)+f′(θ))` then forces the multiplicative value of `x−θ` to be a square. Thus the normalized discrete exponents are even outside S. Theorems `bad_primes` and `delta_good_square` certify the prime list and the valuation statement. [Valuation proof](../lean/Scale133GenusTwoGlobalSupport.lean)

For any specified family of commuting tests `F → K`, `L → T`, `K → T`, the candidates must additionally pass the point-at-infinity or affine equations in each local algebra. When T is a product, the same base coordinates x,y must work in every factor. Theorems `descent_embedding` and `upper_of_four` reduce the upper bound to covering all such candidates by four square classes. This sufficient condition can be stronger than counting the globally soluble classes in `upper_iff_quadrics`. [Candidate set and implication](../lean/Scale133GenusTwoGlobalDescent.lean)

The outstanding arithmetic is to bound that count. A route is to enumerate the classes with even exponents outside S using S-units and the 2-torsion in the S-ideal class group of L, impose the square norm, and use completions above S and at infinity to eliminate candidates. Any survivors beyond four would still require global analysis of the quadrics or a different bound. No generators, class-group calculation or four-class cover for this number field are assumed by the unconditional injection.

## Rank and height implications

Under the explicit Lean assumption `[Module.Finite ℤ G]` for `G=E.Point`, `actual_mod_two_card` gives `#(G/2G)=2^rank(G)` and `actual_upper_iff_rank` identifies the requested bound with `rank(G)≤2`. This route still needs finite generation for the concrete group and a rank upper bound. The earlier external Eisenstein descent concerns the H₁ Jacobian over ℚ. Its proposed transfer also needs the trace-zero isogeny, its rank consequence and the rank-zero result for E over ℚ. Those calculations have no role in the new kernel proofs. [Abelian-group proof](../lean/Scale133GenusTwoGlobalRank.lean) · [Actual rank bridge](../lean/Scale133GenusTwoGlobalBridge.lean) · [Earlier rank replay](../evidence/scale133_genus_two_rank_replay.log)

For a positive denominator and the two row equations with the two marked starting cubes excluded, `actual_height_of_descent` gives `w>10⁹` if a candidate bound and compatible reductions of the row and both marked points at the ten sieve primes are supplied. For `actual_height183_of_descent`, the three branch-specific residual divisibilities are additional hypotheses. Their lists have 46, 79 and 80 factors, 91 distinct. The required maps and residual divisibilities remain open here. [Height implications](../lean/Scale133GenusTwoGlobalDescent.lean) · [Ten primes and exact remaining inputs](Scale133GenusTwo8192.md) · [Residual prime lists](../lean/Scale133GenusTwo8192Factors.lean)

The transcript records the ten modules, their source and object hashes, the single-process Lean command and the axiom report for every new theorem. The kernel is Lean 4.33.1. [Reproduction and axiom reports](../evidence/Scale133GenusTwoGlobal_kernel.log)
