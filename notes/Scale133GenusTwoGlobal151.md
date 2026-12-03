# A bad-place restriction at 151 for the scale-133 two-descent

Every class in the image of the scale-133 Kummer map becomes a square under each of the **three** embeddings of the degree-nine field L into ℚ₁₅₁. The class of `c(c−θ)` with `c=k/3` passes the global norm and support tests and fails all three local tests. Multiplication by this class pairs each surviving class with an excluded one. The global upper bound of four remains open. [Descent and strict exclusion](../lean/Scale133GenusTwoGlobal151Descent.lean) · [Three embeddings](../lean/Scale133GenusTwoGlobal151Three.lean)

## Local computation

The model is `E : y²=f(x)=x³+(3x−k)²`, with `F=ℚ(τ)`, `τ³=152551`, `L=F(θ)` and `f(θ)=0`. At 151 one has `k=151·1708/1147` of valuation 1. Modulo 151, the division cubic becomes `x²(x+9)`. Hensel's lemma gives a root t near −9. Its uniqueness among *all* ℚ₁₅₁-roots follows from the discriminant `−27k³(k+4)` having valuation 3. Two distinct roots would split the cubic and give a square discriminant. For the base field, the complete list of residues of τ is 7, 71 and 73. The theorem `place_bijective` identifies the three Hensel lifts with every embedding `L →+* ℚ₁₅₁`. [Norms and Hensel lifting](../lean/Scale133GenusTwoGlobal151Local.lean) · [Root uniqueness and finite residue census](../lean/Scale133GenusTwoGlobal151Places.lean) · [Bijection](../lean/Scale133GenusTwoGlobal151Three.lean)

For any local affine point the simple factor `x−t` is a square. If `‖x‖<1`, then `(x−t)/9` has distance strictly less than 1 from 1. Otherwise use

```
f(x) = (x−t) [x² + (t+9)x + t(t+9)−6k].
```

The bracket divided by `x²` again lies at distance strictly less than 1 from 1. Hensel lifting at 1 gives its square root, and division into `y²` gives a square root of `x−t`. The latter case includes nonintegral abscissae. The representative of the origin is 1. Theorems `local_square`, `delta_square` and `soluble_passes` carry the result from local coordinates to the earlier pair of global ternary quadrics. [Local square proof](../lean/Scale133GenusTwoGlobal151Local.lean) · [Global restriction](../lean/Scale133GenusTwoGlobal151Descent.lean)

## A square-norm S-unit that is excluded

Let S consist of the primes of L above `2,3,7,13,31,37,61,151,631`. Write `u=c(c−θ)`, `c=k/3`. Since `f(c)=c³`, the cubic norm formula gives `N(u)=c⁶`. Outside S the elements c and k are units and θ is integral. Factoring `f(c)−f(θ)=c³` then shows that `c−θ` is a unit at every such place. In each of the three embeddings at 151, c has valuation 1 and `c−θ` is a unit congruent to 9, so u has valuation 1. Theorems `excluded_norm`, `excluded_unit`, `excluded_before`, `excluded_at` and `excluded_quadrics` verify each step and rule out any global solution of the quadrics for this u. [Explicit class](../lean/Scale133GenusTwoGlobal151Descent.lean)

Let C be the old candidate set with square norm and even exponents outside S, before any local tests. Let B be its subset passing the three tests at 151. Translating a member of B by [u] stays in C and fails the local tests. The theorem `two_copies` constructs an injection `Bool × B ↪ C` without any finiteness hypothesis. If C is finite, `half_bound` gives `2·#B ≤ #C`. The new restriction can also be intersected with any specified family of the earlier local tests. [Injection and cardinal inequality](../lean/Scale133GenusTwoGlobal151Descent.lean)

## Remaining arithmetic

For any family of other tests, `upper_of_restricted` takes an embedding of the remaining candidates into `Fin 4` and proves the required embedding of `E(F)/2E(F)` into `Fin 4` via `upper_iff_quadrics`. It has no finite-generation or rank hypothesis. The three local tests have been computed exhaustively for the degree-one embeddings at 151. The remaining work is to bound the number of surviving global classes using square-norm classes with even exponents off S, including S-unit generators and possible S-class-group 2-torsion, or exclude further global solutions of the quadrics. The quadratic local factors over 151 are available for additional tests. [Exact global equivalence](../lean/Scale133GenusTwoGlobalQuadrics.lean) · [Restricted candidate implication](../lean/Scale133GenusTwoGlobal151Descent.lean)

All new declarations use the namespace `OMA.SemiMagicCubes.Scale133Global.At151`. The transcript lists every new theorem, source and object hash, pinned toolchain and exact sequential command. [Lean 4.33.1 transcript](../evidence/Scale133GenusTwoGlobal151_kernel.log)
