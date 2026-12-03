# The ordinary unit image at 151 and an independent dyadic exclusion

The eight ordinary norm-square unit classes of the scale-133 degree-nine field have **one** image under the three restrictions to ℚ₁₅₁. That image is (1,1,1). A valuation test at a degree-one dyadic place eliminates exactly half of the candidates remaining after 151. All eight ordinary classes survive both tests. [Exact image and survivor counts](../lean/Scale133GenusTwoGlobalTwoTests.lean)

Write F = ℚ(τ), τ³ = 152551, k = 257908/1147, f(X) = X³ + (3X−k)², E given by y² = f(x), and L = F(θ) with f(θ) = 0. The ordinary classes are classes in L×/L×² represented by a unit of the full ring of integers whose norm to F is square. The previously certified size is eight. [Field and curve](../lean/Scale133GenusTwoGlobalField.lean) · [Ordinary-unit definitions and count](../lean/Scale133GenusTwoGlobalUnitNorm.lean)

## Exact image at 151

Fix any embedding j of L into ℚ₁₅₁. For u in L× with square relative norm, `test_iff_even` proves that j(u) is a square precisely when its valuation is even. This statement holds for arbitrary field elements of square relative norm, including nonintegral representatives. In particular every ordinary unit has valuation zero. The earlier bijection `place_bijective` enumerates all three embeddings. The new `ordinary_three`, `ordinary_survivors_card` and `ordinary_image151` give the individual restrictions, survivor count and image set, respectively. [Three embeddings](../lean/Scale133GenusTwoGlobal151Three.lean) · [Square criterion](../lean/Scale133GenusTwoGlobalOrdinary151.lean) · [Exact image set](../lean/Scale133GenusTwoGlobalTwoTests.lean)

The proof computes the relative cubic norm of a+bθ+cθ² by the determinant of its multiplication matrix. With t = j(θ), the cubic splits off X−t. The second norm factor has the form r²−Δs², where Δ = −27k³(k+4). When the relative norm is a square, dividing by that factor gives a representation j(u) = A²−ΔB². The valuation of Δ at 151 is three. For nonzero terms, the two valuations on the right have opposite parity. If j(u) has even valuation, the square term dominates, and j(u)/A² lies at distance less than one from 1. Hensel's lemma gives a square root. The converse follows by taking the valuation of a square. [Cubic norm and factorization](../lean/Scale133GenusTwoGlobalNormForm.lean) · [Norm form and Hensel argument](../lean/Scale133GenusTwoGlobalOrdinary151.lean)

## Two independent exclusions

At 2, Hensel lifting the two defining cubics produces an embedding j₂ with t = j₂(θ) congruent to 1 modulo 2. At this branch f′(t) is a unit. Every globally soluble class has even valuation under j₂. For an affine point, writing d = x−θ gives y² = d(d²+(3θ+9)d+f′(θ)). When d has positive valuation the second factor is a unit. For negative valuation its d² term dominates. The origin has representative 1. This proves the parity obstruction for every point, including nonintegral coordinates. [Dyadic embedding and parity proof](../lean/Scale133GenusTwoGlobalDyadicPlace.lean)

Put c = k/3, D = f′(θ), n = N(L/F)(D) = 27k³(k+4), u = c(c−θ) and v = nDu. Both are S-units of square relative norm, for S above 2, 3, 7, 13, 31, 37, 61, 151 and 631. The entries in the middle column apply to each of the three embeddings. [Original class u](../lean/Scale133GenusTwoGlobal151Descent.lean) · [Explicit class v, relative norms and valuations](../lean/Scale133GenusTwoGlobalIndependentUnit.lean) · [Independence](../lean/Scale133GenusTwoGlobalTwoTests.lean)

| Candidate | Valuation at each 151 place | Valuation at the chosen dyadic place |
|---|---:|---:|
| u | 1 | 2 |
| v | 4 | 13 |

Thus u fails at 151 and passes the dyadic parity test. The class v passes at 151 and fails dyadic parity. Theorem `extra_quadrics` explicitly rules out any global solution of the two ternary quadrics for v. [Characters and quadric exclusion](../lean/Scale133GenusTwoGlobalTwoTests.lean)

## Global consequences and open implications

Let C be the original square-norm candidates with even valuations outside S, B the subset passing 151, and T the members of B passing dyadic parity. Translation by v pairs the two dyadic parity classes in B. Theorems `dyadicCopies_surjective`, `dyadic_half_exact` and `quarter_bound` prove 2·#T = #B and 4·#T ≤ #C. The actual elliptic quotient embeds in T via `kummerBoth`. Combining this with the earlier support and class-group bound gives `quotient_two_tests`, namely #(E(F)/2E(F)) ≤ 2⁶⁴·h₂, where h₂ is the number of ideal classes of L of order dividing two. [Earlier global bound](../lean/Scale133GenusTwoGlobalRamifiedSupport.lean) · [New bounds](../lean/Scale133GenusTwoGlobalTwoTests.lean)

Theorems `ordinary_after_both`, `eight_survive` and `survivors_no_four` prove that all eight ordinary classes remain in T and that T itself cannot embed into Fin 4. The number of these eight satisfying the global quadrics is still unknown. The four-class target asks for an embedding of the **globally soluble** classes into Fin 4, as expressed by `upper_iff_quadrics`. The dyadic condition here tests parity at one specified embedding. The full dyadic local image and h₂ remain uncomputed. [Soluble classes and elliptic quotient](../lean/Scale133GenusTwoGlobalQuadrics.lean) · [Limits of these tests](../lean/Scale133GenusTwoGlobalTwoTests.lean)

The dyadic place module uses namespace `OMA.SemiMagicCubes.Scale133Global.Dyadic`. The other four new modules use `OMA.SemiMagicCubes.Scale133Global.UnitImage`. [Pinned kernel transcript and hashes](../evidence/Scale133GenusTwoGlobalOrdinaryImage_kernel.log)
