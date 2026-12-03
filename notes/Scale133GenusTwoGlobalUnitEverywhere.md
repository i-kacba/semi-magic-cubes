# The explicit cubic unit in every local Kummer image

Let F=ℚ(τ) with τ³=152551, k=257908/1147, f(x)=x³+(3x-k)², K=ℚ(θ) with f(θ)=0, and L=F(θ). The first elliptic quotient E has equation y²=f(x). Write u for the concrete integral unit `CubicUnits.unit` of K, viewed in L by `CubicUnits.inc`. The earlier field computation proves that u has relative norm one and separates its square class from the four marks. [Unit and marked classes](Scale133GenusTwoGlobalOrdinaryCubicImage.md)

**At every place v of F, the class of u occurs as the Kummer class of a nonsingular affine point of E(Fᵥ).** The theorem `UnitLocal.everywhere_outside_marks` quantifies over all height-one primes of the full ring of integers and all infinite places of F. It takes no arithmetic hypotheses. In each completion R=Fᵥ, `LocalPoint R` supplies x∈ℚ, 0≠y∈R, and a unit w∈(R⊗_F L)ˣ such that (x,y) is nonsingular and x−θ=u w² in the entire tensor algebra. Its definition uses the natural maps from both factors. In particular it uses a single point for all cubic components above a given v. [Local point and scalar extension](../lean/Scale133GenusTwoGlobalUnitEverywhere.lean) · [All completions](../lean/Scale133GenusTwoGlobalUnitCompletions.lean)

## The nine support primes and 67

For each prime dividing P=243874844145114=2·3·7·13·31·37·61·67·151·631, one abscissa works simultaneously over ℚₚ and every completion of F above p.

```text
x = 1044974794478187 / 1147²
```

The integer certificates give f(x)=a²(1+4Pb) and x−θ=u A²(1+4PB) with explicit factors a∈ℚ, A∈K, an integer b, and B an integral linear combination of 1, β and γ. Scalar Hensel lifting gives the ordinate. In the cubic algebra, writing z=b'-Pz² in the coordinates of 1, β and γ gives a strict contraction on three p-adic coordinates. Its fixed point satisfies (1+2Pz)²=1+4P b'. The same contraction applies at 2. [Integral congruences](../lean/Scale133GenusTwoGlobalUnitLocalData.lean) · [Global identities](../lean/Scale133GenusTwoGlobalUnitLocalFrame.lean) · [Simultaneous lift](../lean/Scale133GenusTwoGlobalUnitLocalLift.lean) · [Local representatives](../lean/Scale133GenusTwoGlobalUnitLocalFinite.lean)

At the embedding above 67 with τ≡65 and θ≡12, the four marked classes are squares and u has nonsquare residue 18. The common abscissa reduces to 44. There, f(44)≡5² and 44−12≡18·21² modulo 67. The simultaneous lift gives the point over the completion. Thus the local Kummer image contains an element outside the four localized marks even at the place which distinguishes u globally. [67-adic comparison](../lean/Scale133GenusTwoGlobalOrdinaryCubicMarked.lean) · [67-adic realization](../lean/Scale133GenusTwoGlobalUnitLocalFinite.lean)

## A finite certificate for all remaining primes

Four exact identities over K and ℚ give xᵢ−θ=dᵢ u Wᵢ² and f(xᵢ)=dᵢ yᵢ². A square root of dᵢ in any characteristic-zero field therefore produces an affine representative at xᵢ.

| i | dᵢ | xᵢ |
|---|---:|---:|
| 0 | 525829533 | 46847428869004/21208457831 |
| 1 | 368431226122 | −160502241486377/3315881035098 |
| 2 | 6306 | −98022594109/42445712275 |
| 3 | 868016337 | −359230808/289338779 |

The first three radicands have product 1105293678366². For any odd prime not dividing this product, the three nonzero quadratic characters multiply to +1, so at least one equals +1. Its residue root lifts to ℚₚ. The only prime factors of the square root of the product are 2,3,17,31,37,89,101,1051. The direct lift above covers 2,3,31,37. For the other four primes, d₃ has nonzero square roots 3,7,4,416 modulo 17,89,101,1051, respectively. This proof treats all odd primes outside that explicit support by one argument, independently of reduction type. [Integer rows and factorization](../lean/Scale133GenusTwoGlobalUnitCoverData.lean) · [Twist identities](../lean/Scale133GenusTwoGlobalUnitCoverValue.lean) · [Every prime](../lean/Scale133GenusTwoGlobalUnitCoverPrimes.lean)

For real and complex places one can take x=0. Positivity at the unique real place of K and square roots in the complex components give a square root of u in ℝ⊗_ℚ K. The identity −θ=s² gives the desired square multiplier for the point at x=0. [Archimedean places](../lean/Scale133GenusTwoGlobalUnitLocalArch.lean)

## Global implication and open questions

The explicit global question is whether `CubicUnits.extend CubicUnits.gen ∈ solubleClasses`, equivalently whether some point of E(F) represents the class. The preceding local conditions all hold. The marked upper bound `Nonempty ((G ⧸ twice G) ↪ Fin 4)` would prove global insolubility. Conversely a global point would imply `3 ≤ Module.finrank ℤ G` with the explicit hypothesis `[Module.Finite ℤ G]`. Both the upper bound and global solubility remain open. Existence of a mixed ordinary square-norm unit of dyadic residue 3 is a separate open question. The unit tested here has dyadic residue 1. [Global implications](../lean/Scale133GenusTwoGlobalOrdinaryCubicMarked.lean) · [Dyadic criterion](../lean/Scale133GenusTwoGlobalOrdinaryNormOne.lean)

PARI assisted discovery of the twist data using a conic parametrization and quartic search. The proof checks each supplied row by exact integer and rational identities and identifies the concrete unit by an independent coordinate certificate. The kernel transcript includes Lean and mathlib pins, SHA-256 hashes, commands and axiom lists. [Kernel transcript](../evidence/Scale133GenusTwoGlobalUnitEverywhere_kernel.log)
