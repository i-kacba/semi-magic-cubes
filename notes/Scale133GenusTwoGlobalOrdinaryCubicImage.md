# Scale 133. The ordinary cubic unit and the remaining dyadic character

The eight ordinary classes are the square classes in L× represented by units of the full ring of integers with square norm to F. Here F = ℚ(τ), τ³ = 152551, k = 257908/1147, K = ℚ(θ), θ³+(3θ−k)²=0, and L=F(θ). Write N for the relative norm from L to F and j₂ for the chosen embedding of L in ℚ₂ with j₂(θ) odd. The exact intersection of the eight ordinary classes with classes from K× is **{1,[u]}**. Both survive at j₂. Deciding whether four or eight ordinary classes survive now amounts to evaluating a character on a group of order four. [Earlier dyadic test](Scale133GenusTwoGlobalDyadicImage.md) · [Intersection](../lean/Scale133GenusTwoGlobalOrdinaryCubicTransfer.lean) · [Character](../lean/Scale133GenusTwoGlobalOrdinaryMixedCharacter.lean)

## An integral unit with norm one

Put m=1147, s=3-k/θ, β=m(s-1) and γ=(β²+mβ-2m²)/(4m) in K. The checked multiplication table on 1,β,γ is

```text
β² = 2631218 − 1147β + 4588γ
βγ = 75270728 + 1147γ
γ² = 37635364 + 16406β.
```

The concrete unit is `CubicUnits.unit`, the value u=x+yβ+zγ of the integer triple `CubicUnitData.u`. A 19-step formula reconstructs its three integer literals. The kernel verifies their norm and residues directly. The adjugate supplies an integral inverse, and `CubicUnits.norm_unit` identifies the relative field norm N(u)=1. PARI supplied discovery data only. [Integral order](../lean/Scale133GenusTwoGlobalOrdinaryCubic.lean) · [Integer certificate](../lean/Scale133GenusTwoGlobalOrdinaryCubicData.lean) · [Unit and inverse](../lean/Scale133GenusTwoGlobalOrdinaryCubicUnit.lean) · [Relative field norm](../lean/Scale133GenusTwoGlobalOrdinaryCubicNorm.lean)

| Chosen place | β | γ | u | Consequence |
|---|---:|---:|---:|---|
| j₂, modulo 8 | 2 | 0 | 1 | j₂(u) is a square |
| τ↦15, θ↦24 modulo 29 | 11 | 27 | 15 | u is a nonsquare in L |
| τ↦65, θ↦12 modulo 67 | 53 | 7 | 18 | u differs from every marked Kummer class |

Each odd-prime row uses a Hensel lift to an embedding of the entire field L. The residue-square tests are exhaustive finite kernel proofs. [Dyadic reduction](../lean/Scale133GenusTwoGlobalOrdinaryCubicUnit.lean) · [29-adic embedding](../lean/Scale133GenusTwoGlobalOrdinaryCubic29.lean) · [67-adic comparison](../lean/Scale133GenusTwoGlobalOrdinaryCubicMarked.lean)

## All classes obtained from the two cubic subfields

The signature computation and Dirichlet's theorem give four unit square classes in K. The sign-unit test at 2 and the nonsquare at 29 distinguish 1,-1,u,-u, proving exhaustiveness. The norm from L to K induces a left inverse to extension on field square classes since [L:K]=3. Applying that norm to an integral unit representative recovers a unit class of K. This handles all field representatives from K×, including those with denominators. Theorems `CubicUnits.intersection` and `intersection_card` identify exactly the two ordinary classes from K. [Four cubic classes](../lean/Scale133GenusTwoGlobalOrdinaryCubicImage.lean) · [Odd-degree transfer](../lean/Scale133GenusTwoGlobalOrdinaryCubicTransfer.lean)

For a∈F×, z∈K×, the relative norm c=N(z) is rational. If N(az)=a³c=y², then a=c(y/(ac))², so [az]=[cz] comes from K. Consequently every ordinary class represented by such a product or ratio passes the dyadic test. In particular `CubicUnits.strict_example_not_ordinary` excludes the entire square class of (192171343/1315609)(12-θ) from the ordinary subgroup. Its membership in the larger S-supported candidates is a separate open implication here. [Products and the previous residue-3 example](../lean/Scale133GenusTwoGlobalOrdinaryCubicProducts.lean)

## The exact remaining tests

Let H be the kernel of the unit norm on square classes, of order eight, and M=H/⟨[u]⟩. Theorem `CubicUnits.mixed_card` gives |M|=4. The simple dyadic restriction factors through `mixedCharacter` on M. Exactly four ordinary classes survive if and only if this character takes a nonidentity value. [Quotient and character](../lean/Scale133GenusTwoGlobalOrdinaryMixedCharacter.lean)

There is an equivalent test on **any** integral unit w of L. Put d(w)=j₂(w) mod 8, and compare d(w) with d(Nw), embedding the norm back in L. Theorem `four_iff_mismatch` gives four survivors if and only if some comparison differs. Theorem `eight_iff_match` gives eight if and only if every comparison agrees. For a mismatch, the proof constructs w³/Nw, an ordinary integral unit of norm **exactly one** and residue **3**. The cubic-subfield computation settles neither universal agreement nor existence of a mismatching mixed unit. Bounded exploration of mixed units produced no certificate. [Norm-one normalization and both equivalences](../lean/Scale133GenusTwoGlobalOrdinaryNormOne.lean)

## Consequence for the rank-two target

At the 67-adic embedding above, the cleared Kummer numerators of the marked points A,B reduce to 19 ≡ 32² and 56 ≡ 18² modulo 67. Their clearing factors are units, and Hensel lifting gives actual squares in ℚ₆₇. The residue 18 of u is a nonsquare. Thus `At67.outside_marks` distinguishes [u] from all four Kummer classes of 0,A,B,A+B. [67-adic separation](../lean/Scale133GenusTwoGlobalOrdinaryCubicMarked.lean)

The unconditional implication `At67.upper_excludes_unit` says that an embedding E(F)/2E(F)↪Fin 4 forces [u] outside the globally soluble classes. Conversely, if [u] is globally soluble, `At67.rank_three_if_soluble` gives 3 ≤ Module.finrank ℤ E(F) under the explicit instance `[Module.Finite ℤ G]`. Solubility of this concrete class, the global upper bound, and the dyadic character on M remain open. The previously proved lower bound 2 ≤ Module.rank ℤ E(F) holds unconditionally. [Rank implication](../lean/Scale133GenusTwoGlobalOrdinaryCubicMarked.lean) · [Marked independence and coverage criterion](../lean/Scale133GenusTwoGlobalMarkedSpan.lean)

All declaration names use the prefix `OMA.SemiMagicCubes.Scale133Global`. The eleven source modules were checked with Lean 4.33.1. Their `#print axioms` output uses only `propext`, `Classical.choice` and `Quot.sound` as applicable. [Kernel transcript, pins and SHA-256 hashes](../evidence/Scale133GenusTwoGlobalOrdinaryCubicImage_kernel.log)
