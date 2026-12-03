# Kernel coverage of the scale-133 H₁ sieve

Let `a/w,b/w,c/w` be the positive roots in a compatible row. They satisfy `b³ = a³+152551w³` and `c³ = a³+8727992w³`. The two known rows are `(24,55,206)` and `(115,178,619)/3`. Write `A,B` for their points on the first elliptic quotient over `F = Q(τ)`, where `τ³ = 152551`. The three marked coefficient pairs are `(0,0), (1,0), (0,1)`.

## Finite conclusions

| Inputs | Kernel conclusion |
| --- | --- |
| Integer gap equations alone | At 1321 the two elliptic characters both vanish exactly when `1321 ∣ w`. If `1321 ∤ w`, then `a,b,c` are all nonzero modulo 1321. At 571 a row cannot be in the simultaneous local coset `A+B+64E` at the two chosen embeddings. |
| Common coefficient pair at 571 and 1213 modulo 64 | Reduction modulo 32 leaves only the three marked pairs, hence also only those three modulo 2 and 4. Each individual mask at 571, 1213, 1321, 1741 and 3517 admits an odd/odd pair, so two masks are necessary within these five mod-64 masks. |
| Common coefficient pair at 571, 1321 and 1741 modulo 64 | Only the three marked pairs survive modulo 64. At 1321 the two characters uniquely recover both coefficients. |
| A lift of these pairs modulo 128 at 3517 | Each has just one allowed lift. The same three pairs survive modulo 128. At 1213 the extra bit fixes the first affine abscissa. |

The two-prime test first intersects the masks at the common level 64. Projecting each mask to parity before intersecting would lose information.

Let `L = 571·1213·1321·1741·3517 = 5602358111542351`. For every integer row with a common representation at the five primes, `row_congruences128` gives

```
1321 ∣ w   or   103ab ≡ 660cw (mod L)   or   1857ab ≡ 20470cw (mod L).
```

`marked_realized` supplies representatives of all three classes at these places using the projective row `(1,1,1,0)` and the two known affine rows. The origin class gives the first divisor. The other classes fix the reduced first-quotient abscissa `u=ab/(cw)` to `660/103` and `20470/1857` respectively. The two integer separations are nonzero for an unknown positive base. The criterion `unknown_primitive` takes a literal `ThirdRowDenominator.Compatible T`, excludes the two known values of `T`, and supplies the canonical denominator `T.den=133w³` and both inequalities on the starting cube. [Small sieves](../lean/Scale133GenusTwoLocalSieve.lean) · [Lift to 128](../lean/Scale133GenusTwoLocalLift.lean) · [Unknown bases](../lean/Scale133GenusTwoLocalHeight.lean) · [Combined congruences](../lean/Scale133GenusTwoLocalResult.lean)

## What the kernel verifies

All elliptic sums are identified with addition on Mathlib’s `WeierstrassCurve.Affine.Point` for `Y²=X³+(3X−k)²`, with `k=4(8727992−152551)/152551`. For each prime the kernel checks a square-root table on every square, covers the two possible ordinates above every abscissa, and verifies a walk by two fixed elliptic increments through all points. A proposed character respects translation by both increments. Induction along the walk proves a genuine additive homomorphism on the entire finite group. The residue coordinates, table sizes and candidate generators are untrusted data. [Group proof](../lean/Scale133GenusTwoLocalGroup.lean) · [Higher character](../lean/Scale133GenusTwoLocalHigher.lean)

The cube tables cover every residue cube and its possible roots. The row test enumerates every admissible start and all three possible abscissae over it. The charts include `w=0`, `c=0` and `u+τ=0`. The first two reduce to `(0,k)` and `(0,−k)` respectively, and the last to the elliptic origin. `local_point` proves that each raw chart from the gap equations represents a nonsingular point. For a common representation `R=iA+jB+128Q`, the two places use the same `i,j`; the residual `Q` may specialize to different local points. [Row coverage](../lean/Scale133GenusTwoLocalRows.lean) · [Specialization interface](../lean/Scale133GenusTwoLocalGlobal.lean)

At 1321 the two primary coordinates for `A,B` form the columns `(17,19)` and `(56,59)` modulo 64. Their determinant is 3 modulo 64, so the kernel recovers the coefficients from the two characters. They specialize to `(1,1)` and `(0,1)` modulo 2. Consequently an embedding `G/2G ↪ Fin 4` and two specialization homomorphisms above 1321 already imply that `A,B` span `G/2G`. Repeated doubling proves spanning at every power of two. At 3517 the mod-128 determinant is 109, with inverse 101. [Parity and global upper bound](../lean/Scale133GenusTwoLocalParity.lean) · [Higher matrix](../lean/Scale133GenusTwoLocalLift.lean)

## Mathematical inputs remaining for the height

`height128` is a conditional theorem. Applied to the previously computed modulus products, the open inputs are the following.

1. Prove the global upper bound `#(E(F)/2E(F)) ≤ 4`. One route is finite generation, rank at most two, and trivial rational 2-torsion over `F`. The earlier external rank descent and the trace-zero isogeny supply the proposed rank argument. Independence modulo two and all doubling lifts follow in Lean from the two good-reduction maps at 1321.
2. Construct the good-reduction homomorphisms for the arithmetic curve and identify the images of the rational row and the two marked points with the stated charts, including the projective exceptional cases. `common128_from_upper` uses two degree-one places above each of the five certified primes. The residual prime calculation also needs the corresponding specializations at its places.
3. Prove the residual branch divisibilities. For the origin, the product of the remaining 51 primes must divide `w`. For the two affine branches, the products of the remaining 84 and 85 primes must divide `abs(103ab−660cw)` and `abs(1857ab−20470cw)` respectively. There are 96 distinct primes left in the union. The theorem checks the exact product factorizations, coprimality, nonzero separations and the numerical height conversion. [Exact cofactors and height implication](../lean/Scale133GenusTwoLocalResult.lean) · [Original prime lists](../evidence/scale133_genus_two_height_marked.log)

The existing external proof of input 3 uses coefficients modulo 8192. Starting with the kernel classes at 128, the finite inverse-map replay needs only 16927 for the lifts to 256 and 512, and 49297 for the lifts to 1024, 2048, 4096 and 8192. Each step tests the twelve successors of the three allowed classes. These two higher-prime checks and the remaining branch checks are external. The row inequalities and the conversion from the three products to `w > 10^183` have kernel proofs. [Two-prime replay](../evidence/scale133_genus_two_local_lift.log) · [External branch verification](../evidence/scale133_genus_two_height_replay.log) · [Height conversion](../lean/Scale133GenusTwoHeight.lean)

## Reproduction

From this directory, `python3 -B scale133_genus_two_local_certificates.py` regenerates the five untrusted tables. The pinned Lean 4.33.1 transcript records the sequential module commands, SHA-256 values, and `#print axioms` output. [Generator](../evidence/scale133_genus_two_local_certificates.py) · [Kernel transcript](../evidence/scale133_genus_two_local_kernel.log)
