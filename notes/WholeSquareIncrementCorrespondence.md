# Finite correspondences from permuting the five additive coordinates

For a sorted positive full cube grid, use the five adjacent additive coordinates
\[
 t=g_{00}^3,\quad
 a=g_{10}^3-t,\quad b=g_{20}^3-g_{10}^3,\quad
 c=g_{01}^3-t,\quad d=g_{02}^3-g_{01}^3 .
\]
They are positive. All nine cube values are \(t+u_i+v_j\), for \(u=(0,a,a+b)\), \(v=(0,c,c+d)\). The least and greatest cube values are \(t\) and \(t+a+b+c+d\).

## The finite family and primitive height

An invertible linear automorphism of the ordered additive value cone that preserves the integer lattice has to permute the five coordinates. Indeed the closure of the positive orthant has the five coordinate axes as its extreme rays. The matrix and its inverse being integral force each positive multiplier on these rays to be one. This describes the integral cone automorphisms, with the finite degree of the root correspondence measured over the projective additive base.

Every rational projective arrow coming from one of these permutations has **the same primitive least and greatest root as its source**. The sum of the five coordinates is invariant, so the top cube \(Z^3\) is unchanged in the source normalization. Any rational projective target can therefore be normalized by a rational root scale to have that same top root. In this normalization all nine target cube values are integers. A rational cube root of an integer is integral. A prime dividing all target roots divides all five target increments, hence all five source increments and all source roots. The normalized target is already primitive. Finally, a permutation moving \(t\) would make the target pivot a difference of two distinct positive cubes. Fermat at exponent three excludes a rational root there. Thus all eligible permutations fix \(t\), and both \(Z\) and \(W=Z-m\) remain fixed. Strict order of the two axes follows from the positive increments, and positivity plus the signed cube-progression theorem give pairwise distinct cells when all nine cube tests pass. [Full transfer in Lean](../lean/WholeSquareIncrementCorrespondence.lean)

This rules out a strict height decrease anywhere in this family, including after any sequence of successful rational arrows. It makes no size assumption on \(D\) or \(W/Z\).

## A degree-nine whole-grid correspondence

Swap \(a,c\), the two first increments. The seven shared cube values are \(t,t+a,t+c,t+a+c,t+a+c+d,t+a+b+c,t+a+b+c+d\). The two new ones are \(t+a+d\) and \(t+c+b\). Each is positive. A rational arrow exists exactly when both are rational cubes, since the seven remaining roots come from the source. It changes both axes when \(a\ne c\). Pairwise distinctness of the source already forces \(a\ne c\).

The two hyperplane arrangements overlap in seven of their nine forms. Normalize by their common form \(t\). Over the algebraic closure, the ratios of the ten distinct nonpivot forms to \(t\) are independent modulo cubes, by the simple zero of each on its own hyperplane. Therefore the component with equal root ratios on the shared forms has degree \(3^{10}\) over the base, and degree \(3^{10}/3^8=9\) over each full root fourfold. The matching of the common ratios is forced on every rational arrow by injectivity of cubing over \(\mathbb Q\). Lean checks the overlap and the two cube tests. The function-field count uses Kummer theory as in the two-axis half-step construction. [Earlier degree calculation](WholeSquareCanonicalRigidity.md) · [Overlap and rational lift criterion](../lean/WholeSquareIncrementCorrespondence.lean)

Nine is the least degree among the pivot-preserving permutations other than identity and transposition. Label each form by the subset of the four gaps that it uses. Changing the set of singleton labels \(\{a,c\}\) loses at least one singleton form and one triple form, since the two triples omit \(b,d\), respectively. If the set is preserved, transpose the axes if needed to fix both singleton labels. The only remaining nonidentity permutation swaps \(b,d\), losing both two-gap forms \(\{a,b\}\) and \(\{c,d\}\). The same Kummer argument gives at least two new radicals in every case.

## Which common root divisors can change

For a primitive integral arrow let \(G\) be the gcd of the nine cube differences from the pivot. This is the gcd of \(a,b,c,d\). It is invariant, and the common root divisor \(D'\) of the target divides \(G\). If \(G=1\), every target still has \(D'=1\).

At a prime \(p\mid G\), the common pivot is a unit by primitivity. At inert primes \(p\equiv2\bmod3\), the quadratic factor of a difference of cubes is a unit when the pivot is a unit, so the full prime-power divisibility on root differences is invariant. At 3, reduction gives \(x^3=x\) modulo 3. If all cubes agree modulo 3, all roots agree there, and for unequal roots the unit-pivot identity is
\[
 v_3(x^3-m^3)=v_3(x-m)+1.
\]
Thus the full 3-part of the root gcd is invariant as well. At a split prime, put \(e=v_p(G)>0\). If every root reduces to the pivot's root phase modulo \(p\), the common root depth is \(e\), because the quadratic factor reduces to \(3m^2\). If any cell reduces to a different phase, the common root depth is zero. Consequently from \(D=1\) a gain can only use full powers of split primes already in the source's \(G\). [Cube-divisor invariance](../lean/WholeSquareIncrementCorrespondence.lean) · [Inert and ramified prime powers](../lean/WholeSquareIncrementPrimeDepth.lean)

The sharp normalized height bound applies at the unchanged extremes of any target. If a target gains a split block \(p^e\), its normalized width is \(W/p^e\), so \((p^e)^3Z^2<W^3<Z^3\). In particular a split block \(p^e\) of \(G\) with \((p^e)^3\ge Z\) cannot contribute even one power of \(p\) to the target root gcd. [Sharp bound](../lean/WholeSquareAffineMinorUnitGrid.lean)

Both outcomes of the split test occur in the local relaxation. Put \((t,a,b,c,d)=(1,s,3s,10s,17s)\) with \(s=7^e\), \(e\ge1\). In units of \(s\) the source offsets from one are
\[
 \begin{pmatrix}0&10&27\\1&11&28\\4&14&31\end{pmatrix}
 \quad\text{and the target offsets are}\quad
 \begin{pmatrix}0&1&18\\10&11&28\\13&14&31\end{pmatrix}.
\]
Both tables are positive and distinct over the reals after adding one and extracting real roots. Their real root widths are asymptotic to their largest roots. At 7 every value has a root in \(1+7^e\mathbb Z_7\) by Hensel. Use these roots in the target and in the seven shared cells. Multiply the source root at the unshared location \((0,2)\) by the unique cube root of unity congruent to 2 modulo 7. Then the source common root depth is zero and the target depth is exactly \(e\), as a value with offset \(s\) has depth exactly \(e\). Alternatively put the same nontrivial phase on the shared maximum root in both tables. The four gap coefficients are superincreasing, so all their subset sums are distinct under every permutation. Every pivot-preserving permutation with the shared extremes matched then has common depth zero at 7. These constructions use completions, with rational cubeness over \(\mathbb Q\) still required for a physical arrow. [Residue certificate](../lean/WholeSquareIncrementCorrespondence.lean)

## Kernel checks

The height and primitive transfer, exact two-value lift test, branch overlap and residue control are checked in Lean 4.33.1. The accompanying depth module checks all inert and ramified prime powers and the recovery of the full depth at primes away from three when all residues agree. The Kummer degree uses the written simple-zero argument above. [Correspondence audit](../evidence/WholeSquareIncrementCorrespondence.kernel.log) · [Prime-depth audit](../evidence/WholeSquareIncrementPrimeDepth.kernel.log)

## Boundary of the descent test

A birational reparametrization of the full root fourfold can be composed with the inverse chart to obtain a rational self-map. The established classification makes it a coordinate action preserving primitive height. In the Xiao chart, assigning new positive row and column scales to the same residual cube matrix also preserves the normalized balanced matrix by scaling uniqueness. The neighbor-content reduction can reduce some roots, but its rectangle closure hypotheses and obstruction are independent of these chart operations. The degree-nine correspondence above retains genuine new cube tests even though it preserves height at every rational arrow. A rational selection with growing root content on the remaining split-supported inputs, or a correspondence outside these integral cone automorphisms that decreases height, still needs a global arithmetic argument. [Full-model classification](WholeSquareCanonicalRigidity.md) · [Xiao scaling](WholeSquareXiaoMatching.md) · [Neighbor-content reduction](WholeSquareCornerDescent.md)
