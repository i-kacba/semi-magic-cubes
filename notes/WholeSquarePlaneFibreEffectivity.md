# Effective tests on a supplied Plane tie fibre

The two supplied arm readings fix the projective profile in the tie chart. Use the existing determinant formulas to recover its four anchored rectangle roots and reject the pair if a required positive cube root is absent. In the aligned chart the four anchored roots are \(pr,r,r,qr\), so
\[
 (pr)^3=1-L,\qquad r^3=1-TL,\qquad (qr)^3=1-T^2L.
\]
Choose the alignment with \(T>1\). The rank-preserving chart has \(L>0\) and the reversed chart \(L<0\). The positive axial lifts are given by the four inverse root cubes
\[
 1-x,\quad 1-Tx,\quad 1-L/x,\quad 1-TL/x .
\]
All nine projective roots are supplied once these four pass and the four anchors are rooted. Applying the chart's physical order and distinctness checks and clearing the positive primitive representative retrieves the grids. The normalized *affine* four-gap shape still varies with \(x\). [Arm readings](WholeSquareTieEllipticPair.md) · [Aligned charts](WholeSquareTieFibreTrace.md) · [Reconstruction](../lean/WholeSquareFibreArithmetic.lean)

## What the bounded common scale sees

For any reindexing of an integral primitive grid let \(m\) be the pivot and \(a_1,\ldots,a_4\) the four other roots on its two axes. The common cube-gap gcd \(G\) is
\[
 G=\gcd_{i=1}^{4}\left|\operatorname{num}\frac{a_i^3-m^3}{a_i^3}\right|.
\tag{1}
\]
The four pivot-referenced differences generate the ideal of all axis gaps by additivity. All roots are prime to \(G\), so reducing the four fractions preserves the whole contribution of \(G\). Each reduced numerator divides its original cube difference, giving the reverse divisibility. This uses the primitive grid itself and permits reversed axes or signed differences. [Lean identity](../lean/WholeSquarePlaneFibreEffectivity.lean)

The four reduced fractions in the aligned chart are \(x,Tx,L/x,TL/x\). For any prime put \(a=v_p(T)\), \(\lambda=v_p(L)\) and \(k=v_p(x)\). The exact result is
\[
 v_p(G)=\max\bigl(0,\min(0,a)+\min(k,\lambda-k)\bigr).
\tag{2}
\]
Indeed a nonzero reduced numerator has exponent \(\max(0,v_p(\text{fraction}))\). The formal lemma gives the equivalent test for \(p^n\mid G\) for every \(n>0\). It also applies to the gcd in (1) on an arbitrary rational parameter, before checking for physical roots. The upper bound from any fixed rectangle defect remains valid. Formula (2) gives the extra information needed here. Exact \(G\) imposes conditions only at primes dividing the numerator of \(L\). At every other prime, even fixing the value of \(G\) leaves the valuation of \(x\) unrestricted by this test. [Earlier defect divisibility](../lean/WholeSquareBandNumerator.lean) · [Prime-power equivalence](../lean/WholeSquarePlaneFibreEffectivity.lean)

This leaves both kinds of prime support used in effective methods open. Exclude 3, the primes of the rooted profile coefficients, and the pair determinants of the six distinct branch marks \(0,\infty,1,1/T,L,TL\). At a fresh inert prime \(p\equiv2\pmod3\), choose distance of valuation \(3h\) to any one branch, using \(x=p^{-3h}\) at infinity. The four radicands then have valuations in \(\{0,\pm3h\}\); unit cubes lift by Hensel since cubing is bijective in the residue field. The anchor roots are already rational \(p\)-units. The resulting primitive local table, scaled by a power of \(p\) so its minimum valuation is zero, has exactly one unit line.

| Branch approached | Unit line in the aligned chart |
| --- | --- |
| \(0\) | pivot column |
| \(\infty\) | pivot row |
| \(1\) | first nonpivot row |
| \(1/T\) | second nonpivot row |
| \(L\) | first nonpivot column |
| \(TL\) | second nonpivot column |

For example, near \(1\) just the first inverse row cube vanishes at depth \(3h\). Its three physical roots have valuation zero after scaling, and the other six have valuation \(h\). Near \(0\) both nonpivot inverse column cubes have poles at depth \(3h\), leaving the pivot column as the unit line. The four other cases follow by using the indicated row, column or reciprocal parameter.

Every triple of distinct cells meets at least one of the six lines in exactly one cell. At the prime for that line, two of its roots are nonunits and the third is a unit. In the reduced ordinary-step triple \(r,V-r,V\) for \((x_2-x_1)/(x_3-x_1)=r/V\), the separation between the two nonunits contributes \(p\). A separation between a unit and a nonunit makes the common step divisor prime to \(p\), so the new factor survives reduction. Assign six different fresh inert primes to the six lines. Weak approximation realizes these six open local conditions simultaneously on rational parameters, preserving any prescribed open real chamber and any existing local choices at the finitely many bad places. Formula (2) then leaves the same common numerator as at those bad places. Each branch form has a fresh prime and each ordinary triple has a fresh prime in a reduced step. This applies to every specified finite set of places and every previously locally admissible common numerator. It asserts local cubeness at the prescribed places. The four roots over \(\mathbb Q\) still require a global test. [Earlier single-branch lifts and integral models](WholeSquareEffectiveDefectProfile.md) · [The ordinary-step method](WholeSquareEffectiveShapeForms.md) · [Checked line incidence and reduction](../lean/WholeSquarePlaneFibreEffectivity.lean)

In particular an input \(G\le B_G\) gives no \(S\)-integrality input for any of the six branch-form charts or the reduced ordinary-step method. The former needs actual support of one branch form. The latter used the normalized affine width \(M\) to control the coefficient primes. On this fibre \(M=(Z^3-m_{\min}^3)/G\) still moves.

## A second effective rank criterion

The three existing maps to the common \(j=0\) curve \(E_T\) have degrees \(27,27,54\) and disjoint character spaces. A certified upper rank of two gives the existing effective height cutoff. A lower bound from three independent rational anchor images could rule out that test on a particular profile. An upper rank certificate or an independent relation between the evaluated moving marks is needed to apply it. [Three-map criterion and height comparison](WholeSquareTieDemjanenko.md)

The four anchored ratios give the following three repeated rectangle readings, with the three unordered pairs on each axis in the order \(01,02,12\):
\[
 \begin{pmatrix}
 pr&r&1/p\\
 r&qr&q\\
 1/p&q&pq
 \end{pmatrix}.
\]
When sorting the physical axes, take reciprocals as needed to put ratios in \((0,1)\). Equal ratios stay equal because exactly the orientation giving a value below 1 is used. For each of the readings \(r,1/p,q\), take the two distinct rectangles with that reading. The rooted mixed-character construction gives degree-two maps from the two genus-two character curves to the same signed targets \(E_k,E_{1-k}\), where \(k\) is the corresponding cubed reading in the same orientation and
\[
 E_s:\quad Y^2=X^3+(3X+4s)^2 .
\]
The two maps from the full fibre to either common target have degree \(54\). The two underlying characters are distinct since the rectangle positions are distinct. Their Jacobian factors have orthogonal idempotents, so the off-diagonal push-pull vanishes. The sum and difference maps have degree \(108\). This gives six explicit two-map rank tests, allowing coincidences among the targets. If any target has certified rational rank at most one, the corresponding pair is dependent at every rational point. [The signed maps from the rooted mixed-character factors](WholeSquareQuinticPrym.md#the-physical-point-on-the-eighteen-mixed-characters)

The height comparison can be computed on the supplied fibre. Let \(h=h(x)\) be the standard logarithmic projective height and \(a,b,g\) the two canonical heights and their pairing. Use the abscissa maps on the elliptic target, of degree two. For the lower comparisons use the divisor \(7 U_i^*\mathcal O(1)-7x^*\mathcal O(1)\), and for the upper comparisons on the sums and differences use \(21x^*\mathcal O(1)-7 U_\pm^*\mathcal O(1)\). In both cases the degree is \(189\ge2\cdot82\). Riemann–Roch gives global generation. Compute a basis of sections in the stated projective function field and the height comparison using a generated projective map. Its nonnegative height yields a computable error. The canonical/naive height error is effective from the duplication map of the given target. Taking one common error \(C\ge0\) yields
\[
 h/2-C\le a,b,\qquad a+b\pm2g\le3h/2+C.
\]
Thus \(|g|\le h/4+3C/2\), and every quadratic form value of the two marks is bounded below by \((h/4-5C/2)(u^2+v^2)\). A nonzero rational relation modulo torsion gives \(h\le10C\).

Use any integer \(B\ge\exp(10C)\) in `boundedParameters`. It enumerates reduced positive rational parameters and tests numerator and denominator cubes for each of the four radicands. Its completeness under the explicit `TwoMapInput` is checked in Lean. Rank at most one can be certified by an algebraic descent upper bound or, when the hypotheses and values are certified, by the rank-zero or rank-one modularity and Kolyvagin criterion. At rank at least two the rank alone gives no relation for that pair. The six target ranks and the \(E_T\) rank are properties of the supplied profile. They do not follow from the ranks of the curves used to recover the arm readings. [Lean height and enumeration](../lean/WholeSquarePlaneFibreEffectivity.lean)

## Extra maps on special profiles

The six rational branch marks fall into the two consecutive triples \(\{0,L,TL\}\) and \(\{1,1/T,\infty\}\) on the real circle. The rooted mixed cross-ratios make the unordered partition unique. Any Möbius stabilizer is rational because the image of three rational points determines it, hence it preserves this partition and acts dihedrally on the six points. The partition-preserving group has only four possible dihedral actions. The known involution \(x\mapsto L/x\) swaps the blocks. Any extra map would supply the within-block reflection fixing \(L,1\) and swapping \(0,TL\) and \(1/T,\infty\). Its formula must be \((x-TL)/(Tx-1)\). Fixing 1 gives \(TL=2-T\). The anchored cubes then imply \(p^3+(pr)^3=2\), a nonconstant rational cubic progression with middle term 1, which is impossible. The same reflection test applies for either sign of \(L\). Hence the only automorphisms of the marked base are the identity and the known involution. This classifies automorphisms descending to the base. [Partition uniqueness](../lean/WholeSquareSixMarkPartition.lean) · [Checked dihedral and reflection tests](../lean/WholeSquarePlaneFibreEffectivity.lean)

The eighteen genus-two mixed factors give no new \(E_T\) maps, even at special rooted parameters. For \(k=(a/b)^3\) in lowest terms with \(a,b>0\) and \(a\ne b\),
\[
 j(E_k)=\frac{27(9-8k)^3}{k^3(1-k)}
        =\frac{27b^3(9b^3-8a^3)^3}{a^9(b^3-a^3)} .
\]
The factor \(b^3-a^3\) is coprime to \(b^3(9b^3-8a^3)^3\). Integrality would force \(b^3-a^3\mid27\), which is impossible for distinct positive cubes. Thus \(E_k\) has no CM, since CM \(j\)-invariants are algebraic integers. The other signed target \(E_{1-k}\) is geometrically isogenous to \(E_k\) and has no CM either. Geometric isogeny to \(E_T\) is excluded for both. [Signed isogeny](WholeSquareQuinticPrym.md) · [Integrality obstruction in Lean](../lean/WholeSquarePlaneFibreEffectivity.lean)

The twelve genus-three characters are exchanged in pairs by \(x\mapsto L/x\). There is also an obstruction to degree-two elliptic maps from each individual genus-three factor. In the branch triple with only two retained marks, their weights are 1 and 2, and the other triple has all weights 1. Send the weight-two mark to infinity and the other retained mark of its triple to zero. The other three marks are proportional to nonzero rational cubes, by their mixed cross-ratios with \(0,\infty\). They all lie on the same side of zero by the block order. The corresponding Picard quartic \(y^3=f_4(x)\) has four distinct real roots of \(f_4\), and has just one real hyperflex, at infinity. A finite hyperflex with nonvertical tangent would give \(f_4(x)-(\alpha+\beta x)^3=c(x-x_0)^4\). At each real root of \(f_4\), this makes \(|x-x_0|^{4/3}\) equal an affine linear function after absorbing the real cube root of \(c\). Strict convexity allows at most two such intersections. A vertical line already meets the point at infinity. Every rational automorphism is projective linear in the canonical plane quartic and fixes this unique real hyperflex, so it descends to an affine map of the base. A degree-two elliptic map would give an involution. Its base action cannot be trivial because the deck group has odd order. A reflection of the four finite roots would make the largest absolute nonzero mark the sum of the other two, contrary to Fermat at exponent three for their cubical ratios. This excludes every rational degree-two elliptic map on these Picard factors. [Projective linearity for smooth plane quartics](https://arxiv.org/html/1902.09624#S2.SS2) · [Hyperflex and reflection obstructions in Lean](../lean/WholeSquarePlaneFibreEffectivity.lean)

The two six-branch characters illustrate the remaining scope. For \(A(x)=(1-x)(1-Tx)\) and \(z=L/x\), the even character has equation \(y^3=A(x)A(z)\). Its involution fixes the three points above each of \(x=\pm\sqrt L\) over the algebraic closure, and the quotient is the already used elliptic curve. The odd character \(y^3=A(x)/A(z)\) has involution \((x,y)\mapsto(z,1/y)\), with just two fixed points. Its quotient has genus two. In the invariants \(u=x+z,\ v=y+1/y\), it has the explicit model
\[
 \bigl(2-(1+T)u+T(u^2-2L)\bigr)^2
   =(v-1)^2(v+2)(1+L-u)(1+T^2L-Tu).
\]
The field generated by \(u,v\) has index two in the odd character field. The two possible roots for \(x\) and \(y\) are linked by the equation \(y^3=A(x)/A(z)\), leaving exactly the simultaneous involution. The involution data give no further elliptic map to \(E_T\). Additional specialized maps of degree at least three from Picard factors, or elliptic factors of the two residual six-branch pieces, would need separate isogeny or morphism certificates. [Geometric character decomposition](WholeSquareTieFibreTrace.md) · [Checked quotient identity](../lean/WholeSquarePlaneFibreEffectivity.lean)

The resulting algorithm terminates on supplied profiles for which one of the certified rank tests succeeds. It can be applied to each surviving profile from the separately bounded class-3 index box once that profile has been computed. A bound for the indices gives a finite input set here. For any profile left by the rank tests, the remaining input is a rank inequality for a usable collection of maps, a certified rational-point bound on a higher-genus quotient, or another height argument. The earlier compact-type construction gives a sufficient fixed set of good reduction outside the profile primes for an auxiliary fourfold, but an effective Shafarevich estimate for its unitary signature \((1,3)\) remains an extra input. Computable point counts and the qualitative Faltings statement for the fibre give no stopping height. [Separate index bound and its scope](WholeSquareTieEllipticPairEffective.md) · [Auxiliary fourfold](WholeSquareEffectiveDefectProfile.md#modular-and-effective-shafarevich-routes)

## Kernel check

verification machine checked the module through the shared `bin/slot` with Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The source SHA-256 is `f81d594c525f58b2af00abce90fe51dbdbc5be16ca0ab9a3502e3d5a1ef1ff4e`. All 23 `#print axioms` calls report only subsets of `propext`, `Classical.choice` and `Quot.sound`. The kernel checks the exact numerator and valuation tests, the unit-line and ordinary-step arithmetic, the (j)-integrality exclusion, the character, quotient and reflection checks, the hyperflex inequality, and the rank-dependent enumeration from `TwoMapInput`. Weak approximation, the local lifting interpretation, the geometric character and automorphism arguments, and effective height and rank comparisons enter as stated written inputs. [Pinned kernel transcript](../evidence/WholeSquarePlaneFibreEffectivity.kernel.log)
