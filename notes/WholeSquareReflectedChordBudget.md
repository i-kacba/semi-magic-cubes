# The reflected chord products on the window complement

For two columns \(x,y\) ordered by their cube offsets, put \(u_i=x_{i+1}-x_i\), \(v_i=y_{i+1}-y_i\), \(\mu_i=u_i-v_i\), and \(A=u_0v_1-u_1v_0\). The row chords are the same readings after transposing. The reflected chord is
\[
  T=(x_0+y_0)\mu_1-A
    =x_2y_1-x_1y_2+x_0u_1-y_0v_1.
\]
The second equality retains the late ordinary cofactor and the difference of two single-line products. Summing cyclically cancels the latter products and gives the exact identity
\[
  T_{01}+T_{12}-T_{02}=-A_{12}^{\rm row}.
\]
Here \(A_{12}^{\rm row}\) is the affine minor of the last two rows. The transpose gives the other identity. [Algebra and divisibility in Lean](../lean/WholeSquareReflectedChordBudget.lean)

## Uniform parts of the chord budget

The gcd of the three chords against columns divides \(A_{12}^{\rm row}\). Omitting a zero chord leaves the same gcd. Let \(B\) be the product of the two axial chord gcds and put \(E_0=\gcd(E,B)\). Each of the two affine minors is positive and at most \(Z^2\), using the existing affine signs and the two products of ordinary steps. Thus \(E_0\le B\le Z^4\). From \(4Z^4N<E\) we obtain \(4N<E/E_0\). This excludes full coverage by the common gcds and retains an explicit cost for the rest. [Affine signs and caps](../lean/WholeSquareAdjugateCofactorBudget.lean) · [Paid determinant](../lean/WholeSquareDeterminantPaid.lean) · [Cutoff arithmetic](../lean/WholeSquareReflectedChordBudget.lean)

Each individual chord satisfies
\[
  |T|\le\max((x_0+y_0)\mu_1,\ u_1\mu_0)\le Z^2.
\]
The first inequality uses \(0\le A=u_1\mu_0-u_0\mu_1\le u_1\mu_0\). For the second, the first term is at most \((x_1+Z)(Z-x_1)\) and the other is a product of two bounded steps. For a sharper bound on a given shape, write \(H=y_i^3-x_i^3\), \(V_i=x_{i+1}^3-x_i^3\). The mixed rectangle estimate gives
\[
 |T|\le 6H\max\left(
  \frac{(x_0+y_0)V_1}{y_1^2x_2^2y_2},\
  \frac{u_1V_0}{y_0^2x_1^2y_1}\right).
\]
The product bound keeps only the nonzero readings. It bounds \(\gcd(E,\prod_{T\ne0}|T|)\). [Real chord cap](../lean/WholeSquareReflectedChordBudget.lean) · [Mixed rectangle cap](../lean/WholeSquareAdjugateShape.lean)

At every prime, including the ramified and nonunit cases, \(\gcd(T,\mu_1)=\gcd(A,\mu_1)\). For a nonzero chord set \(a=v_p(A)\), \(b=v_p((x_0+y_0)\mu_1)\). Its depth is \(\min(a,b)\) for unequal \(a,b\), and any extra depth for equal \(a,b\) requires cancellation of the leading terms. A separate forced factor comes from root content. A common factor \(c\) on two whole lines gives \(c^2\) in the parallel chord, and \(c\) in each of the three perpendicular chords. For the latter, reduce modulo \(c\) and use the exact vanishing of the polynomial whenever only one of its three levels can be nonzero. This survives omission of a zero parallel chord. With at most one zero on either axis and the pairwise coprimality of the six strip contents, the square of their product divides the product of the nonzero chords. The axial quotient scales remaining after this content removal are governed by the earlier exact strip ledger. At inert places with isolated nonunits the existing full determinant credit already controls the gap depth. [All-prime algebra and strip transfer](../lean/WholeSquareReflectedChordBudget.lean) · [Strip-content ledger](../lean/WholeSquareIntegralTwistContent.lean) · [Isolated inert credit](../lean/WholeSquareIsolatedNonunits.lean)

## All-unit phases

At an all-unit prime with a collision of the two lines to depth \(n\), write \(y_i=r_i x_i\) modulo \(p^n\), so \(r_i^3=1\) there. The exact chord value at this precision is
\[
 (r_1-r_2)x_1x_2+(1-r_0r_2)x_0x_2+(r_0r_1-1)x_0x_1.
\]
It vanishes as a polynomial precisely when \(r_1=r_2=r_0^{-1}\). Thus the ordinary agreement on all three steps pays its depth. For a private split gap with three distinct phases there is no polynomial charge. Two equal nontrivial phases and the opposite nontrivial phase pay the full depth on that pair if the singleton is first. The other placements can miss it. Equal nontrivial phases throughout a private pair give \((1-r_0^2)x_0u_1\), a unit when the transverse gaps are units. That constant phase has its existing charge in the root determinant. [Exact phase condition](../lean/WholeSquareReflectedChordBudget.lean) · [Determinant phase cost](WholeSquareRectangleCofactorCover.md)

For a perpendicular late collision, with \(x_2=a x_1\) and \(y_2=b y_1\) at the given precision, the expression is \((a-b)x_1y_1+(a-1)x_0x_1-(b-1)y_0y_1\). Two ordinary agreements force it. A perpendicular early collision alone leaves the monomial \(x_2x_0\) with coefficient one, and an outer collision alone leaves \(x_0^2\) with its unit phase coefficient. Multiple collisions are read at their common precision by these substitutions in the same polynomial. The all-prime gcd and unequal-depth formulas above continue to apply to every pattern. In particular there is no automatic sum over unrelated places. At \(43\) the two lifted sparse bands with phase vectors \((1,\zeta,\zeta^2)\) and \((\zeta,\zeta,\zeta^2)\) both allow all six chords to be units. In the previous residue tables change the last entry of the third row from \(17\) to \(16\), which keeps its cube. All cells and both determinants remain units. Simple-root Hensel lifting gives the same additive value bands at arbitrary collision depth. [Perpendicular phase and private-band certificates](../lean/WholeSquareReflectedChordBudget.lean) · [Sparse additive bands](../lean/WholeSquareCrossNormSparse.lean)

## Simultaneous obstruction with six nonzero real chords

Keep the previous CRT family with pairwise coprime axial triples and exact cube depths on one gap per axis at each of \(67,163,571\). At \(67\) use the other cube-root phase \(29\) in place of \(37\). The phases at \(163,571\) stay \(104,461\). In the actual increasing order, the two axis permutations of the endpoint template are \((0,2,1)\), \((1,0,2)\), and the identity. Lean checks the six chord units at each of the three primes in those orders, along with the same ordinary step and minor masks, six affine units, and two unit determinants. The integer cube values are unchanged by this selection of phases, so the three local lifts are still over one CRT array. On a full lift with these residues,
\[
 E_{\rm mark}=C_{\rm mark}=\left(\prod_i p_i^{3k_i}\right)^2\asymp Z^6,
 \qquad N_{\rm mark}=1,\qquad
 \gcd\left(E_{\rm mark},\prod_{T\ne0}|T|\right)=1.
\]
This excludes charging any of the marked depth to products, gcds or lcms of the six chord integers by local divisibility. All six windows remain closed. [Crossing unit certificate](../lean/WholeSquareReflectedChordBudget.lean) · [Joint CRT family and retained depth](WholeSquareAxialWindowComplement.md)

The same arrays can be taken with the base cube value \(B\) at least the sum of the two spans by increasing it by a fixed multiple of the CRT modulus. This preserves the local certificates and the comparable real scales. Let \(m=B^{1/3}\). By integrating \(2/(9t^{5/3})\) on each actual value rectangle,
\[
 \frac{2HV_i}{9Z^5}\le\mu_i\le\frac{2HV_i}{9m^5}.
\]
Hence \(Z/m\le2^{1/3}\), \(\mu_0/\mu_1\le4V_0/V_1\), and \(u_1\le V_1/(3m^2)\). Since \(V_0\le B=m^3\), this gives \(u_1\mu_0\le(4/3)m\mu_1\). The lower chord bound is now \(T\ge(2/3)m\mu_1>0\). Every chord has real size \(\asymp Z^2\) in this family, so the shape cap has no smaller uniform power even with six nonzero chords. [Lower bound algebra](../lean/WholeSquareReflectedChordBudget.lean)

The missing full-grid input is a restriction on the simultaneous integral roots or an off-support bound. With this marked mass and \(N_{\rm mark}=1\), a power-saving cutoff \(E/N\ll Z^{4-\epsilon}\) still needs \(N_{\rm other}/E_{\rm other}\gg Z^{2+\epsilon}\), unless a global theorem excludes the marked residues at those depths. The chord budget gives no credit on the marked support. The local construction and the real height comparisons leave global integrality open. Lean checks the polynomial, phase, size and divisibility identities, cutoff arithmetic and residue masks. The Hensel assembly and the mixed rectangle integral use the written argument. [Pinned audit](../evidence/WholeSquareReflectedChordBudget.kernel.log)
