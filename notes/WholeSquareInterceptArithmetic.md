# Intercept denominators and the three integral products

Let \(F_{ij}\) be the additive integer cube values, and let \(g_{ij}\) be their positive roots when all nine roots are rational. Fix a row \(i\) and two distinct columns \(j,k\). Set \(a=F_{ij}\), \(b=F_{ik}\), and take \(s,t\) to be the changes from row \(i\) to the two remaining rows \(r,h\). Then \(u=a(b+s)/(b(a+s))\), \(v=a(b+t)/(b(a+t))\), and
\[
 \beta=(1-1/u)(1-1/v)=\frac{(a-b)^2st}{a^2(b+s)(b+t)},\qquad
 \mu=(1-u)(1-v)=uv\beta.
\]
The second parameter \(\mu=-\beta/m\) is the same intercept after reversing \(j,k\). Transposition gives the other axis. Thus the raw denominator always contains the selected pivot and the two other entries in the opposite column, or the transposed version. The numerator only uses the six axial cube-value gaps. The formulas include the middle rows, the signs of \(s,t\), and both transversal ties. [Intercept identities](../lean/WholeSquareInterceptArithmetic.lean)

## All choices on one eight-cube ellipse

The existing ellipse is
\[
 (A^3,D^3,U^3;\ C^3,B^3,U_2^3;\ S^3,S_2^3,W),\qquad W=U^3+S^3-A^3.
\]
It is positive, ordered and distinct for \(n\ge100\). The choice \(n\equiv-1\bmod31\) excludes a rational ninth root. Every one of the 36 oriented intercepts has at least one member of the union of the top row and left column in its raw denominator. In the horizontal direction, a pivot on the top row supplies it directly and all other pivots use the top cell of the opposite column. In the vertical direction use the left column. In particular this covers both \(\beta,\mu\) even when the pair and the direction are chosen after seeing the grid. [Ellipse and the old three contacts](WholeSquarePivotDenominatorBalance.md#all-nine-denominators-can-grow-with-eight-exact-integer-roots)

The five simple isolated root contacts on this same ellipse are \((A,17,1),(D,11,6),(U,53,4),(C,5,4),(S,71,27)\), written as (target, prime, parameter residue). At each contact only the indicated root is a nonunit, all six gaps are units, and \(W\) has a nonzero cube root modulo the prime. The roots of \(W\) in the same order are \(5,4,26,3,21\). The inverse derivatives of the five target quadratic polynomials are \(10,2,24,3,31\). These conditions are checked directly in the residue certificate.

Simple-root lifting imposes any depth \(e\ge1\) on each target, keeping its indicated parameter residue. CRT puts the five lifts and \(n\equiv-1\bmod31\) on one progression, on which one can take \(n\ge100\). At the prime that hits a given raw denominator, its numerator stays a unit and the actual reduced denominator is divisible by \(p^{3e}\). The ninth root exists in \(\mathbb Z_p\) at each of the five witnessing places. The common gcd of the eight integer roots is a unit at each witness. It can be divided out, since its cube divides \(W\) by additivity and the intercepts are invariant under scaling. This gives simultaneous unbounded reduced denominators on the same primitive eight-root family. [Residue and denominator certificates](../lean/WholeSquareInterceptArithmetic.lean)

The same five sites also cover a product of the two reciprocal complements for any two distinct rectangles with independently chosen orientations. The denominator of one reciprocal complement is a chosen diagonal product. If neither endpoint of a diagonal meets the top row or left column, that rectangle uses rows and columns \(\{1,2\}\) and is uniquely determined. Two distinct rectangles therefore cannot both avoid the five sites. Their complement numerators are signed products of one row gap and one column gap, so they are units at all five witnesses. This gives the same simultaneous denominator conclusion for the 144 unordered pairs of distinct rectangles with independently oriented factors. The three-product arithmetic below concerns the common-edge pairs.

The local obstruction concerns fixed prime support as well as fixed powers. For each of the five quadratic polynomials, choose the algebraic root \(\alpha\) represented by the corresponding simple \(p\)-adic contact. At that root every axial gap and \(W(\alpha)\) is nonzero, as its residue at the original contact is a unit. The other seven marked roots are likewise nonzero. Take a normal number field containing the five roots \(\alpha\) and cube roots of the five \(W(\alpha)\). At completely split primes outside a fixed finite set excluding denominators and the nonzero specializations, every one of these contacts has a simple reduction with a unit ninth cube. There are infinitely many such primes by Chebotarev. Given any finite set \(S\), select five distinct such primes outside \(S\cup\{31\}\), one per target, and again use the simple lifts and CRT. Every denominator in either preceding family has a prime outside \(S\) on one eight-root table with a ninth local root at all five witnessing places. The rational ninth root is still excluded by \(31\). [Chebotarev, Neukirch VII](https://doi.org/10.1007/978-3-662-03983-0)

## What integrality of all three products adds

For the pair of columns \(j,k\), let \(Z_k=\prod_i g_{ik}\) and put \(P_i=g_{ij}\prod_{\ell\ne i}g_{\ell k}\). These are three simultaneous positive integers. Equivalently \(P_i/Z_k=g_{ij}/g_{ik}\). Dividing them by their common gcd gives a primitive integral triple \(A,B,C\), with \(A\) denoting the product for the chosen pivot \(i\). Additivity and the distinct column and row gaps make the three ratios distinct. The intercepts become
\[
 \beta_A=\frac{(A^3-B^3)(A^3-C^3)}{A^6},\qquad
 \mu_A=\frac{(A^3-B^3)(A^3-C^3)}{(BC)^3}.
\]
Writing \(d=\gcd(A,B)\), \(f=\gcd(A,C)\), pairwise cancellation therefore gives
\[
 \operatorname{den}\beta_A\mid\left(\frac{A}{d}\frac{A}{f}\right)^3,\qquad
 \operatorname{den}\mu_A\mid\left(\frac{B}{d}\frac{C}{f}\right)^3 .
\]
This permits a choice of one pivot and one orientation. No simultaneous bound on all pair cofactors enters it.

The exact additional cancellation can be constrained by the normalized quadratic norms
\[
 U=(A/d)^2+(A/d)(B/d)+(B/d)^2,\quad
 V=(A/f)^2+(A/f)(C/f)+(C/f)^2 .
\]
Let \(\Delta=(A-B)(A-C)\), \(H=\gcd(A^4,UV)\), and \(G=\operatorname{den}\beta_A\). The numerator is \((df)^2\Delta UV\). Since the triple is primitive, \(d,f\) are coprime and \(df\mid A\). The reduced denominator identity gives \(A^6\mid G(df)^2\Delta UV\). Cancelling exactly the square of \(df\) and using \(df\mid A\) gives the credit
\[
 A^4\mid G\,\Delta UV,\qquad \frac{A^4}{H}\mid G\,\Delta.
\]
At primes dividing \(A\) away from three, the support of \(H\) is confined to primes \(p\equiv1\bmod3\). A zero of a normalized norm of a coprime pair gives a nontrivial cube root of unity in the residue field. At three, at most one norm can contribute when \(3\mid A\) because at least one of \(B,C\) is a unit. A normalized coprime pair contributes at most one power of three, by substituting \(x=y+3z\) in \(x^2+xy+y^2\) if their residues agree. Thus \(v_3(H)\le1\).

Taking \(A\) to be the largest of the three products gives \(0<\beta_A<1\) and \(0<\Delta<A^2\). The opposite bounded reading is \(\mu_A\) at the smallest product. For the largest-product intercept \(GH>A^2\). In particular, if \(A_{\mathrm{inert}}\) is the part of \(A\) on primes \(p\equiv2\bmod3\), then
\[
 A_{\mathrm{inert}}^4\mid G\,\Delta,\qquad
 G>A_{\mathrm{inert}}^4/A^2 .
\]
So a small denominator for this bounded real intercept requires a large amount of cancellation in split-prime norms if \(A\) is large. This is a necessary arithmetic restriction on the actual three integers. It gives a denominator factorization and a lower estimate. A sufficient upper estimate for one choice would need further control of the primitive pair cofactors or the residual denominator after the crossed cancellation. [Algebra and power divisibility in Lean](../lean/WholeSquareInterceptArithmetic.lean)

## Detecting the exact loss of a global cube in the ellipse

There is an orientation-independent way to see the contribution of the three simultaneous products. Set \(R_i=F_{ij}/F_{ik}\) and \(L_j=\prod_i F_{ij}\) for the value products. For every pivot on the pair of columns,
\[
 \frac{\mu_i}{\beta_i}=\frac{R_i^3}{R_0R_1R_2},\qquad
 [\mu_i/\beta_i]_3=[L_k/L_j]_3.
\]
The three ratios \(\mu_i/\beta_i\) have product one and have the same cube class. Their pairwise quotient is a cube even on the ellipse. The class itself is trivial on a full cube grid, because all three column products \(L_j\) are integer cubes. On the ellipse with \(n\equiv-1\bmod31\), the first two column products are integer cubes and the third is not a rational cube. Indeed it is the product of two nonzero integer cubes and \(W\). Hence for either column pair using the missing column, all three opposed-parameter ratios have a nontrivial class simultaneously. The same holds for the transposed pairs using the missing row. The two complete columns already furnish three actual integer products on their pair, and all six intercept denominators on that pair still escape. A bound based on the global cube requirement must therefore use more than the integrality of a single product triple.

The exact root requirement behind the three integer products is therefore present across all choices, while the ellipse escapes the reduced-denominator and support tests on every choice. The cubic cancellation formula gives a concrete constraint to exploit at primes of the three products. A uniform bound for the reduced denominator or its support on one freely chosen pair of a full grid remains open.

Lean verifies the intercept formulas, the five residue and simple-contact certificates, the simultaneous coverage and denominator retention under the lifted congruences, the local ninth roots, the missing global product, and the integer norm identities. Higher lifting and CRT, the fresh-prime argument, and the phase support interpretation are given above. [Lean](../lean/WholeSquareInterceptArithmetic.lean) · [Pinned audit](../evidence/WholeSquareInterceptArithmetic.kernel.log)
