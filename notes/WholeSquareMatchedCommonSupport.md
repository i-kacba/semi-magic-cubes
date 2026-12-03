# Common prime support of the two matched classes

On a positive sorted primitive full grid let \(D\) divide all ordinary root differences, \(W=g_{22}-g_{00}\), \(N=W/D\), and \(K>0\) be the mixed root minor. Write \(D_H,D_V\) for the products of the three positive cubed gaps on each axis. A prime in the support of \([v(1-v)]\) outside that of \([L]\) has equal nonzero digits in \(D_H,D_V\). The bridge uses the physical matched coordinates, including both transversal ties. [Matched classes](../lean/WholeSquareMatchedAxisBridge.lean) · [Sorted physical reads](WholeSquareMatchedPointSurface.md)

## Simultaneous bounds on full grids

Every such prime is at most \(N\). Indeed, a prime dividing the two products selects a pair of rows and a pair of columns. Additivity gives four equal cubes in the intersection modulo the prime. A polynomial of degree three has at most three distinct roots over a field, so two of the four ordinary roots have the same residue. If \(p\nmid D\), their normalized difference is nonzero, divisible by \(p\), and at most \(N\) in absolute value. If \(p\mid D\), the sharp step estimate gives \(2D^2<N\). Thus the squarefree product of the common support divides \(N!\). The argument uses no condition on phases or unit status, even at 2 or 3. [Collision, normalized width and simultaneous product](../lean/WholeSquareMatchedCommonSupport.lean) · [Sharp step estimate](../lean/WholeSquareAffineAxialCutoff.lean)

There is a polynomial bound for two parts of the same product. Put
\[
 P_0=\prod_{\substack{p\text{ common}\\p\equiv2\bmod3,\ p\nmid D}}p,\qquad
 P_D=\prod_{\substack{p\text{ common}\\p\mid D,\ p\ne3}}p .
\]
Then
\[
 D^6 P_0 P_D^2\mid K,\qquad 4D^4 P_0 P_D^2<N^2 .
\]
For \(P_0\), cubing is injective modulo \(p\) including at zero, so a single colliding horizontal cube-gap pair gives two congruent columns of roots. This kills the mixed minor modulo \(p\), also when the pair consists of the two outer columns. Coprimality with \(D\) gives the credit after removing \(D^6\). For \(P_D\), primitivity makes all nine roots units and their phases agree modulo \(p\). The existing aligned-block estimate puts the full six-gap valuation into \(K\). After extracting \(D^3\) from each axial product, each surviving digit forces at least one more power on that axis. Both credits multiply in \(K/D^6\). The archimedean estimate \(4K\le S^2<W^2\) uses the positive outer mixed difference \(S\). [Inert credit and archimedean bound](../lean/WholeSquareMatchedCommonSupport.lean) · [Aligned step primes and joint product](../lean/WholeSquareMatchedCommonStep.lean) · [Full block credit](../lean/WholeSquareAffineMinorFactors.lean)

The cubic digits are unchanged on dividing each axial product by the cube of that axis's own two-gap gcd. Therefore the product over the remaining split primes away from \(D\) divides the gcd of these two normalized axial products. The genuine common gap gcd \(G\) of the grid is the gcd of the two axis contents, with \(D\mid G\). The normalized product gcd in this split case can contain different primes from \(G\), as the simultaneous control below demonstrates on rational values. At a fixed nonsplit scalar ratio, the earlier relative support theorem controls \([L]\). The new bounds still depend on \(N\) and on the split part, so a uniform absolute bound on the common support of full grids remains open. [Fixed scalar ratio and relative support](WholeSquareScalarMixedTower.md)

## One rational value table across arbitrarily many prescribed places

Fix \(L=2\), \(a=1-9^{-3}=728/729\), \(b=1-10^{-3}\) and \(k=1-ab=(12/90)^3\). On the earlier marked arc take first and second pole-axis complements
\[
 a_1=-at,\qquad a_2=\frac{2a(1-t)}{2-t},\qquad
 b_1=\frac{-bt}{2-kt^2},\qquad b_2=\frac{b(2-t)}{(2-kt^2)(1-t)} .
\]
The normalized additive values have \(F_{00}=1\), axes \(F_{i0}=1/(1-a_i)\), \(F_{0j}=1/(1-b_j)\), and \(F_{ij}=F_{i0}+F_{0j}-1\). Their four anchored values are \(1-a_i b_j\). The cross-ratio is exactly \(2\) for nonzero \(t\) near zero. As \(t\to0\) the four clusters have values \(1,9^3,10^3,12^3\). For small negative \(t\) the short gaps have distinct positive slopes \(a,b/2\) in \(-t\); hence all nine values are positive and distinct, and the axes increase. The Vandermonde ratio tends to \(-3\) after removing the shared fourth power of \(t\), and the ratio stays in the strict chamber. [Fixed level and pole identities](../lean/WholeSquareMatchedCommonArc.lean) · [Vandermonde leading terms](../lean/WholeSquareMatchedClassFibre.lean)

Clear denominators and divide by the common content of the **values** to make the value array primitive. Let \(T,U,V\) be its three values in the first column and \(a=A/B\). Eliminating \(t\) gives
\[
 B(V-T)\big(2AU+B(U-T)\big)=2AV\big(AU+B(U-T)\big).
\]
Reducing modulo the genuine common cube-gap gcd \(G\) gives \(G\mid 2A^2T^2\). The primitive value array has \(\gcd(G,T)=1\), so \(G\mid2\cdot728^2\) for the entire arc. This bound includes all bad reduction places and is independent of the height. The long horizontal gap tends to \(999=10^3-1\) at the boundary, and \(\gcd(2\cdot728^2,999)=1\). At each prime dividing \(2\cdot728^2\), choose \(t\) sufficiently close to zero in that completion. The pivot scale is then a unit in the primitive model and this gap remains a unit. Thus the construction can impose \(G=1\). [Elimination and primitive gcd](../lean/WholeSquareMatchedCommonArc.lean)

Choose any finite set \(\mathcal P\) of fresh good primes and depths \(e_p>0\) with \(e_p\not\equiv0\bmod3\). Also prescribe any finite set of places at which all nine cubes should exist locally in the pivot normalization. Include the primes dividing \(2\cdot728^2\) to impose \(G=1\). Take \(M\) to be the product of the prescribed prime powers, making the powers at the additional places sufficiently large, and \(t=-M/(1+nM)\) with \(n\) a sufficiently large positive integer. At every selected prime \(v_p(t)=e_p\), and \(t\) tends to zero through negatives. The two short axis gaps are respectively \(-at/(1+at)\) and \(-bt/(2-kt^2+bt)\). Their orders are both \(e_p\) at the good primes. The long gaps are units there. The matched reading itself is \(v=b_1/b_2=-t(1-t)/(2-t)\), so \(v(1-v)\) has the same order \(e_p\). Hensel at the four nonzero rational boundary cubes supplies all nine local roots at the prescribed places, using the openness of nonzero cubes at the additional places. At each good prime the primitive value normalization has unit pivot because the normalized values are integral there and include \(1\), so the gap orders persist in the primitive integral value table. It follows that **one table** realizes every chosen prime in the common support outside \([L]=[2]\) with \(G=1\). Its exact rational \(L\) is fixed and its strict real score ratio approaches \(-3\). The exact score ratio may vary, and the existence of nine rational cube roots remains an additional global condition. [Simultaneous parameter](../lean/WholeSquareMatchedCommonArc.lean)

For example, the parameter with \(M=2^8 3^8 7^8 13^8\cdot11\cdot19^2\cdot31^4\cdot41\) and \(n=10000\) gives exact \(L=2\) and \(G=1\). Direct rational arithmetic gives the corresponding orders \((1,2,4,1)\) in each of the two integer axial products and in \(v(1-v)\). The signed ratio is approximately \(-3.00020022\).

## Verification

The Lean modules cover the physical digit transfer, root collision, prime-width and factorial bounds, the inert and aligned prime-power product in the actual mixed minor, and the exact fixed-level and primitive gcd identities for the simultaneous control. The local cubeness and real chamber of the arc use the written Hensel and continuity arguments. [Pinned compiler, source hashes and axiom output](../evidence/WholeSquareMatchedCommonSupport.kernel.log)
