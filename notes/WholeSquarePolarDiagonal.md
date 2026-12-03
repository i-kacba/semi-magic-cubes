# Common polar content and the three identity residuals

Let \(g\) be a positive sorted primitive additive cube grid. Let \(D_i\) be the full polar content of the primitive \(i\)-th row. Write \(a_i\) for the actual root content of that row, \(r_i\) for the content of the six roots outside it, and \(\rho_i=\prod_{\ell\ne i}r_\ell\). Write \(a_i=\rho_i W_i\). The three column factors are obtained by transposition. The analysis below takes the width decomposition and the divisibilities \(W_i\mid P\) as inputs. Put \(C=\prod_j c_{jj}\), where \(c_{jj}\) is the intersection gcd of the two primitive roots at \((j,j)\), and \(k=PC\) is the identity score. [Strip content](../lean/WholeSquareCyclicContent.lean) · [Lean](../lean/WholeSquarePolarDiagonal.lean)

## The part detected by a diagonal residual

If \(p\mid c_{jj}\), the primitive root in row \(j\) at its diagonal cell is divisible by \(p\). Some primitive root on the same row is a unit. The raw cube gap between the two cells has valuation exactly \(3v_p(a_j)\). For any other row \(i\), that gap is \(a_i^3\) times the corresponding primitive cube gap. The latter is divisible by \(D_i\) by the root-weighted polar identities. Thus
\[
             v_p(D_i)+3v_p(a_i)\le 3v_p(a_j).
\]
In particular a prime of \(D_i\) cannot be carried by \(c_{ii}\).

For two distinct marked parallel rows \(i,h\), every strip factor occurs in at least one of their scales. The factors are pairwise coprime, so \(\rho_j\mid\operatorname{lcm}(a_i,a_h)\). If \(p^n\) divides their common polar content and \(p\mid c_{jj}\), the two inequalities therefore imply
\[
                            p^n\mid W_j^3 .
\]
This retains the entire common depth at the prime. The diagonal index must differ from both marked rows. With the two exterior rows marked, the centre residual \(c_{11}\) is the only one that can detect a common polar prime. In that case the entire part of the common content supported on \(C\) divides \(W_1^3\). For any pair the detected part divides \(P^3\), hence \(k^3\). The same assertions hold for columns.

With one marked row \(i\), the analogous argument uses \(\rho_j\mid\operatorname{lcm}(a_i,r_i)\). It gives the same divisibility unless \(p\mid r_i\). The omitted-row strip is the only exception required in the statement. [Depth and support theorems](../lean/WholeSquarePolarDiagonal.lean)

## What remains away from the three residuals

A common divisor \(D\) of perpendicular polar contents divides every difference of physical cube values. It is coprime to every physical root by grid primitivity. In particular \(\gcd(D,C)=\gcd(D,k)=1\), so the detected part above gives no height estimate for this common divisor.

Let \(s_j\) be the content of the strip outside column \(j\), \(S_i=r_i s_i\), and \(G=(\prod r_i)(\prod s_j)\) the canonical opposite-product content. Write \(g_{ii}S_i=G b_i\), where \(b_i\) is the strip-normalized diagonal root. Then \(\prod b_i=k\). For \(i<j\), the congruence on cube values gives the positive integer
\[
 (b_jS_i)^3-(b_iS_j)^3>0,\qquad
 D\mid (b_jS_i)^3-(b_iS_j)^3.
\]
Cancellation of \(G^3\) is valid since \(G\) divides each opposite-cell product and \(D\) is coprime to the roots. Each \(b_i\) is bounded by \(k\). The strip factors \(S_i\) still occur in the combination.

The diagonal constraints alone cannot bound the divisor of these combinations in terms of \(k\). Take the fixed diagonal residuals \(b_0=b_1=b_2=1\) and pairwise coprime strip weights \((1+2M,1+M,1)\) for any positive \(M\). All three positive weighted cube differences are multiples of \(M\). The coprimality of the first two weights follows from \(2(1+M)-(1+2M)=1\). This is an integer control for the diagonal congruences and strip coprimality. It supplies no claims about completing the off-diagonal entries. [Weighted congruence and control](../lean/WholeSquarePolarDiagonal.lean)

## The missing use of the centre

Write \(g_{ij}=(G/(r_i s_j))u_{ij}\), with \(u_{ii}=b_i\). Given \(k,b_0,b_2\), the centre coordinate is the prescribed integer \(b_1=k/(b_0b_2)\) whenever the quotient is integral. After removing the strip factors common to the top-left rectangle, the centre must satisfy
\[
 (r_0s_0)^3b_1^3
   =(r_1s_0)^3u_{01}^3+(r_0s_1)^3u_{10}^3-(r_1s_1)^3b_0^3.
\]
The bottom-right rectangle simultaneously requires
\[
 (r_2s_2)^3b_1^3
   =(r_2s_1)^3u_{12}^3+(r_1s_2)^3u_{21}^3-(r_1s_1)^3b_2^3.
\]
The additive prescription from the eight perimeter cubes fixes the physical centre value. The normalized prescription must be the cube of this *same prescribed integer* \(b_1\), whose size is at most \(k\). To get a nonzero combination of size bounded by a power of \(k\) for the remaining support would require controlling the weighted strip factors or eliminating them using these integer equations. The diagonal congruences alone leave their divisor unbounded. [Centre equations](../lean/WholeSquarePolarDiagonal.lean)

Lean 4.33.1 in the original environment checked the depth, support, diagonal congruence and centre equations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. [Pinned kernel log](../evidence/WholeSquarePolarDiagonal.kernel.log)
