# The common Fermat value of both transversal triples

For the even and odd transversal products \(d=(a,b,c)\), \(e=(x,y,z)\), write \(S=a+b+c\), \(T=x+y+z\), \(C=abc=xyz\). The cubed traces agree, giving one positive value
\[
 L=\sum_i d_i^3-3C=\sum_i e_i^3-3C=S U=T V,\qquad
 U=a^2+b^2+c^2-ab-bc-ca,\quad V=x^2+y^2+z^2-xy-yz-zx.
\]
The two sums satisfy \(S-T=\det g\). Put \(h=\gcd(S,T)\), \(S=hs,T=ht\), and \(k=\gcd(U,V)\). Then
\[
 U=tk,\quad V=sk,\quad L=hstk,\qquad
 S-T=h(s-t),\quad V-U=k(s-t).
\]
In particular at every prime the overlap of the two sums has depth \(\min(v_p(S),v_p(T))\), while the overlap of the two norms has depth \(v_p(L)-\max(v_p(S),v_p(T))\). There is no second copy of either shared factor in the height budget.

Let \(\Delta\) be the product of the six axial cube gaps. The difference of the two quadratic elementary symmetric functions of the cubes is \(\Delta\), by the existing physical score identity. Expanding it after the common factors are removed gives
\[
 27\Delta=(s^3-t^3)
 \big[h^3(S^3+T^3-3L-27C)+k^3\big].
\]
Indeed, if \(B=ab+bc+ca\), then \(3B=S^2-U\) and \(\sum_{\mathrm{pairs}}(ab)^3=B^3-3BCS+3C^2\). Apply both identities and substitute the reduced product formulas. This retains the reduced difference \(s-t\) as well as the parity norm \(s^2+st+t^2\) after multiplication by 27. [Two factorials and gap identity](../lean/WholeSquareTransversalDoubleNorm.lean) · [Physical score identities](../lean/WholeSquareScoreFermatDefects.lean) · [Prior parity norm](../lean/WholeSquareMixedPhaseInvariant.lean)

## Prime powers of the common axial gcd

Let \(p^j\mid G\), where \(G\) is the common gcd of the six cube gaps and \(j>0\). The root units follow from primitivity. All six **transversal score cubes** are congruent modulo \(p^{2j}\). Expand each of the three cubed cells as \(m^3+p^j(r_i+c_j)\). The linear term depends only on the sum of all row and column offsets, so it is identical on every transversal.

For \(p\ne3\), a repeated residue in one score triple means the corresponding ordinary difference has depth at least \(2j\), since the cyclotomic factor is a unit. The possible patterns and their costs are as follows.

- If all three residues agree, the sum is a unit and the norm has depth at least \(4j\).
- If all three are distinct, the sum and norm both have depth at least \(2j\). To recover the sum, subtract the two pair cube differences after multiplying them by opposite ordinary differences. Their difference is the sum times the product of the three ordinary differences, which are all units.
- If exactly two agree, the Fermat value is a unit. The other parity then also has exactly two repeated residues. Place the repeated scores at \(a,b\) and \(x,y\). Modulo \(p^{2j}\), equality of the products and \(a^3=x^3\) give \(x c=a z\). Thus \(xS=aT\) and \(S^3=T^3\) at that precision. The power is carried by \((\det g)(S^2+ST+T^2)\). 

If both triples have constant residues, \(k\) carries depth \(4j\). If both are balanced, each of \(h,k\) carries \(2j\), and so does \(\det g\). If just one is balanced, \(h\) is a unit and at least \(2j\) go to its reduced sum and \(2j\) to \(k\). When \(L\) is a unit, both sums are units because they divide \(L\). Of the two factors \(\det g\) and \(S^2+ST+T^2\), exactly one contains the full \(p^{2j}\). The other is a unit. Indeed, if \(S=T\pmod p\), the norm is \(3S^2\ne0\pmod p\). [Prime-pattern identities](../lean/WholeSquareTransversalDoubleNormPrime.lean) · [Quantified grid transfer](../lean/WholeSquareTransversalDoubleNormGrid.lean)

At \(p=3\), equality of cubes modulo \(3^{2j}\) for unit scores gives equality of the scores modulo \(3^{2j-1}\). If \(a-b=3r\), the factor \(a^2+ab+b^2\) is exactly \(3(a^2-3ar+3r^2)\), with the latter factor a unit. Both sums are divisible by 3 and both norms by \(3^{4j-2}\), so \(3^{4j-1}\mid L\). The phase statements give guaranteed depths. The reduced factorization gives the exact cancellation at every prime. [Ramified case](../lean/WholeSquareTransversalDoubleNormGrid.lean)

For every positive divisor \(D\mid G\) supported on primes for which both triples have three distinct residues, \(D^2\mid\det g\) simultaneously. Positivity and \(\det g\le 3Z^3\) imply \(D^2\le3Z^3\) and \(D<Z^2\). This restriction also applies when that part of \(G\) contains several different primes. [Combined divisor](../lean/WholeSquareTransversalDoubleNormGrid.lean) · [Height](../lean/WholeSquareTransversalDoubleNormHeight.lean)

## A fourth-power width saving

Let \(Z=g_{22}\), \(m=g_{00}\), \(W=Z-m\), \(F=Z^3-m^3\). Each even score shares one cell with the reversing odd score \(z\), which is larger than every even score. The associated opposite-product difference is the ordinary minor \(B=bc-ad>0\) on a rectangle, with \(B Q(ad,bc)=HV\) for the corresponding cube gaps \(H,V\). Since \(Q(ad,bc)\ge3m^4\) and \(H,V\le F\), one has
\[
 0\le 3m^4(z-d_i)\le ZF^2\qquad (i=0,1,2).
\]
Each within-parity difference consequently has scaled magnitude at most \(ZF^2\). Using \(2U=\sum_{i<j}(d_i-d_j)^2\) and \(S\le3Z^3\) gives
\[
 2m^8 L\le Z^5 F^4.
\]
Using \(F\le3Z^2 W\) and \(Z\le2m\) gives \(L\le10368 Z^5 W^4\). For any divisor with \(D^4\mid L\), the strict condition \(10368W^4<Z^3\) under \(Z\le2m\) now implies \(D<Z^2\). This applies to any supplied rank-three credit of that size. The proof of the credit is separate. [Width and conditional cutoff](../lean/WholeSquareTransversalDoubleNormHeight.lean)

For fixed wide positive real shapes, dilating all roots makes every score cubic in the dilation and \(L\) homogeneous of degree nine. The certified real Heron chamber supplies strictly ordered additive shapes on which \(L\) is positive, so an upper exponent below nine requires an arithmetic restriction or a smaller-shape hypothesis. In the wide regime the joint budget for primes carried by the common norm, a single reduced sum, or the parity norm of the sums remains open. The bound for the part with two balanced triples alone leaves their combined size uncontrolled. [Wide real shapes](WholeSquareHeronCoupling.md#the-simultaneous-real-obstruction)

The pinned verification machine audit records the Lean, formal-conjectures and mathlib revisions and SHA-256 hashes for the checked sources. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. [Kernel transcript](../evidence/WholeSquareTransversalDoubleNorm.kernel.log)
