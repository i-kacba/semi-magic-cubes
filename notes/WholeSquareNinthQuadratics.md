# Quadratic resultants at the missing southeast cube

In an exact eight-root perimeter, let \(a=g_{ij}\), \(b=g_{i2}\), \(c=g_{2j}\) for \(i,j<2\). The corner and two side equations make \(N=b^3+c^3-a^3\) the same in all four rectangles. The rational product chart \(E_h\times E_v\) supplies these three equations before imposing rationality of the southeast cube root. Put \(s=b+c-a\), \(m=s-z\), \(C_s=s^3-N=3(b-a)(c-a)(b+c)\), and \(E=z^3-N\) for a candidate \(z\). [Shared target from the exact perimeter](../lean/WholeSquareNinthQuadratics.lean)

## The four physical squares

Freezing the measured mixed difference \(m=s-z\) gives the two quadratic forms
\[
 q_s(T)=m(T^2+sT+s^2)-C_s,\qquad
 q_s^{\rm cent}(T)=m(3T^2+3mT+m^2)-C_s.
\]
Both evaluate to \(-E\) at \(T=z\). Their discriminants are respectively
\[
 \bigl(m(s+2z)\bigr)^2+4mE,\qquad
 \bigl(3m(s+z)\bigr)^2+12mE.
\]
Their physical square roots over \(\mathbb Q\) are the displayed roots when \(E=0\). Prescribing that square root on even one rectangle with \(m\ne0\) is equivalent to \(E=0\). The four square roots divided by their respective mixed factors, and by \(3\) in the centered version, lie on the known affine relation \(s+2z\) or \(s+z\). Asking that four expressions be arbitrary squares while discarding this affine relation is a different system. The older opposite-increment discriminants keep the two reduced step ratios, and the moment resultants vary a translation of the entire array. Here only the common southeast root varies. [Prior whole-array translation](WholeSquareMomentResultant.md) · [Prior increment discriminants](WholeSquareIncrementDiscriminants.md) · [Physical squares](../lean/WholeSquareNinthQuadratics.lean)

## Exact resultant specialization

The polynomial identities
\[
 q_s(T)=m(T-z)(T+s+z)-E
       =(T-z)(T^2+sT+s^2)-(T^3-N)
\]
give \(\operatorname{Res}(T^3-N,q_s)=-E C_s^2\). For the second formula take the norm in the monic cubic algebra. The norm of \(T-z\) is \(-E\), and the quadratic factor has norm \(C_s^2\) by division of \(T^3-s^3\) by \(T-s\). Lean checks the equivalent cubic multiplication determinant.

For two spans \(s,u\) the raw degree-two determinant is
\[
 \operatorname{Res}(q_s,q_u)=(s-u)^2 E\,L_{su}(z),\qquad
 L_{su}(T)=(s^2+su+u^2)(T-s)+C_s .
\]
In particular a single pair has a secondary zero. For three distinct positive spans,
\[
 L_{su}(z)-L_{sv}(z)=(u-v)(s+u+v)(z-s).
\]
If both secondary factors vanish, this gives \(z=s\), and then either factor equals \(E\). Thus the vanishing of the two raw resultants is equivalent to \(z^3=N\). The required three distinct spans already follow from the eight marked roots: \(s_{00}>s_{01}>s_{11}\) and \(s_{00}>s_{10}>s_{11}\), by the positive mixed differences of rectangles avoiding the hole. This applies when the two middle spans tie. The determinant at the secondary zero of the other line depends only on the eight marked roots. It is \(-(u-v)(s+u+v)C_s\) with the row order used in Lean. [Resultants and span order](../lean/WholeSquareNinthQuadratics.lean)

When \(E=0\), divide by \(T-z\) before taking another resultant. The monic linear cofactors give \(u-s\). The cofactor of the common cubic is \(T^2+zT+z^2\), with value \(3z^2\) at the removed root. Its resultant with \(m(T+s+z)\) is
\[
 R_s=m^2(s^2+sz+z^2)=m C_s.
\]
The centered linear cofactor is \(3m(T+s)\), giving \(9m^2(s^2-sz+z^2)\). The scalar \(3z^2\) is the derivative at the removed root. Neither cofactor formula supplies its prime powers automatically.

For integer \(s,z\) with \(z\ne0\), the exact relation is
\[
 \gcd(z^4,R_s)=\gcd(z,s)^4.
\]
Indeed if \(s=g a,\ z=g b\) with \(\gcd(a,b)=1\), then \(R_s/g^4\equiv a^4\pmod{b}\). In particular, if \(G=\gcd(z,s_{00},s_{01},s_{10},s_{11})\) and \(R\) is the gcd of their four resultant values, then \(\gcd(z^4,R)=G^4\). The same \(G\) is the common gcd with the four mixed differences \(m\). Consequently the factor of \(z^2\) in the common cofactor content is precisely \(\gcd(z^2,G^4)\). When \(3\mid z\), \(3z^2\mid z^4\), so the content with \(3z^2\) is exactly \(\gcd(3z^2,G^4)\). When \(3\nmid z\), the ordinary full cube equations give \(3\mid m\) in each rectangle and that content is \(3\gcd(z^2,G^4)\). [Mixed multiples of six](../lean/CubeRectangle.lean) · [Exact cofactor content](../lean/WholeSquareNinthQuadratics.lean)

If the linear cofactor is made monic, its resultant becomes \(A_s=s^2+sz+z^2\). The same coprime scaling proves \(\gcd(z^2,A_s)=\gcd(z,s)^2\); the common content of the four monic resultants below \(z^2\) is therefore \(G^2\). On a full positive rectangle, \(s>z\) by the mixed difference and \(s<2z\) because both adjacent arms are below \(z\) and \(a>0\). Hence \(0<m<z\) and \(\gcd(z,s)=\gcd(z,m)<z\). In particular even \(z^2\) cannot divide a single monic cofactor resultant on a physical rectangle.

There is an exact specialization modulo \(11\) with \(z=0\), nonzero cubic cofactor resultant and nonzero linear cofactor resultant. The marked root array is \((10,8,6;1,2,4;9,10,0)\), and its cubed values come from the row increments \((-4,-2,0)\) and column increments \((-8,-1,0)\). For any positive \(e\), add \(11^{3e}\) to the nine integral sums of those increments. At the southeast site the root is \(11^e\). Elsewhere the values are units, and each indicated residue root lifts by Hensel to an exact \(\mathbb Z_{11}\) cube root. The shifted cube values are pairwise distinct positive integers, increasing along both axes. Their real positive cube roots give the physical ordering, and the southeast root is the same integer in both realizations. The two cofactor residues remain units, with arbitrarily deep divisibility of the derivative by \(11\). A uniform divisibility theorem on fully rational positive grids would therefore need arithmetic beyond these resultant identities and their local reductions. [Modular specialization and unit lemma](../lean/WholeSquareNinthQuadratics.lean)

## The approximation from a secondary zero

Write \(A=s^2+su+u^2\), and let \(T_{su}=s-C_s/A\) be the secondary zero computed from the eight roots. On a positive full grid,
\[
 0<T_{su}-z=\frac{(s-z)(u-z)(s+u+z)}{A}
          <\frac{(s-z)(u-z)}{z}.
\]
The last comparison uses \(s,u>z>0\). If the roots are integers, \(D=\operatorname{den}(T_{su})=A/\gcd(A,C_s)\), and the positive difference \(T_{su}-z\) is at least \(1/D\). Thus
\[
 Z < D(s-Z)(u-Z).
\]
On a complete grid put \(m=s-Z,\ n=u-Z,\ L=3Z+m+n\). The amount of cancellation in \(D\) admits a bound independent of \(Z\) for a fixed pair \(m,n\). Indeed,
\[
 C_s=mA-mnL,\qquad 3A=L^2+(m+n)L+m^2-mn+n^2.
\]
Thus \(\gcd(A,C_s)\mid mn(m^2-mn+n^2)\), by multiplying the second identity by \(mn\) and removing the other terms. Since \(A>3Z^2\), this yields the second cutoff
\[
 3Z^2 < D\,mn(m^2-mn+n^2).
\]
At bounded positive \(m,n\), this forces the reduced denominator to grow at least quadratically with \(Z\). The two cutoffs allow the pair to vary. They would give effective finiteness from bounds on the respective right-hand sides. The cofactor content and the secant identities leave that upper estimate open, as well as a bound for the adaptive width and side denominator. [Approximation and denominator](../lean/WholeSquareNinthQuadratics.lean) · [Earlier adaptive quantities](WholeSquareAdaptiveRectangle.md)

The perimeter transfer, physical squares, raw determinant factors, elimination, cofactor gcd, modular specialization and rational approximation inequalities are kernel-checked. The Hensel lift and the interpretation of the named determinants as resultants are the written steps. [Pinned audit](../evidence/WholeSquareNinthQuadratics.kernel.log)
