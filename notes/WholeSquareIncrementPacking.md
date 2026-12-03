# Full-grid packing of opposite increment discriminants

Let \(g\) be a sorted positive primitive integer root grid and write \(Z=g_{22}\). Use \(U_D,U_C\) for the actual four-numerator products of the opposite increment ratios in the two matchings \(00,11\) and \(01,10\). Let \(G_D,G_C\) be the products of the four corresponding step gcds. Write \(I(n)\) for the full part of \(n\) supported on \(p\equiv2\bmod3\), including \(2\), and set
\[
 L=\operatorname{lcm}\big(I(\gcd(Z,g_{02})),I(\gcd(Z,g_{12})),
                         I(\gcd(Z,g_{20})),I(\gcd(Z,g_{21}))\big).
\]

## Assembling the integer bound

For an inert \(p\), put \(\alpha_i=\min(v_p(g_{i2}),v_p(Z))\) and \(\beta_j=\min(v_p(g_{2j}),v_p(Z))\). In rectangle \(ij\), twice its two-step-content depth is at least the sum of its numerator depths. That sum is \(2|\alpha_i-\beta_j|\). The four distances around the cycle have sum at least twice the range of the four arm depths. Primitivity makes the minimum depth zero, since divisibility of \(Z\) and all four arms by \(p\) would make every root divisible by \(p\). Consequently
\[
 2v_p(L)\le v_p(G_DG_C),
 \qquad L^2\mid G_DG_C .
\]
The two products \(U_DG_D,U_CG_C\) are the products of the four actual long steps, each strictly less than \(Z\). Take the matching with the larger \(G\). Its \(G\) is at least \(L\), giving
\[
 L\min(U_D,U_C)<Z^4 .
\]
The Lean declaration `best_pair_upper` assumes a sorted primitive grid and uses the same `gridWeight` as the prior lower bound \(Z<4\min(U_D,U_C)\). Its prime-product divisibility is part of the proof. Each arm gcd divides \(Z\), so \(L\mid Z\) and this estimate alone gives a threshold at least \(Z^3\). [Local rectangle inputs](../lean/WholeSquareIncrementDiscriminants.lean) · [Earlier lower bound](../lean/WholeSquareParallelStepHeight.lean)

## Three shifts read from the four discriminants

Let \(b_i=g_{i2}\), \(c_j=g_{2j}\), and \(r_{ij}=g_{ij}\) for \(i,j<2\). Put \(x=r_{11}\), \(H=c_1^3-c_0^3\), \(V=b_1^3-b_0^3\). The three translated cube values are \(x^3-H,x^3-V,x^3-H-V\) at \(10,01,00\), respectively. They are distinct in the physical chamber.

For a function \(f\) of a root write \(F_{ij}(f)=f(b_i)+f(c_j)-f(Z)-f(r_{ij})\). The readings \(F_{ij}(t^2)\) are the signed radicals after restoring the gcd weights. Then
\[
 F_{ij}(f)-F_{11}(f)+f(b_1)-f(b_i)+f(c_1)-f(c_j)=f(x)-f(r_{ij}).
\]
Write \(d_k,e_k,s_k\) for the three drops at powers \(1,2,3\) in the order \(10,01,00\). Thus \((s_1,s_2,s_3)=(H,V,H+V)\). The finite differences give \(e_k=d_k(2x-d_k)\), \(s_k=d_k(3x^2-3xd_k+d_k^2)\). In particular
\[
 \det\begin{pmatrix}d_1&e_1&s_1\\d_2&e_2&s_2\\d_3&e_3&s_3\end{pmatrix}
 =-d_1d_2d_3(d_2-d_1)(d_3-d_1)(d_3-d_2).
\]
Every factor on the right is nonzero. The left side is divisible by \(\gcd(H,V)\), and \(s_3=s_1+s_2\) lets its last row be replaced by \((d_3-d_1-d_2,e_3-e_1-e_2,0)\). That last row is \((m,J,0)\), with \(m=r_{01}+r_{10}-r_{00}-x\) and \(J=r_{01}^2+r_{10}^2-r_{00}^2-x^2\). Put \(a=r_{00}\), \(b=r_{10}\), \(c=r_{01}\). Expanding along this row and cancelling \(d_1d_2(d_2-d_1)\) gives the exact residual
\[
 m\big(x(b+c)+bc\big)-J(x+b+c)=(x-a)(b-a)(c-a).
\]
Here \(H/d_1=x^2+xb+b^2\) and \(V/d_2=x^2+xc+c^2\) give the two cofactor factors. Subtracting the displayed right side and expanding gives \(a^3+x^3-b^3-c^3\), so this residual equation recovers the inner cube equation. Its right side retains the product of three actual root differences. The determinant's gap divisibility gives no lower bound for either step-content product when the two shift gaps are coprime. [Finite-difference identities](../lean/WholeSquareIncrementShifts.lean)

## The single mixed reading retains the four cube conditions

This comparison works on any positively ordered additive table of rational cube **values** with a rational southeast frame. Let \(W_{ij}=F_{ij}(t^2)\) and
\[
 J=W_{00}-W_{01}-W_{10}+W_{11}=r_{01}^2+r_{10}^2-r_{00}^2-r_{11}^2 .
\]
Then **\(J\) is rational if and only if all four northwest roots are rational**.

To prove the forward implication, adjoin \(\zeta_3\) and all four radicals. Over \(\mathbb Q(\zeta_3)\), roots whose squared values are in different cubic classes belong to different characters of the Kummer Galois group. The passage from rational cubic classes to classes over \(\mathbb Q(\zeta_3)\) is injective by the degree-two norm. The class for \(r_{ij}^2\) is the class of \((r_{ij}^3)^2\); it is trivial exactly when the original positive root is rational. If \(J\) is rational, the terms of each nontrivial character must cancel within that character space.

A class with one term cannot cancel. Two terms could cancel only by equality of two distinct positive roots. If three terms cancel, the signs require \(a^2+b^2=c^2\) for the three roots, where the fourth root \(d\) has the sign of \(c\). Since \(a,b<c\), one has \(a^3+b^3<c(a^2+b^2)=c^3<c^3+d^3\), which contradicts additivity. If all four terms form one nontrivial class, cancellation would give \(J=0\). The inner rectangle has \(J>0\) by strict concavity of \(t^{2/3}\) on positive cube values. This exhausts the possible nontrivial classes. The reverse implication follows immediately from the displayed identity. For an integer frame each \(r_{ij}\) is an algebraic integer, so \(J\) is an algebraic integer as well. In this case integrality of \(J\) is equivalent to integrality of all four northwest roots.

The generic degree sharpens this obstruction. Over \(K=\mathbb Q(\zeta_3)(Z,b_0,b_1,c_0,c_1)\) the four irreducible Fermat forms \(b_i^3+c_j^3-Z^3\) give independent cubic classes by valuations at their distinct divisors. The four cubics
\[
 (b_i^2+c_j^2-Z^2-W_{ij})^3=(b_i^3+c_j^3-Z^3)^2
 \qquad(i,j<2)
\]
generate the full degree-\(81\) field extension. A nontrivial automorphism changes at least one of the four independent character terms of \(J\), so \(J\) itself has degree \(81\). At fixed distinct positive \(H,V\), the three shifted roots over the centre-root line have independent cube radicals of \(x^3-H,x^3-V,x^3-H-V\). The three polynomials have disjoint simple zero sets. Each shift contributes its own ramification to the degree-\(27\) cover, whose nine branch points have index \(3\) and whose points over infinity are unramified. Its smooth normalization has genus \(55\) by Riemann–Hurwitz. The calculation is for fixed shifts and supplies no height bound as they vary.

Thus replacing the four cube tests by rationality of the mixed reading retains the entire northwest cube condition, also at small \(L\). The finite-difference determinant and the local credits yield no bound with exponent below \(1\) for the smaller numerator product. Such a bound would require further quantitative control of the simultaneous rational shifts or of the two step-content products.

Lean checks the full-grid prime-product assembly, the three shifts, finite-difference determinant, cubics of the individual readings and the three-term cancellation inequality. The full rationality equivalence is checked in the follow-up by an algebraic-closure proof that also handles repeated classes. The generic degree and genus calculations above use the written proofs. [Packing Lean](../lean/WholeSquareIncrementPacking.lean) · [Packing audit](../evidence/WholeSquareIncrementPacking.kernel.log) · [Shift Lean](../lean/WholeSquareIncrementShifts.lean) · [Shift audit](../evidence/WholeSquareIncrementShifts.kernel.log) · [Rationality equivalence](../lean/WholeSquareMixedReadingRational.lean)
