# Common triple denominators at the four ordinary corner fibres

Let \(A=g_{00}\), \(B_i=g_{i0}\), \(C_j=g_{0j}\), and \(r_{ij}=Ag_{ij}/(B_iC_j)\) in a sorted primitive additive cube grid. Set \(L_{ij}=1-r_{ij}^3=a_i b_j\), with \(a_i=1-(A/B_i)^3\) and \(b_j=1-(A/C_j)^3\). The corner parameter is \(Q=a_1a_2b_1b_2=L_{11}L_{22}=L_{12}L_{21}\). Write \(Q=a/b\) in lowest terms, \(b>0\), and set
\[
 F=(a+b)(2b-a)(a+4b)(5b-a),\qquad
 D=\frac{(a+b)(2b-a)}{(a+4b)(5b-a)}.
\]
For \(p>5\), a prime of nonzero cube digit in \(D\) divides \(F\), the two parameters \(Q,1-Q\) are units, and just one of \(-1,2,-4,5\) is the reduction of \(Q\). The two complementary pairs of interior root ratios give \(X_d=r_{11}/r_{22}\) and \(X_c=r_{12}/r_{21}\). All statements below use both pairs and also allow the crossed tie \(X_c=1\). [Corner criterion](WholeSquareFourBranchParameter.md) · [Elliptic quotient maps](WholeSquareComplementSexticMarks.md#elliptic-maps-and-ranks)

## Elimination at the unit ratios

Write \(d=4(Q-1)\) for the plus parameter. Its model is \(y^2=x^3+9x^2-6dx+d^2\); the minus model swaps \(Q\) and \(1-Q\), with the substitution \(X\mapsto-X\) upstairs. The discriminant of the plus model is \(-432d^3(d+4)\), so both models are good at each \(p>5\) dividing \(F\). For a ratio \(X\), the plus abscissa is \(dX/(X+1)^2\). The 3-division polynomial is
\[
 \psi_3(x)=3x\bigl(x^3+12x^2-12dx+4d^2\bigr).
\]
At unit \(X\) whose reduction differs from \(-1\), the nonflex factor after substitution and multiplication by \((X+1)^6\) is \(4d^2((X^2+X+1)^3+QX^3)\). Thus triple-to-identity for the plus mark requires \(X=-1\) or \((X^2+X+1)^3+QX^3=0\) in the residue field. For the minus mark use \(1-Q,-X\).

When both reductions of \(X\pm1\) are units, put \(t=X+X^{-1}\), \(U=(1+t)^3+Q\), \(V=(1-t)^3+1-Q\). For the two triples to be in the formal group requires \(U=V=0\) modulo \(p\). There is also the integral elimination identity
\[
 3(8Q^2-8Q+27)
   =12(2Q-1-5t)U+
   (25-2(2Q-1-5t)(t+3))(U+V).
\]
When \(X\equiv1\), the minus point reduces to \(O\), and the plus equation at \(X=1\) requires \(Q=-27\). When \(X\equiv-1\), the plus point reduces to \(O\), and the minus equation at \(X=-1\) requires \(Q=28\).

The same elimination controls powers. Write \(e_\pm=v_p B([3]P_\pm)\), where \(B\) is the reduced square-root denominator of the abscissa and the depth of \(O\) is \(+\infty\). At a nonzero affine point reducing to 3-torsion, the simple root of \(\psi_3\) measures the exact depth of the triple. Indeed the 3-torsion point lifts uniquely in its residue disk, its ordinate is a unit, the abscissa is an étale parameter there, and multiplication by 3 is étale. On the chart \(X\equiv\pm1\) the point reducing to \(O\) has depth \(v_p(X\mp1)\) directly from its abscissa, and tripling preserves it. This gives
\[
 v_p\Phi(Q)\ \ge\ \min(e_+,e_-),\qquad
 \Phi(Q)=(Q+27)(Q-28)(8Q^2-8Q+27)
\]
for unit \(X\) when the minimum is positive. For example, on the \(X\equiv1\) chart, \(X\equiv1\bmod p^{\min(e_+,e_-)}\), so the pulled-back plus equation gives \(Q+27\equiv0\) at that precision. The other boundary chart gives \(Q-28\) at that precision. [Division polynomial and formal groups, Silverman](https://doi.org/10.1007/978-1-4757-3849-0)

At \(q_0=-1,2\) one has \(|\Phi(q_0)|=2\cdot13\cdot29\cdot43\); at \(q_0=-4,5\) one has \(|\Phi(q_0)|=2^5\cdot11\cdot17\cdot23\). With \(Q\equiv q_0\bmod p\) and unit \(X\),
\[
 \min\bigl(v_p(Q-q_0),e_+,e_-\bigr)\le v_p(\Phi(q_0))\le1
\]
for \(p>5\). The first inequality follows by replacing \(Q\) by \(q_0\) to the indicated precision.

The cubed factorization cuts the six candidate primes down to two. At unit \(X=u/v\), the orders of \(u,v\) agree. A negative common order would give negative order for \(Q\), and a positive common order would give \(Q\equiv1\). Hence \(u,v\) are units. Homogenizing the two residue conditions produces
\[
\begin{aligned}
 &(1-u^3)(1-v^3)=q_0,\\
 &u+v=0\quad\text{or}\quad (u^2+uv+v^2)^3+q_0(uv)^3=0,\\
 &u-v=0\quad\text{or}\quad (u^2-uv+v^2)^3-(1-q_0)(uv)^3=0.
\end{aligned}
\]
The finite residue check at the six candidate primes excludes every pair \((p,q_0)\) except possibly \((13,2),(43,2)\). Thus with \(M=13\cdot43=559\), at \(p>5\) outside \(M\), simultaneous triple-to-identity occurs precisely in the nonunit ratio case below. On the exact crossed tie \(X_c=1\), the simultaneous condition requires \(Q+27=0\) modulo \(p\). This excludes even the two remaining cases, since \(2+27=29\). The common denominator of all four triples on that tie has no overlap with \(F\) outside \(2,3,5\). [Algebra and finite fibre exclusion](../lean/WholeSquareFourBranchMarks.lean)

## Nonunit ratios and integral gap divisibility

If \(v_p(X)\ne0\), both elliptic abscissae have order \(|v_p(X)|\). Both reductions are nonzero flexes. Tripling has that exact depth, since \(x\) is a parameter at either flex and multiplication by three is étale. Equivalently, if \(X=u/v\) has positive order and \(v\) has a pole, then \(u\) is a unit with \(v_p(1-u^3)=-3v_p(v)\). If \(v\) is integral then \(u\) vanishes, \(v\) is a unit, and \(v^3\equiv1-Q\bmod p\). Exchange the two entries for negative order of \(X\).

Define the common depth of the four triples by \(m_p=\min(e_{+,d},e_{-,d},e_{+,c},e_{-,c})\). Let \(C_W\) be the product of the reduced numerator and denominator of \(B_2/B_1\) and those of \(C_2/C_1\). Put \(\mathcal E=(B_2^3-B_1^3)(C_2^3-C_1^3)\). There is a global divisibility on the full integer grid:
\[
 \left(\prod_{p>5}p^{\min(v_p(F),m_p)}\right)^3
 \ \mid\ (559 C_W)^3\,\mathcal E .
\]
In fact, if either ratio is a unit, the clipped depth at \(p\mid F\) is bounded by \(v_p(559)\). If both ratios are nonunits, \(m_p=\min(|v_p(X_d)|,|v_p(X_c)|)\). In the diagonal valuation the axial contribution to \(v_p(g_{11})-v_p(g_{22})\) is \(v_p(B_2/B_1)+v_p(C_2/C_1)\). In the crossed one it is \(v_p(B_2/B_1)-v_p(C_2/C_1)\). Both have magnitude at most \(s_p=v_p(C_W)\). For \(n=\max(0,m_p-s_p)\), one interior root of each pair is divisible by \(p^n\). They share a row or column, so the shared-axis cube difference is divisible by \(p^{3n}\). By additivity it is one of the two differences in \(\mathcal E\). This proves the claimed divisibility and uses the complete four-cell interior, including \(g_{22}\). At a prime avoiding the four axial roots the full common depth in this branch contributes its cube to the corresponding gap.

Before tripling at least one sign of each pair is integral at every \(p>5\) dividing \(F\), since a native pole can only come from its own residue \(X=-1\) or \(X=1\). A same-sign common denominator has an explicit axis collision. If the plus denominators for both pairs have positive depth then \(L_{11}+L_{22}\equiv L_{12}+L_{21}\equiv2\), with equal products \(Q\). The two unordered pairs of products therefore coincide in the residue field and one axial complement ratio is \(1\). If the minus denominators for both pairs have positive depth then \(L_{11}\equiv L_{22}\) and \(L_{12}\equiv L_{21}\). The two complement ratios \(a_2/a_1\) and \(b_2/b_1\) reduce to the same sign \(1\) or \(-1\). To read these ratios in the residue field, use their unit expressions as quotients of the unit \(L_{ij}\), which also works when the individual axial complements have poles. [Integral depth and gap checks](../lean/WholeSquareFourBranchMarks.lean)

## Cubic norm supports and the remaining primes

At every prime of unit \(Q\), each of the eight complement valuations \(v_p(a_i),v_p(b_j),v_p(L_{ij})\) is a multiple of three. A nonpositive valuation of \(1-z^3\) is a multiple of three. In each complementary pair the two orders add to zero, so this applies to both orders even when only one is nonpositive. All mixed sums \(v_p(a_i)+v_p(b_j)\) are therefore zero modulo three. At least one of the four axial orders is nonpositive, since their sum is zero. Its congruence propagates through the mixed sums to the other three. Consequently the nonzero cube digits of \(D\) away from \(2,3,5\) are disjoint from the nonzero cube digits of all eight complements at once. This separates these supports for the entire rational grid and for both factorizations. [Valuations on the eight complements](../lean/WholeSquareFourBranchMarks.lean)

In the accompanying ellipse specialization, both \(X\)'s are units at the simple branch \(Q=-1\), with all nine roots units locally. The elimination above implies that each pair has at least one triple with zero denominator depth at its fresh primes, even when \(D\) has nonzero cube digit. The example uses the local ninth root from the ellipse calculation. A global bound for the primes where the full rational lift meets these ordinary fibres remains open. The divisibility controls the intersection with the four marked denominators. An estimate for the actual branch support of \(D\) must also cover the ordinary primes outside that intersection. [Ellipse calculation](../lean/WholeSquareFourBranchEllipse.lean)

Lean verifies the pullback and elimination identities, the cubed residue conditions and finite exclusions, the native axis collisions, all eight valuation congruences, and the valuation and divisibility inputs to the integral gap bound. The group-theoretic interpretation of the division polynomial and depth, and the resulting prime-by-prime assembly, are given above. [Lean](../lean/WholeSquareFourBranchMarks.lean) · [Pinned audit](../evidence/WholeSquareFourBranchMarks.kernel.log)
