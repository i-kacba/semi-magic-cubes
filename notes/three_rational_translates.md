# Three rational translates and the two-point bound

For rational \(0<H<K\), let \(T(H,K)\) consist of the positive rational values \(t\) for which \(t,t+H,t+K\) are rational cubes. A positive integer semi-magic square of nine distinct cubes exists if and only if some \(T(H,K)\) has at least three elements. Thus its nonexistence is equivalent to the uniform bound \(\#T(H,K)\le2\). The Lean statements use extended cardinality, so the equivalences require no prior finiteness theorem. [Lean proof](../lean/ThreeRationalTranslates.lean)

An integer square supplies three translated rows by the existing additive-grid equivalence. Conversely, if two differently translated rows overlap, the two opposite cells at the matching offsets and their common cell form a nonconstant progression of positive rational cubes. Euler’s progression theorem excludes this. The nine cells are therefore distinct. Clearing their root denominators and applying the existing grid-to-square map gives the official integer witness. The formalization refers to the **type** of the upstream conjecture and uses both directions of this construction. [Additive grid](../lean/AdditiveGrid.lean) · [Cube progressions](../lean/CubeProgressions.lean) · [Rational-to-integer bridge](../lean/WitnessSearch.lean)

The map \((x,y,z)\mapsto x^3\) gives a bijection from the affine rational points with \(x>0\) of
\[
y^3-x^3=H,\qquad z^3-x^3=K
\]
to \(T(H,K)\). The other roots are positive by the gap inequalities. Two points occur for \((H,K)=(4118877,235655784)\), with root triples \((72,165,618)\) and \((115,178,619)\). This proves the lower bound two for that fiber. The existence of a third point remains open. [Lean proof](../lean/ThreeRationalTranslates.lean)

## Coprime shape and cubic twist

Reduce \(H/K=m/n\) and set \(s=K/n\). Then \((H,K)=s(m,n)\), with \(0<m<n\), \(\gcd(m,n)=1\), and \(s>0\). Multiplication of the roots by \(d>0\) carries the entire fiber bijectively to the fiber for \((d^3H,d^3K)\). If \(s=a/b\) in lowest terms, multiplication of the gaps by \(b^3\) gives the integer scale \(ab^2\). Removing cube divisors gives a positive cube-free integer \(c\). It suffices to prove the bound for every \((cm,cn)\) with these hypotheses. There is no coprimality condition between \(c\) and \(mn\). The scale matters even for existence of one point. The fiber for \((1,9)\) is empty by Fermat’s theorem for exponent three, while \(1\in T(7,63)\) via the roots \((1,2,4)\). [Lean proof](../lean/ThreeRationalTranslates.lean)

## Relations between starts

Let \(A\) be any nonempty set of distinct starts, \(B=\{0,H,K\}\), and \(D(S)=\{u+v-2w:u,v,w\in S\}\). The Lean theorem `starts_mixed_defect` gives
\[
D(A)\cap(-D(B))=\{0\}.
\]
In fact, cancellation forces each of the two ordered triples to be constant. The sum of the two defects is the progression defect of three cells. Euler’s theorem makes those cells equal, and injectivity recovers their two indices. For example, three distinct starts \(u,v,w\) satisfy \(u+v-2w\ne 2K-H\). Fermat’s theorem for exponent three also gives \((A+A-A)\cap(B-B-B)=\varnothing\), since equality would express one positive cube as the sum of two others. This second restriction uses the actual translation. [Lean proof](../lean/ThreeRationalTranslates.lean)

## Divisor relations on the genus-ten curve

There is also a restriction in the Jacobian. The following geometric argument uses Basili’s theorem and is outside the Lean certificate.

The projective closure \(C\) in \(\mathbb P^3\) is a smooth complete intersection of two cubics. In the Jacobian matrix the coefficient directions of \(X^2,Y^2,Z^2,W^2\) are pairwise distinct since \(HK(K-H)\ne0\), and at least two coordinates are nonzero at every point. A smooth projective complete intersection curve is geometrically connected here, hence geometrically integral. It has degree nine and genus ten by adjunction. A line containing a length-four subscheme of \(C\) would annihilate both restricted cubic equations identically, hence lie on \(C\). The rational line \(W=0,\ Y=X\) meets \(C\) in three geometric points. Basili’s Theorem 4.2 gives geometric gonality \(9-3=6\). The pencil of planes through this same line realizes degree six over \(\mathbb Q\). [Basili, *Indice de Clifford des intersections complètes de l’espace*](https://doi.org/10.24033/bsmf.2276)

Let \(O=(1:1:1:0)\) and let \(P_1,P_2,P_3\) be three distinct positive affine points. For any nonzero integer vector \((n_1,n_2,n_3)\) satisfying \(\sum_i n_i[P_i-O]=0\) in \(J(C)\),
\[
\max\!\left(\sum_i\max(n_i,0),\sum_i\max(-n_i,0)\right)\ge6 .
\]
Indeed, the left side is the pole degree of a function realizing that nonzero principal divisor. In particular all distinct effective divisors of degree five have distinct classes. The four rational marked points give 56 such divisors. At infinity there are also four rational divisors of degree two, the conjugate pairs among \((1:\zeta^i:\zeta^j:0)\) other than \(O\). Allowing these gives \(56+4\cdot20+10\cdot4=176\) distinct rational classes after subtracting \(5O\). Faltings gives finiteness for each fixed fiber. The uniform upper bound two remains open. [Fixed-ratio twists and their quotients](three_point_twist.md) · [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432)

The formal results were checked with Lean 4.33.1 against formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All 15 public theorems report exactly `propext`, `Classical.choice`, and `Quot.sound`. [Theorem statements and axiom checks](../lean/ThreeRationalTranslates.lean)
