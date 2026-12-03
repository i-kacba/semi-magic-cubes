# Projective rectangle phases at the square of the common gap

Let \(g\) be a primitive sorted additive cube grid with minimum root \(m=g_{00}\), maximum root \(Z=g_{22}\), and common cube-gap gcd \(G\). For any positive \(D\mid G\), put \(N=D^2\). The phase of an oriented rectangle is its diagonal root product divided by its opposite-diagonal root product in \((\mathbb Z/N)^\times\). All roots are units there. The difference of the cubes of the two products is the product of the horizontal and vertical cube gaps, so each phase has cube one. [Lean proof](../lean/WholeSquareRectanglePhaseProjective.lean)

## The projection center

Index the three intervals on either axis by \(12,02,01\), in this order. The nine phases are the images of \(u_i\otimes u_j\) under a homomorphism from \(\mathbb F_3^4\), where \(u_0=(1,0)\), \(u_1=(1,1)\), and \(u_2=(0,1)\). A coincidence of two phases, or a phase equal to the inverse of another, gives a congruence between positive products of four physical roots. Each product lies in \([m^4,Z^4]\). When the nine rational rectangle ratios are distinct, any projective collision forces \(D^2\le Z^4-m^4\). The equality case on the same side would identify rational ratios. On opposite sides it would give a product of two positive ratios strictly below one equal to one. For \(G\ge Z^2\) rational distinctness follows from the rectangle height theorem, and \(D=G\) separates all nine projective points. [Collision and kernel proofs](../lean/WholeSquareRectanglePhaseProjective.lean) · [Rational distinctness](../lean/WholeSquareRectangleDefectHeight.lean)

The kernel computation checks all 81 vectors over \(\mathbb F_3\). All nonzero vectors except the two signs of
\[
 K=(1,-1,-1,1)
\]
occur as a marked vector or a signed sum of two different marked vectors. Thus the image has either 81 elements and zero kernel, or 27 elements and kernel \(\langle K\rangle\). Both projections separate all nine unsigned directions in the abstract model. The quotient map for the second case is \((a,b,c,d)\mapsto(b+a,c+a,d-a)\). The kernel table, cardinalities and both abstract cases are checked by Lean. [Enumeration and image cardinality](../lean/WholeSquareRectanglePhaseProjective.lean)

## The integral obstruction in rank three

Write \(a,b,c\) for the products of the three even permutation transversals, with \(a\) the main diagonal product, and \(x,y,z\) for the odd products, with \(z\) the anti-diagonal product. Both triples have equal cubes internally modulo \(N\). The value of \(K\) is \(bc/a^2\) there. This uses a lift by rectangle cycles whose cubes are one. Each of the nine exponents of the reduced lift \(bc/a^2\) is \(1\bmod 3\). Any nine integral exponents with these residues and zero sum have total absolute value at least twelve. This lift attains twelve using six roots on each side.

If \(K\) vanishes, then \(a^2=bc,\ b^2=ac,\ c^2=ab\bmod N\). For
\[
 H=a^3+b^3+c^3-3abc
\]
the identity \(aH=(a^2-bc)^2-(b^2-ac)(c^2-ab)\) gives \(D^4\mid H\), since \(a\) is a unit. The ordering \(0<a<b,c<z\) gives
\[
 0<H\le(a+b+c)(z-a)^2,\qquad H<3Z^9.
\]
At \(D=G\) this eliminates rank three whenever \(G^4>H\), in particular when \(G^4\ge3Z^9\). The estimate leaves the interval starting at \(G=Z^2\) open. [Center reading, divisibility and height](../lean/WholeSquareRectanglePhaseProjective.lean)

## Both parities for an arbitrary divisor

Put
\[
 V_e=(a-b)(a-c)(b-c),\quad V_o=(x-y)(x-z)(y-z),\quad
 t_e=\gcd(N,V_e),\quad t_o=\gcd(N,V_o),\quad J=\gcd(t_e,t_o).
\]
Both Vandermonde products are nonzero in the large-\(G\) branch. The two possible internal ties would repeat rational rectangle ratios. The identities
\[
 \begin{aligned}
 V_e(a^2-bc)&=b(a-b)(a^3-c^3)-c(a-c)(a^3-b^3),\\
 V_e(a+b+c)&=(a-c)(a^3-b^3)-(a-b)(a^3-c^3)
 \end{aligned}
\]
and their cyclic rotations imply \(N\mid t_e(a+b+c)\) and \(N^2\mid t_e^2H\). The odd transversals give \(N\mid t_o(x+y+z)\) and \(N^2\mid t_o^2H\) with the **same integer** \(H\), since the sums of their cubes and the products of their triples agree over the integers. Taking the gcd gives
\[
 D^4\mid J^2H,\qquad D^4\le J^2H<3J^2Z^9.
\]
At \(D=G\ge Z^2\), the two positive sums each have size at most \(3Z^3\), forcing \(Z\le3t_e\) and \(Z\le3t_o\). [Both parity bounds and the combined divisor](../lean/WholeSquareRectanglePhaseProjective.lean)

verification machine checked all 52 declarations with `#print axioms` using Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The source SHA-256 is `c756f7ff84f65c187ba1bb333db577e49cd38c4eb1e1a6bdb9337d1ed273875e`. The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Kernel transcript](../evidence/WholeSquareRectanglePhaseProjective.kernel.log)

**Remaining case.** Full rank requires two nonzero Vandermonde products with the indicated large gcds. These inequalities give no upper bound for either gcd independent of the grid. Rank three below the determinant threshold also remains open. The results yield a conditional exclusion within the large-\(G\) branch and leave the existence problem unresolved. [Pinned kernel audit](../evidence/WholeSquareRectanglePhaseProjective.kernel.log)

