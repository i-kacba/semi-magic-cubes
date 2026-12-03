# Opposite side denominators and the center cube

In a sorted positive grid divide by the gcd of the four corner roots. Write the resulting primitive integer corners as \(a,c,g,i\) in row order, and the rational side roots as \(b,h\) (top and bottom) and \(d,f\) (left and right). Write \(z\) for the center. Set \(V=g^3-a^3,\ H=c^3-a^3\), so \(i^3=a^3+H+V\). Then
\[
 h^3-b^3=V,\qquad f^3-d^3=H,\qquad z^3=b^3+d^3-a^3 .
\]
Let \(P=\operatorname{den}(b)=\operatorname{den}(h)\), \(Q=\operatorname{den}(d)=\operatorname{den}(f)\), \(R=\operatorname{den}(z)\), \(L=\operatorname{lcm}(P,Q)\) and \(G=\gcd(P,Q)\). The original largest root of a primitive grid is \(Z=iL\). Indeed, \(R\mid L\), so \(L\) clears the grid. The original corner gcd clears it, and every common scale is a multiple of \(L\). A larger original scale would give common content in all nine roots.

## Exact denominators

For a pair \(y^3-x^3=K\), set \(X=xy\) and \(Y=x^3+y^3\). The point \((4X,4Y)\) belongs to \(E_K\colon y'^2=x'^3+16K^2\), and \(\operatorname{den}(X)=\operatorname{den}(x)^2\) at every prime, including \(2,3\) and primes dividing \(K\). The conventional abscissa \(4X\) loses at most a factor \(4\) in this denominator. The two resulting abscissas before scaling have gcd of denominators \(G^2\), and \(PQ=GL\). The point on \(E_K\) retains the lift condition \(2x^3=Y-K\) and \(X^3=x^3(x^3+K)\). Where \(x\ne0\), recovering \(x\) from a rational cube gives \(y=X/x\). The exact center condition is
\[
 2z^3=Y_V+Y_H-C,\qquad C=a^3+i^3.
\]

Each pair of denominators among \(P,Q,R\) has lcm \(L\). Thus at every prime where the valuations of \(P,Q\) differ, the center carries the larger valuation in full. It follows that \(\operatorname{lcm}(G,R)=L\). More precisely,
\[
 \gcd(P,Q)\gcd(P,R)\gcd(Q,R)=L\,\gcd(P,Q,R)^2 .
\]
These equalities give a route to the whole \(L\) if one can bound all three pairwise gcds. Bounding \(G\) alone leaves the other two. Forming a Fermat pair with the center and a neighboring side root changes the fixed twist to the moving gap \(b^3-a^3\) or \(d^3-a^3\). The proof of the displayed identity uses the exact rational center. [Lean](../lean/WholeSquareEllipticDenominatorGcd.lean) · [Kernel](../evidence/WholeSquareEllipticDenominatorGcd.kernel.log)

## What the literature supplies

- Everest, Ingram and Stevens, Theorem 1.1, give a primitive prime divisor of each term \(W_n\) for \(n>1\) for one non-torsion starting point on one cube-free Fermat twist. The prime is new in that sequence. There is no assertion about its appearance in a different EDS. Arbitrary independent side points also have no stipulated common index. [Everest–Ingram–Stevens](https://arxiv.org/html/math/0703553)
- Barańczuk, Naskręcki and Verzobio, Theorem 1.1, consider multiples of one point of an abelian variety isogenous over the number field to a power of an elliptic curve. The image coordinates must generate a rank-one group. Outside a finite set of primes, their intersection sequence is trivial away from multiples of one fixed index, and at those indices is an ordinary elliptic divisibility sequence. This describes the dependent common terms, which can retain the size of an entire EDS term. It neither gives an upper bound for arbitrary pairs with a prescribed center cube nor controls the changing excluded primes. [Barańczuk–Naskręcki–Verzobio](https://arxiv.org/html/2309.09699)
- Silverman's 2004 results on common EDS terms at independent indices use function fields, as does Theorem 1.3 of Barroero, Capuano and Turchet's 2024 paper. Gao's 2026 Theorem 1.1 bounds the generalized gcd height for arbitrary rational points off an exceptional set, again over function fields of curves in characteristic zero. These results leave the integer gcd of the rational grid denominators open. [Silverman 2004](https://doi.org/10.1007/s00229-004-0468-7) · [Barroero–Capuano–Turchet](https://doi.org/10.1007/s40993-023-00494-2) · [Gao](https://arxiv.org/html/2610.20379)
- Silverman, Proposition 9(a), does apply to arbitrary rational points of a fixed \(E_V\times E_H\) outside finitely many exceptional translates, conditional on Vojta for the blowup at the identity. Part (b) is the different assertion for multiples of a fixed point with Zariski-dense cyclic group. At good primes the height of the identity on each factor is the logarithm of its square-root denominator. The discrepancies at the finitely many remaining primes are bounded for the fixed models by local height comparison. The normalized roots are between \(0\) and \(i\), so their archimedean abscissas are bounded by \(4i^2\), and the abscissa heights are at most \(2\log P+O(\log(2i))\) and \(2\log Q+O(\log(2i))\). Absorbing the factor \(2\) in the freely chosen epsilon gives
\[
 \log G\le\epsilon\log(PQ)+C_{\epsilon,a,c,g,i}.
\]
The bound and its exceptional set depend on the fixed curves. [Silverman, Proposition 9](https://arxiv.org/html/math/0407415)

## The exact center on Silverman's exceptional curves

The following is a geometric argument outside the Lean declarations. It gives a fixed-corner consequence of the conjectural inequality on the full overlap branch, including equal denominators.

An exceptional curve disjoint from the identity has bounded gcd height, by restricting the exceptional divisor's height to that curve. A translate containing the identity is a subgroup. The two coordinate subgroups through the identity have a coordinate at infinity and contain no admissible affine pair. It remains to examine mixed subgroups through the identity with infinitely many rational points. These may be taken over \(\mathbf Q\), since a curve and a distinct conjugate intersect in only finitely many points.

The models \(E_V,E_H\) are isomorphic over \(\overline{\mathbf Q}\) and are \(\mathbf Q\)-isogenous precisely when \(t=(H/V)^{1/3}\) is rational. Indeed the isomorphism scales the coordinates by \(t^2,t^3\). If \(t\) is nonrational, \(T^3-H/V\) is irreducible over \(\mathbf Q\) and also over \(\mathbf Q(\zeta_3)\). Over that latter field all geometric endomorphisms are defined, while an automorphism taking \(t\) to \(\zeta_3t\) multiplies the isomorphism by a nontrivial automorphism of order three. No nonzero geometric homomorphism is fixed. When \(t\) is rational, identify both factors with \(E_V\). The rational endomorphism ring is \(\mathbf Z\), since complex conjugation fixes only the rational integers in the geometric endomorphism ring. A mixed rational elliptic subgroup is then the image of \(U\mapsto([m]U,[n]U)\) with coprime nonzero integers \(m,n\). To see this, compose an isogeny from \(E_V\) to the subgroup with its two projections, and divide the two resulting integer multipliers by their gcd. The resulting map identifies \(E_V\) with the subgroup.

Use the unscaled ordinate \(Y=y'/4\) on \(E=E_V\) and write
\[
 S(U)=Y([m]U)+t^3Y([n]U).
\]
The center is the cover \(2z^3=S-C\). The ordinate \(Y\) is odd with one triple pole at the identity. As \(E[m]\cap E[n]=\{O\}\), the pole set \(T\) of \(S\) is \(E[m]\cup E[n]\), with the possible deletion of \(O\). If \(|m|=|n|=1\), then \(S=(\pm1\pm t^3)Y\). The finite branch values of \(Y\) are \(\pm V\), by \(X^3=(Y^2-V^2)/4\). Since \(C=2a^3+H+V>H+V\), every zero of \(S-C\) is simple when the coefficient is nonzero. A zero coefficient gives no positive center.

Otherwise suppose a geometric component of the smooth cover had genus at most one. Its nonconstant map \(\pi\) to \(E\) makes it an elliptic curve \(D\), with an isogeny \(\pi\) once an origin above \(O\) is chosen. On \(D\) set \(v(U)=z(U)\) and \(w(U)=-z(-U)\). Oddness gives \(w^3-v^3=C\) and \(w^3+v^3=S\circ\pi\). The product-coordinate formula supplies a nonconstant morphism \(D\to E_C\) with ordinate \(S\circ\pi\). A morphism of elliptic curves is an isogeny followed by a translation. The pole set of its ordinate is a coset of its kernel, so its image \(T\) under \(\pi\) must be a coset.

If both \(|m|,|n|>1\) and \(O\in T\), the union of the two incomparable subgroups cannot be a subgroup. If \(O\notin T\), choose \(x,y\) from the respective kernels with \(2x\ne0\) and \(y\ne0\). The roles can be swapped, as at least one of the coprime integers has absolute value above two. A coset containing \(x,y\) contains \(2x-y\), which is in neither kernel. If one absolute value is one and the other is \(k>1\), deletion of \(O\) would give a coset of size \(k^2-1\) inside \(E[k]\), impossible by divisibility. With \(O\) retained, the map \(D\to E_C\) has kernel \(\pi^{-1}(E[k])\), exactly the kernel of \([k]\circ\pi\). It therefore differs from \([k]\circ\pi\) by an origin-preserving isomorphism of short Weierstrass curves, which rescales the ordinate. This would make \(S\) proportional to \(Y([k]U)\). Subtracting the nonzero \(Y([k]U)\)-term in \(S\) would make \(Y(U)\) proportional to \(Y([k]U)\), contradicted by their different pole sets. This excludes genus at most one, including the case of an unramified cubic cover. Faltings gives finitely many rational points on the remaining components over a fixed subgroup. Finitely many such subgroups suffice for the exceptional set in Proposition 9. [Silverman, exceptional set and proof](https://arxiv.org/html/math/0407415)

## Scope of the resulting bound

For fixed corners and \(G\ge L^\delta\) with any fixed \(\delta>0\), choose \(\epsilon<\delta/(1+\delta)\). The conjectural inequality gives
\[
 [\delta-\epsilon(1+\delta)]\log L\le C_{\epsilon,a,c,g,i}.
\]
The exceptional cases above also have bounded \(L\) on this branch. This covers \(P=Q\) and any \(P\ne Q\) with sufficient overlap. The arithmetic implication uses only integer powers in `overlap_bound`. Neither the geometric argument nor Vojta is an axiom of the Lean module.

A uniform bound on \(L\) from this route would follow from a uniform version of the gcd estimate after accounting for the changing archimedean heights, uniform treatment of its exceptional points, and control on the branch \(G<L^\delta\). For example a bound \(\gcd(U,W)\le K L^\eta\) for all three pairs \(U,W\in\{P,Q,R\}\) with a single absolute \(K\) and \(\eta<1/3\) gives \(L^{1-3\eta}\le K^3\), by the exact gcd product. The missing estimates are those involving \(R\) and the uniform constants across changing primitive corners. Even uniform control of \(L\) would need a further upper bound on the normalized corner height \(i\) to bound \(Z=iL\). The checked local equal-denominator family allows arbitrary overlap but does not supply two simultaneous rational side points. [Local control](../lean/WholeSquareEqualDenominator.lean)
