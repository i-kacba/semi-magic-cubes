# Height and spacing of the six Heron transversal marks

Let \(Z\) be the largest root of a primitive positive distinct integer grid, \(D=d u^6\) its signed Heron discriminant, and \(d\ne0\) the signed sixth-power-free representative. Write \(R_i=(12H_i,-36N_i)\) on \(E'_D:Y^2=X^3-432D\) for the six transversal marks. On the reduced curve \(E'_d\), divide their coordinates by \(u^2,u^3\), respectively. The Néron–Tate height \(\widehat h\) below has the convention \(\widehat h(P)=\frac12\lim_{j\to\infty}4^{-j}h(x([2^j]P))\). Let \(\mu(d)>0\) be the least height of a nontorsion point on \(E'_d(\mathbb Q)\), and let \(s\) be the rank spanned by the six marks modulo rational torsion. The known nontorsion and parity results give \(1\le s\le5\). The ambient rank can exceed \(s\). [Coordinates, parity and nontorsion](WholeSquareHeronTransversalIsogeny.md)

## Uniform upper height with the exact cancellation

If \(a,b,c\) are the positive pair products of a packet, each is at most \(Z^2\), so
\[
 H_i=a^2+b^2+c^2+ab+bc+ca\le6Z^4,\qquad
 X_i=12H_i\le72Z^4.
\]
The torsion window \(H_i^3<N_i^2<3H_i^3/2\) and \(D=4H_i^3-3N_i^2\) give \(|D|<H_i^3\). In particular \(|d|u^6<216 Z^{12}\).

Choose \(\delta^6=D\). On the fixed curve \(E'_1:y^2=x^3-432\) the normalized abscissa is \(x_i=X_i/\delta^2\), so \(x_i^3=X_i^3/D\). The absolute logarithmic height of this rational number is the logarithm of its reduced numerator in absolute value, since \(X_i^3>|D|\). With
\[
 G_i=\gcd(X_i^3,|d|u^6),\qquad C_i=\gcd(X_i,u^2),\qquad A_i=X_i/C_i,
\]
one has
\[
 h(x_i)=\frac13\log\frac{X_i^3}{G_i},\qquad
 G_i=C_i^3\gcd(A_i^3,|d|).
\]
The second identity follows by cancelling \(C_i^3\) and using \(\gcd(A_i,u^2/C_i)=1\). This distinguishes the actual cancellation from the scale \(u\). Absolute heights use every conjugate and the formula works for either sign of \(D\).

The duplication map on this fixed abscissa line is \([x:z]\mapsto[x^4+3456xz^3:4x^3z-1728z^4]\). Its archimedean coefficient sum is at most \(3457\) and its coefficients are integral. Thus \(h(x([2]P))\le4h(x(P))+\log3457\) over any number field. Iteration and invariance under the scaling isomorphism give the following bounds, where the middle expression uses only the raw abscissae and \(D\).
\[
 B:=\max_i\widehat h(R_i)
 \ \le\ \frac16\log\!\left(3457\max_i\frac{X_i^3}{G_i}\right)
 \ \le\ 2\log Z+C_0-\frac16\log G_*,
 \quad
 C_0=\tfrac12\log72+\tfrac16\log3457,\quad G_*=\min_i G_i. \tag{1}
\]
This bound charges a large \(u\) only to the extent that it cancels in the actual abscissae.

Voutier–Yabuta's Theorem 1.2 applies to the sixth-power-free integer \(b=-432d/k^6\), where \(k\mid6\) and \(|b|\ge|d|/108\). Consequently
\[
                  \mu(d)>c_b\log |d|-3 . \tag{2}
\]
One can always take \(c_b=1/36\). The sharper values are \(1/6\) if every Tamagawa number at \(p>3\) is one, \(1/24\) if a factor of two occurs and none is divisible by three, and \(1/18\) if a factor of three occurs and none is even. When both factors occur the coefficient is \(1/36\). The additive constant \(3\) covers both signs and the possible rescaling by \(k\). [Voutier–Yabuta, Theorem 1.2, Acta Arithmetica 173 (2016)](https://arxiv.org/html/1305.6560v4)

## Counting distinct lattice vectors with the physical signs

Let \(M\) count distinct **actual points** among the six marks, and \(q\) count their different nonzero classes in the free lattice up to sign. Six distinct unordered shapes are known. The map from shape to \((H,N)\) can have fibres, so the shape result supplies neither \(M=6\) nor \(q=6\). If the separate four-point lower bound is available one may use \(M\ge4\) here. [Six shapes and distinction from the isogeny marks](WholeSquareHeronSixShapes.md)

All six ordinates on the reduced model are negative and all abscissae are positive. In a pair of opposite free classes, negation pairs the two torsion cosets, and only one point in each pair has negative ordinate. Therefore \(q\ge\lceil M/\vartheta\rceil\) with \(\vartheta=|E'_d(\mathbb Q)_{\rm tors}|\le6\). The torsion order bound follows from prime-to-\(p\) injection at good primes \(p\equiv2\bmod3\), using \(\# E'_d(\mathbb F_p)=p+1\) and Dirichlet as in the transversal isogeny note.

The bounded arc improves this count. Put \(b'=-432d\). For \(d<0\), the physical window gives \(X>2(b')^{1/3}\). If there is a rational point of order two, put \(z=X/(b')^{1/3}>2\). The unique such point is \((-(b')^{1/3},0)\), and translation by it changes the normalized abscissa to \(-1+3/(z+1)<0\). If there is rational \(3\)-torsion, its nonzero points are \((0,\pm\sqrt{b'})\), by the division polynomial and \(b'>0\). Write \(v=|Y|/\sqrt{b'}\), so \(v^2=z^3+1\). Translation by them has normalized abscissae \(2(1+v)/z^2<2\) and \(2(1-v)/z^2<0\). The first inequality uses \((z^2-1)^2-v^2=z^2(z+1)(z-2)>0\). The translated points are outside the physical abscissa interval even after negation. Both types of torsion can occur together only when \(b'\) is a rational sixth power, the single normalized class \(d=-108\). Thus \(\vartheta=1\) is valid for \(d<0\) outside that fixed class.

For \(d>0\), nonzero rational \(3\)-torsion requires \(d\) to be both a cube and a square. Indeed a nonzero torsion abscissa has \(X^3=1728d\) and \(Y^2=1296d\), while the zero abscissa gives negative \(Y^2\). Outside \(d=1\) we may use \(\vartheta=2\) if \(432d\) is a rational cube, and \(\vartheta=1\) otherwise. The general \(\vartheta\le6\) applies also in the two fixed exceptional classes.

For \(s=1\), write the marks as \([n_i]P+T_i\) for an ambient generator modulo torsion if the ambient rank is one. When only the marked span has rank one, use a generator of its saturation. Either generator is nontorsion and has height at least \(\mu(d)\). There are \(q\) different nonzero absolute multipliers, so the largest is at least \(q\), and \(q^2\mu(d)\le B\).

For general marked rank \(s\), use the Euclidean norm from the Néron–Tate pairing. The \(2q\) representatives with both signs and the origin have separation at least \(\sqrt{\mu(d)}\) and norm at most \(\sqrt B\). Disjoint radius-\(\sqrt{\mu(d)}/2\) balls in the marked real span fit into the ball of radius \(\sqrt B+\sqrt{\mu(d)}/2\). Thus, with \(K_s(q)=((2q+1)^{1/s}-1)^2/4\), every grid satisfies
\[
  K_s(q)\mu(d)\le B,\qquad
  K_s(q)\big(c_b\log |d|-3\big)+\frac16\log G_*
                 \le 2\log Z+C_0 . \tag{3}
\]
The rank-one coefficient is exactly \(K_1(q)=q^2\). For example \(s=1\) and \(q\ge4\) give \(|d|\ll Z^{9/2}\) with the uniform Lang coefficient, or \(|d|\ll Z^{3/4}\) when \(c_b=1/6\). A conclusion using \(q\ge4\) requires the actual point count and the torsion restriction just described.

## Large class, bounded multipliers and the remaining scales

Fix \(\epsilon>0\). Suppose \(|d|\ge Z^\epsilon\), write \(L=\log Z\), and choose an integer \(m\ge1\) with \(m^2 c_b\epsilon>2\). In rank one, (1) and (2) give \(|n_i|<m\) for every mark as soon as
\[
        (m^2 c_b\epsilon-2)L>C_0+3m^2.
\]
Indeed \(|n_i|\ge m\) would force \(B\ge m^2\mu(d)>m^2(c_b\epsilon L-3)\). The same conclusion holds with the uniform \(c_b=1/36\); the bound on \(m\) is uniform as the twist varies. The exact height credit in (1) lowers this sufficient threshold. Independently of rank, \(u<216^{1/6}Z^{2-\epsilon/6}\) in this regime.

For \(s\le4\), the large-class regime also bounds a full set of additional relation coefficients. Let \(\Gamma\) be the rank-\(s\) lattice generated by any five marks after dropping the sixth using the exact parity relation. Choose \(s\) independent marks as columns. The covolume of \(\Gamma\) is at least \(\nu_s(\sqrt{\mu(d)}/2)^s\), with \(\nu_s\) the volume of the Euclidean unit ball. This follows by injecting the radius-\(\sqrt{\mu(d)}/2\) open ball into the flat torus of the lattice. Cramer's rule gives an integral dependence for each of the remaining \(5-s\) marks, with a nonzero common pivot determinant and all coefficient absolute values bounded by
\[
                 \nu_s^{-1}\big(2\sqrt{B/\mu(d)}\big)^s .
\]
Indeed the numerator determinants have Euclidean volumes at most \(B^{s/2}\) by Hadamard, and converting to integer determinants divides by the covolume. Multiplication by six lifts these relations through rational torsion. In the large-class regime \(B/\mu(d)\) is bounded by an explicit constant depending only on \(\epsilon\) for all sufficiently large \(Z\). This gives a finite union of proper closed relation loci on the physical chart, because generically the marked rank is five and no extra fixed relation holds. The bound also applies if the ambient rank is larger and the six marks span a smaller group. [Generic marked rank and parity](WholeSquareHeronTransversalIsogeny.md)

In rank one, after normalizing to \(E'_1\) and multiplying the marks by six, a fixed multiplier pattern gives the image of the explicit elliptic map \(P\mapsto([n_i]P)_i\) on the single fixed curve. Use the algebraic image of the root fourfold with its sextic normalization cover, over \(\overline{\mathbb Q}\), under the six normalized marks multiplied by six. To get finite twist classes for these patterns it suffices to show that each such elliptic curve has finite intersection with the closure of that image. On an irreducible elliptic curve it suffices to rule out containment. A finite list for the torsion-killed marks gives a finite list before multiplying, since \([6]\) has finite fibres. One original normalized mark \((x,y)\), with \(xy\ne0\), already reads the twist class, since \((x/y)^6=D(X_i/Y_i)^6\) for the unscaled coordinates \((X_i,Y_i)\). The fixed-twist packet theorem would then give qualitative finiteness on these strata. For \(2\le s\le4\) the bounded relations give subgroups of dimension at most \(s\), and their positive-dimensional intersections need further control. [Per-class finiteness](WholeSquareHeronFixedTwist.md) · [Twist classes and common orbit](WholeSquareHeronAbelOrbit.md)

When \(s=5\), the relation argument gives just the known parity equation. When \(1\le |d|< Z^\epsilon\), (3) places no uniform bound on the multiplier patterns unless the actual cancellation or the height gap is strengthened. One can split the latter case at any real \(u=Z^\beta\). The part \(u\le Z^\beta\) has \(|D|<Z^{\epsilon+6\beta}\). The part \(|D|\ge Z^\theta\) necessarily has \(u>Z^{(\theta-\epsilon)/6}\). A subpower class alone supplies no lower bound for \(u\). Bounded \(|d|\) gives the existing qualitative finiteness, and an absolute cutoff on the remaining cases is open.

## The limit of repulsion plus a real arc

The rank-one lattice, six distinct points, the bounded arc and exact parity are compatible with arbitrarily large heights at the level of marked points. Start with a nontorsion rational mark \(P\) strictly inside the physical arc of any one twist with such a mark. Even multiples of \(P\) are dense in the identity component of \(E'_d(\mathbb R)\), and odd multiples are dense in the component of \(P\). Pick a nonzero even \(m\) with \([m]P\) sufficiently close to the origin. For infinitely many odd \(n\), the two triples of multiples with indices
\[
                (n,n+m,n+5m),\qquad(n-m,n+3m,n+4m)
\]
are all in the arc, are distinct and have the same sum. Their heights are unbounded. This construction lives in a cyclic subgroup and uses the real inequalities on the marks. It makes no claim that the six points lift to simultaneous rational Heron packets or to a grid. The small inner products seen on control data are also separate from any universal lower bound on marked rank.

Lean verifies the raw height budget, the normalization and one-mark class read, the numerical height and multiplier implications, rank-one spacing, and the two torsion translation inequalities. The canonical height, Tamagawa, lattice and elliptic-locus arguments are written proofs or cited inputs as indicated. [Lean](../lean/WholeSquareHeronRankHeight.lean) · [Pinned audit](../evidence/WholeSquareHeronRankHeight.kernel.log)
