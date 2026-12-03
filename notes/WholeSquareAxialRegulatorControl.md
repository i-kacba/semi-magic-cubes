# Can the six gap regulators force a height saving?

For a sorted positive grid write \(D\) for any of the six gaps and \(Z\) for the largest root. The marked regulator of a gap is the determinant of the canonical Gram matrix of its three points on \(y^3-x^3=D\). On the largest-gap branch with independent marks, an order saving would have to use arithmetic of the common rational cubic character **within** a packet. The additive geometry, the real positions of all nine roots, and even cube-free gaps with the tight numerical height band together permit all six regulators to attain their Hadamard bounds exactly. The example below uses one parameter and gives all nine roots locally at any prescribed finite set of primes. Its roots are globally algebraic. [Physical gap marks](axial_marked_rank.md) · [Earlier algebraic product control](WholeSquareFullEllipticProduct.md)

## Scaling and the comparison to make

Write \(D=d m^3\) with \(d>0\) cube-free. The rational identification to the cube-free twist scales both endpoints by \(1/m\). The marked regulator is preserved by this isomorphism. The scaled endpoints may have denominators, and their being algebraic integers in some extension also does not give the rational integrality required by Fujita–Nara, Theorem 1.5. Proposition 2.15 gives a lower bound \(\frac19\log d-O(1)\) for a nontorsion rational point in the usual degree-one canonical-height normalization. It includes rational points with denominators. For a positive integral pair on the raw twist the fixed Fermat embedding
\[
  P(x,y)=[x:\sqrt[3]{D}:y],\qquad E:X^3+Y^3=Z_0^3
\]
gives
\[
  \hat h(P)=\frac13\log\frac{y}{\gcd(x,y)}+O_E(1).
\]
Indeed the cubed projective point is \([x^3:D:y^3]\), whose content is \(\gcd(x,y)^3\). A flex is the origin and a plane section has degree three. This argument uses the unscaled raw integral pair, so it remains valid after passing to \(d\) even if \(m\) was not a divisor of both endpoints. [Fujita–Nara, Theorem 1.5 and Propositions 2.6 and 2.15](https://doi.org/10.4064/aa168-1-1) · [Canonical height on the fixed model](WholeSquarePairSecantGram.md#two-real-secants-and-the-signed-height-ledger)

For an independent triple let \(\rho_{ij}=\langle P_i,P_j\rangle/\sqrt{\hat h(P_i)\hat h(P_j)}\). Its regulator divided by the product of its diagonal heights is
\[
  1-u^2-v^2-w^2+2uvw
  =(1-u^2)(1-v^2)-(w-uv)^2,
  \qquad (u,v,w)=(\rho_{01},\rho_{02},\rho_{12}).
\]
Since these are correlations, a uniform factor saving follows from any uniform positive lower bound on \(\max_{i<j}|\rho_{ij}|\). Conversely if all three absolute correlations are at most \(\eta\), the displayed ratio is at least \(1-3\eta^2-2\eta^3\). In the tight window, with all three diagonal heights comparable to \(\log Z\), a factor saving requires a signed pairing of order \(\log Z\). For the exact rational grid this is the size of
\[
  3\log(N_+/N_-)-\log(C_+/C_-)
\]
for at least one pair, using the secant numerators and cancellations in the signed ledger. An \(o((\log Z)^3)\) regulator is a stronger target, requiring approximate singularity of the normalized Gram matrix. The parallelogram law shows the sum of the two heights and leaves their difference in this test. [Exact signed pairings](WholeSquarePairSecantGram.md#two-real-secants-and-the-signed-height-ledger)

## One additive family with exact cube-free gaps

Fix a finite set \(S\) of rational primes containing \(2,3\). Put \(M=\prod_{p\in S}p^3\) and \(B=9\prod_{p\in S,\ p\ne3}p\). With indices starting at zero, set
\[
 r=(0,17,47),\qquad c=(0,137,383),\qquad
 L_{ij}(n)=1+B(i+j)+M(G+r_i+c_j)n.
\]
Use the positive real cube root of each \(L_{ij}\), with \(G>0\) a fixed integer. For large \(n\) the nine values are positive, distinct and additive on both axes. Both axes are increasing. Every gap is the same at each of its three occurrences. Its linear polynomial has intercept \(B\) for an adjacent pair or \(2B\) for an outer pair. Its slope is \(M\) times the corresponding difference of \(r\) or \(c\), so the horizontal outer gap is largest and
\[
 \log D_i=\log n+O(1)\quad(1\le i\le6),\qquad \log Z=\tfrac13\log n+O(1).
\]
The real ratios of these nine roots to the first one converge to \(\bigl(1+(r_i+c_j)/G\bigr)^{1/3}\). They can lie in an arbitrarily small neighborhood of the constant grid by choosing \(G\) large. The constants in the heights may depend on the chosen real shape and \(S\), and are independent of \(n\).

The six gap polynomials have distinct zeros. The nine cell slopes are distinct. For equal intercepts the slope difference gives a nonzero determinant. With unequal intercepts the determinant is linear with nonzero coefficient in \(G\), so finitely many exclusions suffice. A cell and a gap polynomial likewise have a nonzero determinant outside finitely many \(G\), since the gap's intercept is nonzero and its slope does not depend on \(G\). Thus the fifteen linear polynomials have distinct simple zeros. More generally the same construction can approximate any prescribed strict positive additive real shape up to scale. Choose the five leading coefficients of the pivot and the four offsets in the open cone of that shape, avoiding the finite determinant hyperplanes and keeping the order of the gaps. A rational choice rescaled to integral coefficients has the required property. [Additivity and gap tests](../lean/WholeSquareAxialRegulatorControl.lean)

For every \(p\in S\) all nine \(L_{ij}\) are unit cubes in \(\mathbb Q_p\). At \(p=3\) they are \(1\) modulo \(9\). At the other primes they are \(1\) modulo \(p\), so ordinary Hensel applies. The gap residues are \(B\) or \(2B\) modulo \(p^3\), neither zero. To each of the fifteen linear polynomials assign its own prime outside \(S\) and the finite set of slope and determinant primes. In that prime's modulus \(p^2\), prescribe the root modulo \(p\) and avoid its unique lift to a root modulo \(p^2\). The chosen polynomial has valuation one and all the others are units there. The Chinese remainder theorem combines all these prescriptions into one arithmetic progression \(n=n_0+Qk\).

There are arbitrarily large parameters on this **same progression** for which every gap is cube-free. For a prime outside \(S\) and the fifteen prescribed primes, the gap intercept before restriction to the progression is a unit. Thus a gap polynomial either has no zero modulo \(p^3\) or has exactly one such residue. Restricting to the progression preserves this bound since \(p\nmid Q\). Among \(1\le k\le T\), each such prime forbids at most \(6(T/p^3+1)\) terms. The gaps are positive and \(O(T)\) there after skipping a fixed initial interval, so only \(p=O(T^{1/3})\) enter. All remaining primes are at least five and
\[
 \sum_{p\ge5}\frac{6}{p^3}\le
 6\sum_{j\ge5}\left(\frac1{5(j-1)}-\frac1{5j}\right)=\frac3{10}.
\]
Thus at least \(\frac7{10}T-O(T^{1/3})\) terms survive. This elementary sieve has no conjectural power-free-values input. [Residue uniqueness and telescoping estimate](../lean/WholeSquareAxialRegulatorControl.lean)

## All six regulators at their diagonal products

Let \(\rho_e=\sqrt[3]{L_e(n)}\) for each cell and \(\delta_s=\sqrt[3]{D_s(n)}\) for each gap. At every selected specialization the fifteen prescribed valuations give independence of all fifteen values over \(\mathbb Q(\zeta_3)^\times/\mathbb Q(\zeta_3)^{\times3}\). The primes used are different from three, so their valuations at places of \(\mathbb Q(\zeta_3)\) remain one. There is therefore a Galois automorphism rotating each radical by \(\zeta_3\) and fixing all the other radicals.

The eighteen marks are \([\rho_e:\delta_s:\rho_f]\) with incident endpoints \(e,f\) and their gap \(s\). Each has the sum of its three radical characters on its invariant differential. A diagonal phase automorphism is multiplication by its CM unit followed by translation by a flex, so the same character acts on the mark modulo torsion. The character supports are distinct three-element sets. For any two different marks there is a radical which rotates the first mark and fixes the second. Averaging the canonical pairing over its order-three action gives zero, by \(1+\zeta_3+\zeta_3^2=0\). This is an exact vanishing at each specialization, including for two marks of the same gap. [Phase action on the fixed Fermat curve](WholeSquareFullEllipticProduct.md#character-spaces-on-a-rational-grid) · [Private coordinate for all 18 marks](../lean/WholeSquareAxialRegulatorControl.lean)

For each of the eighteen marks the cubed projective coordinates are \([L_e:D_s:L_f]\). Their common divisor divides the nonzero fixed determinant of the first two linear polynomials. Thus this rational projective point has height \(\log n+O(1)\). Taking the cube root and passing from the plane height to the degree-one canonical height gives
\[
 \hat h(P)=\tfrac19\log n+O(1)=\tfrac19\log D_s+O(1).
\]
The same fixed-determinant argument on any two cell forms gives projective height \(\tfrac13\log n+O(1)\) for the full nine-root vector. Thus the growth holds in a scale-invariant height.
The eighteen-by-eighteen Gram matrix is exactly diagonal and has positive entries for large \(n\). Every individual packet has rank three, no signed three-point relation, and
\[
 \operatorname{Reg}(P_0,P_1,P_2)=\prod_j\hat h(P_j)
      =\tfrac1{729}(\log n)^3+O((\log n)^2).
\]
Every nonzero integral combination within a packet has height at least the smallest diagonal height. The construction thus has the numerical short-vector floor on all six marked lattices at once, with all diagonal heights in the same asymptotically tight band. Ordering and compatibility of the real coordinates, cube-free gap sizes, or any finite list of local cube-existence tests do not force a regulator saving on this model.

On a genuine rational grid the three marks of a gap all carry **one** character, since its endpoints are rational. Here their characters are separated by the endpoint radicals. This is the arithmetic condition that the algebraic and finite-place control leaves out. The control does not disprove a regulator bound using that common character and rational endpoints. A uniform estimate on the signed cancellation quotient in the physical equal-character packets, or another use of the rationality of the nine shared endpoints, remains necessary to close the largest-gap branch.

## An eight-root check with a genuinely rational largest triple

The archive seed with horizontal gaps \(5,246,397\) and \(341,326,720\) has outer rows \((59,176,699)\) and \((762,765,922)\). Insert the middle row with first roots \(25002/247,45579/247\), found from the difference of the two known points on the first horizontal gap. The common offsets determine the last middle value as \(5159157209838568/247^3\). It has a positive real cube root and its numerator is a noncube modulo \(31\). The cube-value array is positive, strictly ordered on each axis, and has nine distinct entries. Its largest gap is \(442245349=7\cdot13\cdot19\cdot31\cdot37\cdot223\). The three marks on this square-free twist are literally integral on its cube-free model, even though clearing the middle row's denominators scales the raw gap by \(247^3\). The reflected secant polynomial on the three marks equals \(283686\). Fujita–Nara and the ordered chord criterion therefore give actual rank three for this **rational** packet. This checks compatibility with eight rational endpoints and the exact six gap equations. The unbounded narrow-band construction above has a different scope. [Source seeds](../evidence/seeds-20000.txt) · [Rank-three criterion](WholeSquareAxialSecantLattice.md#integral-points-on-the-cube-free-model) · [Exact certificate](../lean/WholeSquareAxialRegulatorControl.lean)

Lean checks the additive and gap identities, the finite slope and character tests, the bounded-content and residue arithmetic, the telescoping estimate, the diagonal regulator and correlation identities, and the arithmetic of the eight-root example including the noncube. The sieve count on an interval, the Kummer and CM interpretation and the canonical-height comparison are written arguments. [Lean](../lean/WholeSquareAxialRegulatorControl.lean) · [Pinned audit](../evidence/WholeSquareAxialRegulatorControl.kernel.log)
