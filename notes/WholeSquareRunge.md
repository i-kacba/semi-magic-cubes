# Runge bounds on the six primitive strips

Let \(G=(g_{ij})\) be a primitive integral additive cube grid with positive roots, increasing in both directions. Put \(Z=g_{22}\). Omit column \(j\), let \(d_j\) be the gcd of the six retained roots, and let \(X_j\) be their maximum divided by \(d_j\). Write \(N/M>1\) for the reduced ratio of the outer horizontal cube gap to the first horizontal gap. The following upper estimates hold for every such grid, with their transposes giving the other three strips.

* Every column omission satisfies \(Z^3\le N X_j^3\).
* If one of the four nonreal phase types below is absent at the primes of \(d_j\), then \(Z\le27 X_j^{10}\), independently of \(N\) and of the size and support of \(d_j\).
* Let \(D=d_0d_1d_2\), let \(S/R>1\) be the reduced vertical gap ratio, and let \(\delta\) be the gcd of the two vertical cube gaps divided by \(D^3\). Then \(\delta\) is a positive integer and
  \[
  4 Z^2<\delta S N^3,\qquad
  Z^6<(\delta S)^3 (N-M)^2 N^2 M^3.
  \]
  The second estimate uses the spacing of the actual integral roots in the largest column.

No numerical absolute bound follows from these estimates alone. The gcd factors \(d_j^3\) can be removed using the complementary **arithmetic** gap ratio. The residual factor \(\delta\) survives even when both rational ratios are fixed at all the finitely many places of the construction below. [One-strip height](../lean/WholeSquareRungeGrid.lean) · [Ratio and residual heights](../lean/WholeSquareRungeRatio.lean)

## Boundary on the whole grid and on one strip

The original affine grid of nine roots is the homogeneous cone over the fourfold \(V\subset\mathbf P^8\). Its projective completion has the single geometrically irreducible divisor \(V\) at infinity. Dividing all roots by the pivot \(g_{00}\) gives the boundary \(g_{00}=0\) on \(V\), again one geometric component. On its additive-value base \(\mathbf P^3\), the eight remaining linear forms are \(a_1,a_2,b_1,b_2,a_i+b_j\) for \(i,j=1,2\). Their distinct hyperplanes give independent cubic Kummer classes for the seven ratios to any one form, by taking orders along the seven numerator hyperplanes. The finite flat projective cubing map has an integral generic fiber over this boundary, so its support is irreducible. A divisor exceptional over a normal complete model cannot alone support a nonconstant rational function with no other poles. [Whole variety and its Kummer cover](translated_pencil.md)

For a set of \(r\) distinct cell divisors on the unmodified model, the maximum intersection multiplicity \(m\) is at least \(2r/3\). Setting two entire rows to zero and the remaining row to one gives three projective points, each selected cell appearing at two of them. For all nine the maximum is six, as follows also from the bipartite zero-block classification. When two or more cells are inverted, the place set of the primitive integral model includes the real place and a prime of at least one selected root, since the roots are distinct positive integers. Thus \(m|S|<r\) already fails on this chart. Levin's higher-dimensional theorem also requires positivity on the separate pole divisors and effective access to its geometric data. Its conclusions distinguish proper exceptional loci, finiteness off such a locus, and finiteness under ampleness. This computation concerns these cell divisors on this model. [Levin, Theorems 2–4](https://arxiv.org/abs/0805.1345) · [Intersection multiplicities](WholeSquareArrangementHeight.md)

For comparison, scaling a single integer cube gap \(H\) by \(\alpha^3=H\) gives the affine curve \(Y^3-X^3=1\). Positivity and Fermat's theorem at exponent three imply that \(H\) is a noncube. Over the real pure cubic field \(\mathbf Q(\alpha)\) the three poles give two orbits and the field already has two archimedean places. In extensions containing \(\zeta_3\) there are three poles and at least three archimedean places. The count alone gives no strict inequality here.

For a genuine six-root strip, use a retained column to form the two integral transverse cube gaps \(A,B\) after division by \(d=d_j\), with \(0<A<B\le X_j^3\). The three omitted roots \(x<y<z\) satisfy
\[
y^3-x^3=A d^3,\qquad z^3-x^3=B d^3 .
\]
Each is coprime to \(d\). At \(p\mid d\) their cubes are congruent, and divisibility of one root would give divisibility of every root in the grid. The two cubic equations with homogenizing variable \(w\) define a smooth \((3,3)\) complete intersection of genus ten in \(\mathbf P^3\). The Jacobian has full rank off \(w=0\) since \(A,B,B-A\ne0\). At \(w=0\) one has nine distinct simple poles
\[
[1:\zeta_3^i:\zeta_3^k:0]\quad (i,k\in\mathbf Z/3),
\]
forming five rational Galois orbits. Four describe the sole equal pair \(xy,xz,yz\), respectively, and the all-distinct case. At a prime of \(d\) these descriptions refer to equality **modulo \(p\)** among the three unit roots. A nonreal type requires \(p\equiv1\bmod3\). The real place can approach only the all-equal branch for positive roots. For fixed \(A,B\), ordinary Runge applies if \(1+\omega(d)<5\). Levin's theorem permits the primes to vary for a fixed curve. Its constants depend on the curve as \(A,B\) vary. [Levin, Theorem 2](https://arxiv.org/abs/0805.1345) · [Earlier three-split-prime line bound](../lean/RowThreeSplitLines.lean)

## Four explicit Runge functions

In affine coordinates divided by \(d\), each linear root difference has order \(+2\) at a pole where its two phases match, by the nonzero constant cube gap and the quadratic cofactor. At every other pole its order is \(-1\). Put
\[
g=\gcd(y-x,z-x),\quad m=(y-x)/g,\quad n=(z-x)/g,\quad
U={(y-x)(z-x)(z-y)}/{d^3}=e/c
\]
in lowest terms. Then \(0<m<n\), \(0<U<B\). The ratios \(n/m,m/n,n/(n-m)\) have poles exclusively at the \(xy,xz,yz\) orbit, respectively. The orders of \(U\) are \(+6\) at all-equal, zero at a single matched pair, and \(-3\) at all-distinct.

If one of these four respective types is absent, then \(m\mid A,\ n\mid B,\ n-m\mid B-A,\ c=1\), respectively. For example, at a prime of \(d\) which divides \(m\), absence of the sole \(xy\) type makes all roots equal. The two corresponding quadratic cofactors have equal valuation, zero at \(p\ne3\) and one at \(p=3\). Comparing the factorizations for \(A,B\), and using \(p\nmid n\), gives \(v_p(m)\le v_p(A)\). Outside the denominator this follows directly from factorization. The other repeated pairs follow by the same two-edge calculation. If a pair matches at every prime of \(d\), its raw difference supplies \(3v_p(d)\) except possibly one factor at \(3\), where all three differences are multiples of three. Thus \(d^3\) divides the product and \(c=1\). These arguments include primes of bad reduction. [Phase implications](../lean/WholeSquareRungePhases.lean)

For a uniform bound without an absent type, the quotient \(s=m/n\) satisfies a quadratic equation with integral leading coefficient \(B^2c^2+Bec+e^2\). Its other coefficients are \(-2ABc^2+2Aec-2Bec-e^2\) and \(A^2c^2-Aec+e^2\). Hence \(n\le3B^2c^2\). The coprime factors \(m,n,n-m\) divide \(Ad^3,Bd^3,(B-A)d^3\), respectively. For \(T=mn(n-m)\), write \(AB(B-A)d^3=Tk\). The identity \(c g^3 T=e d^3\) gives \(ke=cAB(B-A)g^3\), so \(c\mid k\). Positivity of the quadratic cofactors also gives \(An\le Bm\) and \((B-A)n\le3B(n-m)\). Combining the inequalities yields
\[
n^3c\le3B^3d^3,\qquad n^7\le27B^8d^6.
\]
For \(d>27B^8\) the reduced slope denominator is strictly smaller than \(d\). Iterating would require a map from that slope to a new complete grid of lower height. [Elimination](../lean/WholeSquareRunge.lean) · [Divisor budget](../lean/WholeSquareRungeHeight.lean)

To recover the original height, put \(x=kP,\ g=kQ\) with \(P,Q\) coprime and positive. Then \(k^3\mid B\), so \(k\le X_j\). Eliminating \(d\) gives \(aP^2+bPQ+fQ^2=0\) where \(a=3(Bm-An)>0,\ b=3(Bm^2-An^2),\ f=Bm^3-An^3\). Put \(W=P+Qn\). Since \(Q\mid a\) and \(an^2-bn+f\ge0\), shifting the quadratic gives \(W\le2an-b\le3Bn^2\). The original linear identity
\[
3eP=Q\big((Bc-e)m-(Ac+e)n\big)
\]
also gives \(Q\mid3e\) and \(W\le3Bcn\). Thus \(z=kW\le X_j W\) and \(d\le W\) since \(Bd^3<z^3\) and \(k^3\le B\). This yields an unconditional estimate in two measured parameters,
\[
Z\le3 X_j B n\min(n,c).
\]
An absent repeated-pair type gives \(n\le3B\). Absence of the all-distinct type gives \(c=1,\ n\le3B^2\). These are the two cases of \(Z\le27X_jB^3\le27X_j^{10}\). [Reconstruction](../lean/WholeSquareRungeHeight.lean) · [Grid entry points](../lean/WholeSquareRungeGrid.lean)

## What the complementary ratio removes

Set \(L_0=N-M,\ L_1=N,\ L_2=M\). For any omitted column,
\[
d_j^3\mid L_j .
\]
The two retained columns differ by the horizontal raw gcd times \(L_j\), and both roots are multiples of \(d_j\). A prime of \(d_j\) cannot divide the raw gcd because the retained roots vanish modulo the prime and the omitted roots are units. When \(j=2\), the bottom row gives \(MZ^3=N g_{21}^3-(N-M)g_{20}^3\le N(d_2X_2)^3\). For the other omissions, the maximum belongs to the retained strip. Both arguments yield \(Z^3\le NX_j^3\). In particular, bounded arithmetic ratio height plus one bounded primitive strip height suffices even if all four patterns are occupied. [Cube divisibility and ratio bound](../lean/WholeSquareRungeRatio.lean)

This gives an effective selection test directly from either reduced gap ratio. If the matching integer \(L_j\) has at most three distinct primes \(p\equiv1\bmod3\) with \(p^3\mid L_j\), that strip must miss a type. Failure on all six strips requires 24 distinct split primes, four contributing cubes to each of the six ratio coordinates on the two axes. The primes are distinct across axes by coprimality of all six strip contents. [Phase implications](../lean/WholeSquareRungePhases.lean) · [Strip coprimality](../lean/WholeSquareTwistMenuDescentStripHeight.lean)

The \(d_j\) are pairwise coprime. Divide the roots of column \(j\) by the product of the other two \(d_i\). All three columns now have the same normalized transverse gaps \(A_*,B_*\), obtained by dividing the two original gaps by \(D^3\), with respective private denominators \(d_j\). Dividing all three entries of a column by the same number preserves \(m/n\). This proves the simultaneous bound \(n_j^7\le27 B_*^8 L_j^2\). Write \(B_*=\delta S\) by dividing \(A_*,B_*\) by their gcd. Since the largest column has a positive integral normalized first and last root, their cube gap exceeds the square of its last root. Consequently \(Z^2<B_*(d_0d_1)^2 d_2^3\). Cubing and applying the three divisibilities gives the sharper estimate in the opening. The shorter one follows also from \(Z^2<B_*D^3\) and \(4M(N-M)\le N^2\). [Simultaneous normalization](../lean/WholeSquareRungeRatio.lean) · [Coprime strip contents](../lean/WholeSquareTwistMenuDescentStripHeight.lean)

## Simultaneous local obstruction and the remaining input

Choose 24 different primes \(p\equiv1\bmod3\), one for each pair of a strip and a nonreal type, with arbitrary positive depths \(e\). At its prime prescribe root \(p^e\) at the retained cells, and roots \(1,\rho^i,\rho^k\) at the omitted three in the chosen pattern. Here \(\rho\) has order three modulo \(p\) and cube one modulo any requested \(p^L\), with \(L>3e\). The local cube-value array is constant on the retained strip and on its complementary line. It is additive. Coordinatewise CRT gives a single integer root array satisfying the 24 prescribed phase patterns and every cube-additivity congruence to the prescribed precision. The kernel proves existence for arbitrary distinct split primes and arbitrary precisions. [Prime-power lift and CRT](../lean/WholeSquareRungeCRT.lean)

One may also prescribe the **exact** six contents of the integer representatives. Let \(d_j\) here denote, for any of the six strips, the product of the four prime powers assigned to it. For each cell fix the product \(b\) of the four \(d_j\) whose strips contain that cell. Choose its root as \(b u\). At the assigned primes the congruence conditions for \(u\) specify unit classes after cancelling the exact power of each prime in \(b\). Choose the nine \(u\)'s successively by CRT, prime to every assigned prime and to all previously chosen \(u\)'s. They can be as large and as strictly ordered as desired. Each assigned prime then has the prescribed valuation on its retained six, and every other strip contains an omitted unit. No unassigned prime divides two roots. Thus every normalized strip height can exceed a given bound while the complete array is primitive and satisfies the prescribed finite congruences.

There is also one **exact additive integer value array** with those local conditions. Use CRT on its five independent additive parameters. Requiring each value congruent to \(p^{3e}\) or 1 modulo \(p^L\), \(L>3e\), gives an open set of cubes in \(\mathbf Q_p\) by unit Hensel. The three unit roots can be taken in any prescribed branches. An open positive, distinct real shape can be attained up to projective scaling by choosing representatives of the parameter lattice. To fix both global rational gap ratios, keep one such array \(a\), choose a fresh \(q>3\), and replace each value by \(1+\lambda(a-1)\) with \(\lambda>0,\ \lambda\equiv1\) at the old moduli and \(q^k\mid\lambda\). This preserves both ratios exactly. Every new \(q\)-adic value is a cube unit, and \(q^k\) divides the raw gap gcd on each axis. None of the six local contents absorbs a \(q\)-factor. This isolates unbounded residual content at fixed ratios under the finite local tests. The rational cube-root condition at all nine cells remains a global condition in both constructions. [Checked dilation identities](../lean/WholeSquareRungeCRT.lean)

For this route it suffices to bound the minimum over the two orientations of \(\delta S N^3\) on actual complete rational grids. Alternatively, a bounded \(N X_j^3\) on a single strip, or a bounded \(X_j B^3\) on a strip with an absent phase, gives a concrete cap by the corresponding formula above. The local constructions rule out forcing an absent phase from primitivity and complementary coprimality alone. The Runge theorem, the geometric boundary calculations, Hensel's lemma and the refinement fixing the exact contents of integer representatives are used in the written analysis. All displayed arithmetic upper bounds and the finite prime-power construction are kernel checked. [Pinned declarations and axioms](../evidence/WholeSquareRunge_kernel.log)
