# Changing the rectangle in the minimum-complement section

Use the physical array
\[
 g=\begin{pmatrix}e&X&Y\\ U&sa&sb\\ V&sc&sd\end{pmatrix},
 \qquad Z=sd,
\]
of positive, distinct integer roots with strictly increasing rows and columns. The cubes form an additive array and the nine roots have gcd one. The bottom-right rectangle has fixed primitive shape \((a,b,c,d)\) and scale \(s\). This is the inversion of the transposition \((1\ 2)\) in zero-based sorted coordinates. Write
\[
 h=\gcd(s,X,Y),\quad j=\gcd(s,U,V),\quad
 H=s/h,\quad J=s/j,\quad q=\gcd(H,J),\quad N=eq\le B .
\]
The fixed-section identities give \(\gcd(h,j)=1\), \(s=hjq\), and \(e\le B\). Both \(X/s,Y/s\) have denominator \(H\) individually, since \(Y^3-X^3=(b^3-a^3)s^3\) implies \(\gcd(s,X)=\gcd(s,Y)=h\). The same holds for \(J\) on the other side. [Section identities](../lean/WholeSquareFixedSectionEffective.lean) · [Lean transfer lemmas](../lean/WholeSquareFixedSectionTransfer.lean)

## What changes in the other eight rectangles

The true missing cube gives \(X^3+U^3=(sa)^3+e^3\). Here \(X,U<sa\), so the nonzero integer cube steps from \(X\) and \(U\) to \(sa\) imply
\[
 (sa)^2<\min(X,U)^3 .
\]
All eight alternate complementary roots \(e'\) are at least \(\min(X,U)\). Their section parameters satisfy \(N'^3>(sa)^2\), because \(N'=e'q'\) with \(q'\ge1\). In particular any uniform upper bound for an alternate \(N'\) would already give a bound for \(s\).

There is also an upper comparison between \(N'\) and \(e'\), and an inverse comparison between the new primitive shape height \(M'\) and the old denominator.

- Change just the omitted column, keeping the two bottom rows. Let \(p,r\) be the coefficients in the retained original column, and write \(c_0=\gcd(p,r)\). The new scale is the gcd of \(U,V,sp,sr\), hence \(s'=\gcd(U,V,sc_0)\). It satisfies \(j\mid s'\mid jc_0\). For the second divisibility, \(s'\) divides each of \(sc_0,Uc_0,Vc_0\). Since an old corner of size at least \(sa\) is retained, \(aJ\le c_0M'\le dM'\). The two exterior roots in the newly omitted column are old scaled corners and are divisible by \(j\). Their joint gcd with \(s'\) is therefore at least \(j\). In the new expression \(s'=h'j'q'\), this implies \(q'\le c_0\). Thus \(e'\le N'\le c_0e'\).
- Change just the omitted row. Transposing the argument gives \(h\mid s'\mid hc_0\) for the corresponding retained original row gcd, \(aH\le c_0M'\le dM'\), and \(e'\le N'\le c_0e'\).
- Change both omitted indices. The rectangle contains \(e\) and an old corner of height at least \(sa\). Thus \(s'\mid e\), \(s\le BM'\), and \(e'\le N'\le B e'\).

These comparisons use the actual gcd scale of each retained rectangle. Applying the nonminimum estimate after a switch gives a bound in terms of the new, potentially growing \(N'\). Along a putative escape from every effective height cap, each of the eight new shape heights and section parameters must grow. A supplied uniform bound on any second shape height is enough for the explicit box below.

A related check applies when the proposed transfer is to a different matching score. The four transversals avoiding \(e\) have raw product \(T'\ge saXU\). The original inverted product is \(T=bc\,e\,s^2\), so
\[
 \left(\frac{T'}T\right)^3>
 \frac{a^7s}{b^3c^3e^3}
 \ge \frac{a^7s}{b^3c^3B^3}.
\]
This ratio is the same for the full and projective scores. Thus bounding any one of the four other nonidentity scores already bounds \(s\), since the original score is a positive integer in either normalization.

## An explicit box conditional on a second shape or one denominator

Let \(\mathcal T(D,B)\) be any certified positive-denominator bound for \(u^3-Dv^3=m^3\), with \(D>0\) a noncube, \(v>0\), and \(1\le m\le B\). Given \(\min(H,J)\le C\), set
\[
 S=C\max_{0\le D\le (aC)^3}\mathcal T(D,B).
\]
Then
\[
 s,H,J\le S,\qquad Z\le dS.
\]
Indeed if \(H\le C\), set \(X'=X/h\). The true complementary equation in physical roots is
\[
 U^3-\underbrace{\bigl((aH)^3-X'^3\bigr)}_{D}\,h^3=e^3.
\]
The coefficient is positive because \(0<X'<aH\), and is a noncube by Fermat at exponent three. It is at most \((aC)^3\). Thus \(h\le\mathcal T(D,B)\) and \(s=hH\le S\). The branch \(J\le C\) uses \(X^3-((aJ)^3-(U/j)^3)j^3=e^3\). Both denominators divide \(s\). The box enumerates all completions by taking \(s\le S\), \(e\le B\) and \(e<X<sa\), recovering \(U,Y,V\) by the three cube equations, and testing primitivity, order and the actual value of \(N\). The natural-valued \(\mathcal T\) from [Bugeaud–Győry, Theorem 3 and equation (3.3)](https://doi.org/10.4064/aa-74-3-273-292) in the polar module is
\[
 3^{,3^{108}\max(3,D)^9(3\max(3,B))}.
\]
It is nondecreasing in \(D\), so one may evaluate it at \((aC)^3\) in the displayed box. Lean takes its external bound as a hypothesis. [Explicit bound and assumptions](WholeSquarePolarCompletion.md) · [Both branches of the box in Lean](../lean/WholeSquareFixedSectionTransfer.lean)

The previous comparisons allow \(C=dM'\) whenever the change is on one axis. A change on both axes gives the direct box \(Z\le dBM'\). For a hypothetical unbounded sequence with fixed original shape and \(B\), both \(H\) and \(J\) must escape every fixed cap by the monic box. This assertion describes what an effective argument must exclude. The fixed-section finiteness argument gives finiteness, and the escape does not assert existence of any such sequence of genuine grids.

## Full versus projective score and primitive line height

Let \(G\) be the gcd of the eighteen opposite products, and put \(L=\operatorname{lcm}(a,b,c,d)\). The right two columns are divisible by \(h\) and the bottom two rows by \(j\). Every opposite product uses at least one entry from each strip, so \(hj\mid G\) by coprimality. Also \(G\mid Lhj\) by the corner-multiple and exterior-gcd lemmas, applied after reordering the same chart. Thus \(G=hj\gamma\), \(\gamma\mid L\). The exact full score for the transposition is
\[
 k_{(1\,2)}\gamma^2=bc\,Nq,qquad
 k_{(1\,2)}=T/G^2\le bc\,N^2 .
\]
The score required by polar completion is therefore available from bounded \(N\) and the original shape. In the other direction, the projective transversal budget gives a bound on \(N\) from a cap on \(K_{(1\,2)}=T/\gcd_\tau(T_\tau)\) and the fixed shape. These two divisions use different contents. [Content divisibility](../lean/WholeSquareCanonicalAbelianIntegral.lean) · [Projective budget](../lean/WholeSquareProjectiveTransversalBudget.lean) · [Full-score identity](../lean/WholeSquareFixedSectionTransfer.lean)

A cap \(V_0\) on the last primitive polar coordinate of **one physical line on either axis** now gives the cutoff in `height_of_any_polar_and_transversal` with \(K=bcB^2\). The Lean declaration `polar_cutoff_of_section` applies that theorem to the section input. The fixed rectangle provides two entries in each of four lines. To see the cost of the missing entry, a bottom row with coefficients \(p,r\) has line content \(t=\gcd(U,sp,sr)\) or \(\gcd(V,sp,sr)\). Since \(\gcd(s,U)=\gcd(s,V)=j\), one has \(j\mid t\mid j\gcd(p,r)\). Its primitive endpoint belongs to \([J,dJ]\). A right-hand column has endpoint in \([H,dH]\) by transposition. The other row and column have contents at most \(e\le B\); their primitive endpoints are both at least \(\min(X,U)/B>(sa)^{2/3}/B\). Thus in an escape all six primitive endpoints would grow, and \(z<3V^2\) would force every polar key to grow too. Applying the perimeter content estimate in the minimum chart leaves the factor \(s^2\) in \(T\) canceled by the \(s^2\) order of \(G^2\) at fixed \(q\). In the earlier perimeter estimate, the physical complementary root grew because it was strictly above the retained least corner. Here it is the bounded minimum. [Polar completion](../lean/WholeSquarePolarCompletion.lean) · [Perimeter estimate and its hypotheses](../lean/WholeSquareCentrePerimeter.lean)

## Two elliptic factors and prime support

The two affine elliptic points have lowest-term coordinate denominators \(H,J\). With the finite primes in \(S\) fixed, simultaneous \(S\)-integrality in those affine charts requires every prime dividing \(HJ\) to lie in \(S\). The section identity and \(\gcd(H,J)=q\mid N\) allow a pole on at most one factor at \(p\nmid N\). This is already encoded by the nonzero section value. At a simultaneous pole all three terms of the homogeneous section vanish modulo \(p\). Hence remembering the nine pairs of poles does not force either individual pole set into a fixed finite set. The earlier construction allows either single-factor pole at arbitrary depth at good primes, independently of any global rational lift. [Local section calculation](WholeSquareFixedSectionEffective.md#the-minimum-cell-and-the-arithmetic-still-needed)

A computably supplied prime support for either denominator suffices. For example, on the first factor, \((Y'/H)^3-(X'/H)^3=b^3-a^3\). Outside the chosen support and the primes of \(b^3-a^3\), each of the three Eisenstein linear factors is integral with unit product, hence a unit. The nonzero factors have a homogeneous linear relation with root-of-unity coefficients. Dividing by one gives an effective two-variable \(S\)-unit equation. Its ratio bound recovers \(X'/Y'\) from two independent linear forms and then both coordinates from their difference of cubes. The same argument applies to the second factor. A support list for each solution, without an effective uniform bound on that list, supplies no fixed \(S\)-integral problem.

For a supplied rectangle menu, the four other nonidentity permutations retain their existing effective boxes. The last becomes effective through any of the additional inputs above. An effective menu of original shapes under a bounded projective score is a separate global input. The existing Faltings argument provides a finite menu, with no explicit size or height range here. Current results leave both that global input and an effective bound on \(\min(H,J)\) in this fixed-shape minimum section open. [Fixed section](WholeSquareFixedSectionEffective.md) · [Projective finiteness](WholeSquareProjectiveTransversalFiniteness.md) · [Pinned kernel audit](../evidence/WholeSquareFixedSectionTransfer.kernel.log)
