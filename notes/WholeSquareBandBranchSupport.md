# Branch support for every pair of directed rectangles

Let \(D(q)=(q+1)(2-q)/((q+4)(5-q))\), and use any two distinct rectangles with independent orientations. If \(u,v\) are their ratios of opposite root products, set \(\pi=(1-u^3)(1-v^3)\). The four branch levels of \(D\) are \(-4,-1,2,5\). A fixed prime set for the support of the cubic class means that all valuations outside that set are multiples of three.

There are two conclusions. First, every multiplicative relation modulo cubes among these \(D(\pi)\), possibly against a fixed constant, descends from the full generic root field to the eight-root field. Second, on a single positive eight-root specialization, every oriented pair can have a prime outside any prescribed finite set at which \(v_p(D(\pi))=\pm1\), with a local ninth cube at each of those primes. The all-pairs statement includes the forty oriented pairs whose two ratios are genuinely rational on the eight-root chart. These results concern generic relations and specializations with eight rational roots. The remaining selection problem concerns rational points on the ninth-root cover.

## The bands and their exact remaining equation

For columns \(x_i,y_i,z_i\), indexed by the three rows, set \(\alpha_i=y_i/x_i\), \(\beta_i=z_i/x_i\). A directed rectangle ratio in the first band is \(\alpha_i/\alpha_j\). Hence its three ratios have the form \(u,v,u/v\) after choosing directions. For the other two column pairs they are the analogous ratios from \(\beta_i\) and \(\beta_i/\alpha_i\). These identities are the multiplication of ratios on the torus. They use no additive equations.

Set \(d=y_i^3-x_i^3\), \(e=z_i^3-x_i^3\), which are constant in \(i\) on an additive table. Then
\[
  \beta_i^3=1+\frac e d(\alpha_i^3-1).
\]
With the missing cell at \((2,2)\), both known columns and the first two cells of the third column determine \(d,e\). The necessary and sufficient extraction for the final cell is that \(1+(e/d)(\alpha_2^3-1)\) be a rational cube. If its root is \(\beta_2\), the missing root is \(x_2\beta_2\). The cube-value ratios of all three bands and their pair parameters are already determined before this extraction. On the full root model the four anchored rectangle characters generate the nine above. Their multiplicative independence follows by taking orders at their respective interior cell hyperplanes, where just the corresponding anchored character has nonzero order among the four. The band identities express these characters on the same rank-four torus and do not supply a smaller constant multiplicative group of rational values. [Band equations and reconstruction in Lean](../lean/WholeSquareBandBranchSupport.lean) · [Anchored rectangle torus](WholeSquareRectangleTorus.md)

There is a natural elliptic curve in the complementary observations. Put \(A=\alpha_0^3-1\), \(B=\alpha_1^3-1\). The first two complementary roots satisfy the diagonal cubic
\[
 A\beta_1^3-B\beta_0^3+(B-A)=0 .
\]
Its rational point \((\beta_0,\beta_1)=(1,1)\) supplies an origin. This is a geometric \(j=0\) family. Over \(\mathbb Q\) its diagonal-cubic twist has coefficient product \(-AB(B-A)\), whose cube class is the class of \(x_1^3-x_0^3\). Indeed
\[
 AB(B-A)=\left(\frac{d}{x_0^2x_1^2}\right)^3(x_0^3-x_1^3).
\]
Thus identifying these diagonal cubics with a constant model over the algebraic closure does not bound the twist class over \(\mathbb Q\). The final root adds the third equation \(1+(e/d)(\alpha_2^3-1)=\beta_2^3\) to this observation. [Diagonal-cubic models and twists](WholeSquareNonneutral.md)

## Restriction along the ninth-root cover

Let \(F\) be the additive cube-value table and use \(F_{00}\ne0\) as projective normalization. Write \(N=F_{22}/F_{00}\). For a directed rectangle let \(A,W\) be the two opposite products of cube values, with \(u^3=A/W\). Its complement is represented by \((W-A,W)\). For two rectangles multiply these two homogeneous coordinates to obtain \((C,B)\), so \(\pi=C/B\), and
\[
 D(\pi)=\frac{(C+B)(2B-C)}{(C+4B)(5B-C)}.
\]
At the generic point of \(N=0\) all eight present cube values are nonzero. Every factor in this display is generically nonzero there, simultaneously for all pairs. A single certificate is the additive specialization
\[
 \begin{pmatrix}
 203&209&100\\
 204&210&101\\
 103&109&0
 \end{pmatrix}.
\]
It tests the four polynomial factors before division, so it covers the orientations in which \(B=0\) at the missing corner. Such a pole of \(\pi\) generally gives \(D(\pi)=1\) at the divisor. [Homogeneous identity and missing-corner certificate](../lean/WholeSquareBandBranchSupport.lean)

Over the algebraic closure, or over the Eisenstein field for the Kummer statement, let \(K_8\) be the field obtained by adjoining the present normalized roots. The eight-root cover is étale at each place over the indicated generic point, so \(\operatorname{ord}(N)=1\). Adjoining \(\sqrt[3]{N}\) gives a genuine cyclic cubic extension. The kernel of restriction on cube classes is generated by \([N]\): an element of the extension whose cube is in \(K_8\) is a Galois eigenvector, and each eigenline is generated by \(1,\sqrt[3]{N}\), or \(N^{2/3}\). Every product of the \(D(\pi)\) and a nonzero constant has order zero at the same place. If it is a power of \(N\) times a cube, the exponent of \(N\) is divisible by three. Thus the product is already a cube in \(K_8\). The conclusion applies to each of the band pairs and to arbitrary combinations across bands. It leaves the rational-point specialization of the covering condition as a distinct arithmetic constraint. [Ninth-root divisor and covering](WholeSquareNinthCornerCover.md) · [Valuation transfer in Lean](../lean/WholeSquareBandBranchSupport.lean)

The same conclusion holds over the rational function field itself. After adjoining the cube roots of unity the argument above applies, and an element of the original field that becomes a cube in a quadratic extension was already a cube. This follows by taking its norm, or by irreducibility of a cubic without a root.

## Simultaneous escape on a rational eight-root family

Use the polynomial ellipse \(F(n)\). Its eight present entries are integer cubes, the table is additive, positive and distinct for \(n\ge100\), and the missing value \(J(n)\) is a noncube when \(n\equiv-1\bmod31\). Index the nine rectangles by lexicographic row pair and column pair. There are \(36\) unordered pairs of different rectangles and four orientation choices for each. The module supplies a simple branch contact \((p,n_0,r,d_0)\) for each of the 144 choices. With \((C(n),B(n))\) its homogeneous coordinates and \(H(n)=C(n)-r B(n)\), the checked identities are
\[
 H(n_0)=0\bmod p,\qquad
 H(n_0+p)-H(n_0)=p\,d_0\bmod p^2,\qquad 0<d_0<p.
\]
The same certificate checks \(p>5\), \(r\in\{-4,-1,2,5\}\), and that all nine cube values are units. In particular \(B(n_0)\) and \(J(n_0)\) are units. All functions are integer polynomials in \(n\) by construction, so \(d_0\) is the derivative residue. [Underlying ellipse and global noncube progression](../lean/WholeSquarePivotDenominatorEscape.lean) · [All 144 contacts](../lean/WholeSquareBandBranchSupport.lean)

Hensel produces a simple algebraic root \(\xi\) of each \(H\), at which the nine cube values are nonzero and the other three branch factors are nonzero. Take a single finite Galois extension containing all these \(\xi\) and one cube root of each \(J(\xi)\). Infinitely many primes split completely in that field. This also follows from Schur's theorem applied to an integral primitive element: away from the finite index and ramification set, a linear factor of its minimal polynomial gives complete splitting in the Galois field. Outside finitely many more primes all the nonvanishing tests and the derivative stay valid.

For each pair choose a different completely split prime outside the prescribed set, the finite exclusions and \(31\). Specify \(n\equiv \xi+p\bmod p^2\) there using the corresponding local reading of \(\xi\). The chosen branch factor then has order one and every other branch factor is a unit. Thus \(v_p(D(\pi))=1\) at the two zero levels and \(-1\) at the two pole levels. The ninth entry has a simple cube root modulo \(p\) and hence a \(p\)-adic cube root. The Chinese remainder theorem realizes all the selected contacts on one integer \(n\), with \(n\equiv-1\bmod31\) and \(n\ge100\). The primes are distinct choices, but a prime chosen for one pair may also affect other pairs. Independence of all 144 classes is unnecessary for the simultaneous escape conclusion.

Exactly five rectangles avoid the missing corner. The ten unordered pairs of these rectangles give forty genuinely rational oriented readings. At any remaining pair the formulas use rational cube-value ratios \(u^3,v^3\); the oriented root ratios themselves are available over the cubic completion field. In particular this rules out a fixed prime support on the observed pairs of every rational eight-root table, and on all candidate pairs if the ninth cube equation is enforced only on values or at the primes used by the support test. [Observed-pair count and contact audit](../lean/WholeSquareBandBranchSupport.lean)

The same specialization can also certify descent of relations after the actual cubic completion. At \(n=40\), the missing value vanishes modulo \(71\) with derivative \(7\), all eight present values are units, and all 144 four-factor tests for \(D(\pi)\) are units. Hensel gives a simple algebraic root \(\eta\) of \(J\) with these nonvanishings. Include \(\eta\) in the same splitting field and choose one additional split prime \(q\) outside the prescribed set and the previous witnesses. Add \(n\equiv\eta+q\bmod q^2\) to the CRT. Then \(v_q(J(n))=1\) and \(v_q(D(\pi))=0\) for every pair. Since \(F_{00}\) is a unit at \(q\), the same order-one condition holds for the normalized missing value.

On this rational eight-root table \(J(n)\) is a noncube, and adjoining its real cube root gives an exact positive nine-root completion over a degree-three number field. No product of the \(D(\pi)\), possibly against a constant supported on the prescribed primes, becomes a cube in the completion field unless it was a rational cube. Apply the same restriction-kernel argument after adjoining the cube roots of unity and use the order at \(q\). The quadratic cyclotomic extension is unramified at \(q>3\), so this order still distinguishes \(J(n)\). At the other witnessing primes the completion has a degree-one \(p\)-adic place, and the orders of the chosen \(D(\pi)\) are still \(\pm1\) there. [Simple ninth contact and unit certificate](../lean/WholeSquareBandBranchSupport.lean)

## Exact ninth roots on the ellipse

The missing sextic \(J(n)\) has squarefree binary reduction modulo \(5\). Modulo \(5\) put \(S=n^2+2n\) and \(R=3n^2+3n+1\). Then \(J=2S^3-R^3\). The binary quadratics \(S,R\) have no shared zero, even at infinity. Over the algebraic closure, split the reduction of \(J\) into the three factors \(R-\lambda S\) with \(\lambda^3=2\). Their quadratic discriminants \(4\lambda^2-8\lambda-3\) are nonzero. Indeed \(\lambda=3\) gives \(9\ne0\) in characteristic five, while each other root satisfies \(\lambda^2+3\lambda+4=0\) and the discriminant differs from four times this expression by \(1\) modulo five. The factor at \(\lambda=3\) has one simple root at infinity. Thus the degree-six polynomial in characteristic zero has six simple roots. The smooth projective curve \(z^3=J(n)\) is a cyclic cubic cover branched precisely at those six finite places. Infinity is unramified because the degree is six. Riemann–Hurwitz gives genus four, so Faltings gives only finitely many exact rational completions on this one ellipse. This conclusion concerns a single polynomial family. A uniform arithmetic restriction on the rational ninth-root locus of the full varying band family remains open. [Mod-five identities in Lean](../lean/WholeSquareBandBranchSupport.lean)

The algebraic and finite computational claims are checked in Lean. The generic valuation construction, Hensel, the completely split primes, the simultaneous Chinese remainder argument, and the genus-four finiteness argument are written inputs. [Lean](../lean/WholeSquareBandBranchSupport.lean) · [Pinned audit](../evidence/WholeSquareBandBranchSupport.kernel.log)
