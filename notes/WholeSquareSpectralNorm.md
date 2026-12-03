# A common spectral norm for the six transversal products

The Cayley product extends to every chart off the tie. A single square class determines its quadratic algebra, and the three corresponding elements have product one. The cubic coordinates also involve a moving rational coefficient. A finite list of exact norm parameters gives qualitative finiteness of primitive grids. A finite list of the common quadratic classes gives finiteness with the denominator conditions below. Sufficiency of that class alone remains open.

## The shifted characteristic branches

Choose any pivot score \(k\), let \(u,v\) be the other two scores of its parity and \(p,q,r\) the opposite scores. Scores here are the primitive projective transversal products. Use

\[
 A=k^3,\quad B=u^3,\quad C=v^3,\quad X_s=s^3\ (s=p,q,r),\quad
 P(T)=(T-A)(T-B)(T-C),\quad Q(T)=\prod_s(T-X_s).
\]

The two triples have the same sum and product of cubes. With the signed \(I=e_2(A,B,C)-e_2(X_p,X_q,X_r)\) we have \(Q=P-IT\). On an eligible grid \(I\ne0\) by the axial Vandermonde identity. Between opposite parities the scores are disjoint by strict sorting. Switching pivot parity negates \(I\), so all formulas below use signed parameters. The only tie excluded is \(u=v\), except where the resulting norm formula extends through it. [Six-score equations and signed invariant](WholeSquareScoreDoubleBranch.md#minimum-over-all-markings-and-canonical-height) · [Lean characteristic identity](../lean/WholeSquareSpectralNorm.lean)

Put \(d=B-C\), \(L=d^2+4I\) and

\[
 W_\pm=\frac{B+C\pm\sqrt L}{2}.
\]

These are the two roots of \((T-B)(T-C)-I=0\). The exact evaluation

\[
 Q(T)=(T-A)\big[(T-B)(T-C)-I\big]-IA
\]

gives \(Q(W_+)=Q(W_-)=-IA\). In particular the shifted branches avoid every \(X_s\). For \(L\ne0\), work in the quadratic algebra \(K=\mathbb Q[\sqrt L]\), interpreted as \(\mathbb Q\times\mathbb Q\) with swapped factors if \(L\) is a square. Set

\[
 T_s=\frac{X_s-W_+}{X_s-W_-},\qquad
 \theta=\frac{B-W_+}{B-W_-},\qquad \nu=\frac{I}{L}.
\]

Conjugation inverts each \(T_s\) and \(\theta\), the ratio of the two evaluations gives \(\prod_s T_s=1\), and the ratio at \(C\) equals \(\theta^{-1}\). The trace equations are

\[
 (s/k)^3=1+\nu\,(T_s+T_s^{-1}-2),\qquad
 \theta+\theta^{-1}-2=-1/\nu.
\]

Indeed \(T_s+T_s^{-1}-2=L/[(X_s-W_+)(X_s-W_-)]\), and the denominator equals \(IA/(X_s-A)\). At \(B\) the corresponding denominator is \(-I\). Thus a finite menu of \([L]_2\) puts all the norm elements in finitely many fixed quadratic algebras. The trace scale \(\nu\) still varies. On the tie \(L=4I\) and \(\nu=1/4\), recovering the original trace relation (T_s+T_s^{-1}=4(s/k)^3-2\). [Tie construction](../lean/WholeSquareTieTorus.lean) · [Shifted evaluation, product and trace in Lean](../lean/WholeSquareSpectralNorm.lean)

For a chosen square twist \(I=D e^2\), use \(x_s=k/s\), \(y_s=e/(X_s-C)\), \(\tau=d/e\). The branch equation is \(D y_s^2=(1-x_s^3)(1-\tau y_s)\). The evaluations at \(B,C\) give \(\prod_s(1-\tau y_s)=B/C\) and \(D\prod_s y_s=e/C\). Subtraction and division by nonzero \(\tau\) yield the deformed Cayley equation

\[
 \sum_s y_s-\tau\sum_{s<t} y_s y_t+(D+\tau^2)\prod_s y_s=0.
\]

At \(\tau=0\) this is the already proved tie relation, with the same signed ordinates. More directly, let \(\alpha,\beta\) have sum \(-\tau\) and product \(-D\). The deformed relation is the difference of \(\prod_s(1+\alpha y_s)\) and \(\prod_s(1+\beta y_s)\), divided by \(\alpha-\beta\). The two products have nonzero factors, since \((1+\alpha y_s)(1+\beta y_s)=x_s^3(1-\tau y_s)\). This gives the shifted norm relation using the same quadratic algebra, because \(\tau^2+4D=L/e^2\). [Deformed identity in Lean](../lean/WholeSquareSpectralNorm.lean)

## Independent parameters and a fixed spectral curve

The original branch evaluations give \(\prod_s(X_s-B)=IB\) and \(\prod_s(X_s-C)=IC\). Thus the rational factors \((v/u)(X_s-B)/(X_s-C)\) also have product one. They tend to one at the tie. The shifted factors above specialize to the nontrivial Cayley elements. For the individual defects there is the exact identity

\[
 J:=\prod_s(1-(k/s)^3)=\frac{I}{BC}
   =\frac{\rho(\ell^3-1)^2}{4\ell^3},\qquad
 \ell=u/v,\quad \rho=4I/d^2.
\]

All six pivot choices give the same cubic class of \(J\), namely \([I]_3\), since \(BC=(uv)^3\) and negation is a cube. The value of \(J\) still varies at fixed \(\rho\) with moving \(\ell\). The product-one relations and equality of the shifted characteristic values hold without fixing any of these parameters. [Product and class identities](../lean/WholeSquareSpectralNorm.lean)

The derivatives at the two original branches give

\[
 Q'(B)+Q'(C)=d^2-2I,\qquad Q'(B)-Q'(C)=d(B+C-2A),
 \qquad \sum_s\frac1{X_s-B}=\frac{Q'(B)}{IB}.
\]

The last formula also holds with \(C\) in place of \(B\). Thus the normalized sum of derivatives gives \(1-\rho/2\), the normalized difference gives \(-(2A-B-C)/d\), and the sum-to-difference ratio of \(Q(B),Q(C)\) gives \((B+C)/d\). These three scalars reconstruct the three coefficients \((A,B,C)/d\) and \(I/d^2\) with their fixed difference \((B-C)/d=1\). They are generically independent. Over the algebraic closure, after setting \(C=1\), one may choose \(A,B,I\) freely in an open set. Solve \(Q\) for the other three cubed scores and choose cube-root phases to match the parity product. These data fill the known three-dimensional projective product image of the additive grid. A fixed quadratic class permits an algebraic power cover in one parameter and leaves its value variable. [Derivative calculation](../lean/WholeSquareSpectralNorm.lean) · [Projective product image](WholeSquareIdentityBoundary.md#the-ordered-region-at-infinity)

Off the tie put \(z_s=(2X_s-B-C)/d\). The spectral equation and its hyperelliptic form are

\[
 (1-x_s^3)(z_s^2-1)=\rho,\qquad
 Y_s^2=(1-x_s^3)(1+\rho-x_s^3),\quad Y_s=(1-x_s^3)z_s.
\]

For \(\rho\ne0,-1\) the two cubic factors give six distinct branch points and the smooth completion has genus two. The value zero is excluded by \(I\ne0\). At \(\rho=-1\) the first form gives \(x_s>1\) and \((1/x_s)^3+(1/z_s)^2=1\). This is excluded by the known rational points on \(Y^2=X^3+1\), which admit no \(X\in(-1,0)\). Thus \(L\ne0\) on all eligible off-tie charts. A supplied finite list of \(\rho\)'s gives finite sets of \(x_s\) by Faltings. Two of their physical rectangle ratios suffice for primitive finiteness. Over the algebraic closure the geometry is nonconstant: the branch sets are \(\mu_3\) and \((1+\rho)^{1/3}\mu_3\). The cross ratio of the three fixed roots of unity and the fourth point from the second triple varies, while a fixed geometric genus-two curve admits only finitely many cross ratios of four branch points. [Rank-zero input](multiplicative_normalization.md) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Finite spectral menu in Lean](../lean/WholeSquareSpectralNorm.lean)

There is also a square-class obstruction to identifying the three defects with a common elliptic twist off the tie. On the generic additive value table \(F_{ij}=t+a_i+b_j\), the defect for an opposite score is, up to sign, its corresponding mixed gap times the shared cell value divided by the product of the three cell values on that opposite score. At a row-gap divisor exactly the defect at the matching row has valuation one. The class of \(I\) has valuation one at each of these three divisors, since its physical scale factor is a sixth power. If a product of the three defects times a power of \(I\) is a square, the three exponents must all agree with the exponent of \(I\) modulo two. At a cell divisor outside the pivot, exactly one defect has an odd pole, and \(I\) is a unit. Its exponent must therefore vanish as well. This works over algebraically closed constants and remains true over the nine-root field, whose degree is a power of three and cannot kill a quadratic class. The same row-gap divisors have \(L\) a unit: at a generic collision of two rows, the two nonpivot same-parity scores still differ because they use different columns on the remaining row. Thus adjoining \(\sqrt L\) alone also leaves the three defect classes independent. Even a fixed fourth-power class of \(\rho\) gives only the quadratic subextension from \([I]_2\), so it cannot make the three defects squares over the generic field. The geometric statement leaves open what their classes do on the rational points of a fixed arithmetic slice. [Parity calculation](../lean/WholeSquareSpectralNorm.lean) · [Odd radical grid field](WholeSquareShiftDisk.md)

## One square class with explicit denominator conditions

The shifted norm model gives a single-class criterion. Supply a finite square-class menu for \(L\), and a finite set of rational primes \(S\). In a chart suppose \(\theta\) and the two elements \(T_s\) for two distinct marked opposite positions are \(S\)-units in the associated quadratic algebra, and the two ratios \(s/k\) are \(S\)-integers. The marked positions and chart can vary. The norm-one \(S\)-unit group of each fixed quadratic algebra is finitely generated. For norm-one units \(t,h\) with \(t,th^2\ne1\) we have

\[
 \frac{th^2+(th^2)^{-1}-2}{t+t^{-1}-2}
 =\left(\frac{th^2-1}{h(t-1)}\right)^2.
\]

The indicated square root is fixed by conjugation because inverting both \(t,h\) leaves it unchanged. Thus the rational class of the trace defect is constant in each square coset of the norm-one group among the nonidentity elements. The split quadratic algebra gives the same formula in its rational scalar coordinate. There are finitely many such cosets. Since \(\nu=-1/(\theta+\theta^{-1}-2)\), the two quantities \((s/k)^3-1\) are in finitely many rational square classes. On each fixed curve \(X^3-DY^2=1\), \(S\)-integrality of \(X=s/k\) implies that of \(Y\) after enlarging \(S\) by the primes of the fixed representatives \(D\). The curve is genus one, so Siegel gives a finite list on each. Two marked ratios give primitive finiteness as above. [Conjugation and trace-square identity in Lean](../lean/WholeSquareSpectralNorm.lean) · [Siegel on fixed rings](https://arxiv.org/html/0805.1345#S1)

For primitive integral scores each \(W_\pm\) is integral, being a root of a monic integral quadratic. The ideals of the denominators of \(T_s\) and \(\theta\) outside \(S\) are measured by the negative differences of the two branch valuations. At nonsplit primes the two valuations agree by conjugation. At split primes that agreement is the exact unit condition. The product of the two branch differences at \(X_s\) is \(IA/(X_s-A)\), an integer dividing \(IA\). At \(B\) it is \(-I\). If \(s/k\) is integral at a prime, then \(v_p(X_s-A)\ge v_p(A)\), so the branch product there has valuation at most \(v_p(I)\). Hence primes supporting \(I\) together with the denominator primes of the chosen ratios provide one sufficient support set if it can be bounded. The exact denominator of \(s/k\) is \(k/\gcd(k,s)\). A square-class menu alone supplies no bound on these split differences.

An alternative uses one square-class menu for \(I=D e^2\). At two marked opposite positions suppose all three rationals \(k/s,(X_s-B)/e,(X_s-C)/e\) are \(S\)-integral. Their exact denominators are \(s/\gcd(k,s), |e|/\gcd(e,X_s-B), |e|/\gcd(e,X_s-C)\), respectively. The product of the last two rationals with \(1-(k/s)^3\) equals \(D\). Outside the primes of \(D\) all three factors are units under these conditions. Over \(\mathbb Q(\zeta_3)\), the three factors \(1-\zeta_3^j k/s\) are integral outside \(S\) with unit product, so each is a unit. Their fixed homogeneous linear relation gives a two-variable unit equation after division by one factor, which bounds the ratios to a finite set. This criterion uses \([I]_2=[\rho]_2\) and does not assume either individual defect shares that class. [Exact twisted product in Lean](../lean/WholeSquareSpectralNorm.lean) · [Unit equation](https://arxiv.org/abs/math/0409604)

A finite fourth-power-class menu for \(\rho\) reduces this to support at a single opposite position. Take \(\rho=\lambda/t^4\) with \(\lambda\) in the menu and put \(Y=z_s t^2\). Require \(x_s,t,Y\) to be \(S\)-integral for that position. Then

\[
 (1-x_s^3)(Y^2-t^4)=\lambda.
\]

Fixing the support of \(\lambda\) gives a finite list for \(x_s\) by the same three linear factors. Given such an \(x_s\), the curve \(Y^2=t^4+\lambda/(1-x_s^3)\) has a squarefree quartic and genus one. Siegel on the same ring gives finitely many \(t\), hence finitely many exact \(\rho\). Away from \(2\) and the primes of \(\lambda\), the denominator conditions for \(t,Y\) are respectively \(2v_p(d)\ge v_p(I)\) and \(2v_p(2X_s-B-C)\ge v_p(I)\), by taking valuations in the definitions. The second is automatic if \(Y=0\). This trades the second marked position for a stronger class hypothesis. [Scaled model in Lean](../lean/WholeSquareSpectralNorm.lean)

## Explicit recovery of the score and physical scales

With two distinct spectral points, put \(u_i=x_i^{-3}=X_i/A\). Then

\[
 d/A=2(u_i-u_j)/(z_i-z_j),\qquad (B+C)/A=2u_i-(d/A)z_i.
\]

This determines the two positive branch cubes \(B/A,C/A\); extract their positive rational cube roots for the ratios \(u/k,v/k\). The third opposite ratio comes from its own spectral point, or from the parity product after the first two have been supplied. At least two opposite scores are distinct on an eligible grid by the strict layers. The common denominator of the five ratios to \(k\) is exactly the primitive score \(k\). Equivalently take their five denominator lcm and multiply the normalized sextuple by it. [Recovery in Lean](../lean/WholeSquareSpectralNorm.lean) · [Exact common denominator](../lean/WholeSquareTransversalSupport.lean)

To recover the physical scale, reindex the chosen pivot to the diagonal. Label \(x_i=k/s_i\) by the omitted row of the complementary swap. With \(u\) the forward cycle, the anchored rectangle ratios are \(R_{11}=x_2, R_{22}=x_1, R_{12}=(u/k)x_1x_2, R_{21}=(v/k)x_1x_2\). Write \(L_{ij}=1-R_{ij}^3\). The free axial parameter is \(t\) growing on the existing genus-82 fibre. Set \(\alpha_1=t, \alpha_2=L_{21}t/L_{11}, \beta_1=L_{11}/t, \beta_2=L_{12}/t\). The four normalized axial roots are the positive rational cube roots of \((1-\alpha_i)^{-1},(1-\beta_j)^{-1}\), when they exist. The remaining roots are the products of their two axial roots times \(R_{ij}\). Impose positivity, the sorted original labels and the distinctness conditions on the reconstructed rational array. The pivot of the primitive integral grid is exactly the lcm of the four normalized axial denominators. Clearing them clears the other integral cubes by additivity, hence their rational roots are integers. Primitivity forces the least such scale. Compute the full transversal gcd from the resulting integer array. The genus-82 theorem gives qualitative finiteness of the remaining lift for a fixed score shape. A numerical height bound requires effective heights for those axial roots. [Four-radical lift](WholeSquareFibreArithmetic.md#reconstruction-and-reciprocal-coordinates) · [Clearing and height](../lean/WholeSquareCanonicalAxialCutoff.lean)

Lean checks the characteristic and derivative identities, the shifted evaluations and norm relation, the degeneration test, the twisted and scaled equations, trace-square descent, recovery of the distinguished branches, and transfer from a finite spectral menu under explicit finiteness hypotheses. The geometric field arguments and the applications of Faltings, Siegel and the unit equation are written inputs. No proof of a uniform finite menu or of the required denominator supports for all primitive grids is supplied by these identities.
