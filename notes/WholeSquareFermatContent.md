# Cell content and the size of the nine Fermat defects

Let \(E_i,O_j\) be the root products over the even and odd transversals, with \(M=\prod_i E_i=\prod_j O_j\). Write \(V_e,V_o\) for the signed Vandermondes of their cubes and \(G=\gcd(|V_e|,|V_o|)\). The integer \(\Delta\) is the product of the six axial cube gaps. Each of the nine defects \(F_{ij}=(M/E_i)^3+(M/O_j)^3-2(E_iO_j)^3\) is nonzero on a physical grid, and the common credit is \(G^4\mid\Delta^3 M^3\prod_{ij}F_{ij}\). [Nonvanishing and common credit](WholeSquareScoreFermatCredit.md)

## What survives deleting the common cell

At the intersection write \(w\) for the common root, \(e,o\) for the two complementary diagonal root products, and \(T\) for the product of the four other roots in the crossing row and column. The three root monomials are exactly \(oT,eT,w^2eo\). In particular
\[
 F_{ij}=(e^3+o^3)T^3-2w^6 e^3o^3,\qquad
 \frac{F_{ij}}{(E_iO_j)^3}
     =\left(\frac{T}{w^2e}\right)^3+\left(\frac{T}{w^2o}\right)^3-2.
\]
The ratio of the two arguments is \(o/e\). Their scale still uses the four arms and the pivot. On the additive value space, take the three rows \((W,W+1,W+3),(4,5,7),(9,10,12)\). The rectangle complementary to the first cell stays fixed. Its defect is \(-3720W^2+18720W+14040\). Both this defect and the product of all nine defects change between \(W=1/10\) and \(W=1/5\), with all values positive and distinct. The integer product check uses both arrays scaled by ten, preserving inequality by homogeneity. These controls concern the additive cube-value lift.

There is also a polynomial obstruction to a four-cell factor of an individual defect. In cube values let the complementary corners be \(a,b,c,d\) with \(d=b+c-a\), and use free variables \(W,U\) for the pivot and one offset. The defect is
\[
 (ad+bc)(W+U)(W+U+b-a)(a-U)(c-U)-2W^2abcd .
\]
The coefficient of \(U^4\) is \(ad+bc\), so the defect varies even with both the pivot and the four positive corners fixed. This also makes the normalized defect vary, since \((E_iO_j)^3=W^2abcd\) is fixed. A polynomial in \(\mathbb Q[a,b,c]\) dividing the defect in \(\mathbb Q[a,b,c,W,U]\) divides \(ad+bc\) from that coefficient, and divides \(abcd\) by setting \(W=-U\). None of the four linear factors \(a,b,c,d\) divides \(ad+bc\), so the divisor is constant. Vanishing of a pivot, arm or corner separately can also leave the defect nonzero. These are polynomial statements on the additive cube-value coordinates. [Cell identities and controls](../lean/WholeSquareFermatContent.lean)

## Exact content and the absolute budget

The primitive content \(d_{ij}\) of the three root monomials is \(\gcd(T\gcd(e,o),w^2eo)\). For \(m=v_p(M),s_i=v_p(E_i),t_j=v_p(O_j)\), the exponent in \(d_{ij}\) is
\[
 \min\bigl(m-\max(s_i,t_j),s_i+t_j\bigr).
\]
Thus \(d_{ij}^3\mid F_{ij}\). In the cube-value coordinates \(W=w^3\), write \(u_1,u_2\) for the horizontal differences at the pivot, and \(v_1,v_2\) for the vertical differences there. With \(a=W+u_1+v_1\) and \(b,c,d\) in the corresponding positions,
\[
 F_{ij}=Wad(bu_1v_2+cu_2v_1)+Wbc(au_2v_2+du_1v_1)
              +(ad+bc)u_1u_2v_1v_2 .
\]
Let \(C_H,C_V\) be the gcds of all the differences on each axis. These gcds are independent of the pivot, so \(L=C_HC_V\mid F_{ij}\) for all nine pairs. This axis credit belongs to the prime support of \(\Delta\). If the full axial cube spans are \(U_*,V_*\) and the largest root is \(Z\), then \(|F_{ij}|\le6Z^{12}U_*V_*\). The bound uses the two spans, which can both be of order \(Z^3\) even if just one adjacent gap is small.

For the score height use \(q=\gcd(E_0,E_1,E_2,O_0,O_1,O_2)\) and let \(N\) be the largest of the six scores after division by \(q\). In the primitive profile put
\[
 G_0=G/q^9,\quad m_0=M/q^3,\quad \delta=\Delta/q^6,\quad F^0_{ij}=F_{ij}/q^6,\quad
 d^0_{ij}=d_{ij}/q^2 .
\]
The second elementary symmetric function identity gives \(\delta\in\mathbb Z\). The fourth power identity is homogeneous, giving \(G_0^4\mid\delta^3m_0^3\prod F^0_{ij}\). Set \(\lambda=L/\gcd(L,q^6)\). Since \(L^3\mid\Delta\), every prime of \(\lambda\) also divides \(\delta\). The two credits on a primitive defect can overlap, so use \(D_{ij}=\operatorname{lcm}((d^0_{ij})^3,\lambda)\). For \(B=|\delta|^3 m_0^3\prod D_{ij}\) and \(f_{ij}=F^0_{ij}/D_{ij}\), the exact residual budget is
\[
 \frac{G_0^4}{\gcd(G_0^4,B)}\mid\prod_{ij}|f_{ij}|,\qquad
 |f_{ij}|\le
 \frac{\min(2N^6,\,6Z^{12}U_*V_*/q^6)}{D_{ij}} .
\]
For the first bound in the minimum, each of the three primitive monomials is positive and at most \(N^2\). The maximum possible exponent from this bound alone is \(54\), while \(G_0^4\le N^{36}\). To improve the latter via this budget, the sum \(\log\gcd(G_0^4,B)+\sum_{ij}\log|f_{ij}|\) has to come below \(36\log N\) by a positive multiple of \(\log N\) for a power saving. Even on the part away from \(\delta m_0\), the estimate \(2^9N^{54}\) leaves a gap of \(18\log N+O(1)\). A saving that improves a power of \(N\) is still weaker than a uniform bound on the cube-free parts.

The additive family with value array \(1+t\,s\), where the rows of \(s\) are \((1,2,4),(6,7,9),(14,15,17)\), tests this exponent. For positive \(t\) divisible by \(16!\) the nine integer values are pairwise coprime. A common divisor of two values divides their slope difference, hence \(t\), and then divides \(1\). Each of the three-monomial triples has content one in the integer cube values. Each of the nine defect polynomials has a nonzero coefficient at degree six. Here \(C_H=C_V=t\), so \(\prod |F_{ij}|\asymp t^{54}\), and even after dividing each by \(t^2\) it has size \(\asymp t^{36}\). The largest real root satisfies \(Z^3=1+17t\) and the smallest adjacent cube gap is \(H=t\). The family has unbounded \(H/Z\) on the real additive lift. For any prescribed finite set of primes the parameter can be chosen to make all nine values local cubes and units there, using \(9\mid t\) at \(3\). A global nine-root rational lift is an additional condition. [Content, bound and leading terms](../lean/WholeSquareFermatContent.lean)

## A common gcd estimate and the missing hypotheses

For two distinct rows and columns, put \(X_i=E_i^3,Y_j=O_j^3,P=M^3\), or use the corresponding primitive data. For \(x_i=X_i^{-1},y_j=Y_j^{-1}\), the normalized defects on the unconstrained score torus are
\[
 F_{ij}/(X_iY_j)=P(x_i^2 y_j+x_i y_j^2)-2 .
\]
The two polynomials for \((i,j),(k,\ell)\) with \(i\ne k,j\ne\ell\) are coprime in the five independent variables \(P,x_i,x_k,y_j,y_\ell\). They are primitive and linear in \(P\), with distinct roots over the fraction field of the four other variables and constant terms \(-2\). The trace equation and all nine rational root constraints further restrict this torus.

There is a quantitative reason to use these disjoint pairs. Away from \(\delta m_0\), the mixed factors \(X_i-Y_j\), in the primitive variables, are all units because their product is \(-\delta^3m_0^3\). For each parity the three finite edge valuations obey the ultrametric inequality because the signed edges sum to zero. At least two of the three incident edge-product valuations are at least two thirds of the Vandermonde valuation. Choose two such rows and two such columns and pair them in either order. The mixed defect identity puts the smaller of the two parity bounds into both chosen defects. If \(G_*\) is the part of \(G_0\) supported outside \(\delta m_0\), it follows, on the two nonsingular sides, that
\[
 G_*^2 \mid \left(\prod_{\{(i,j),(k,\ell)\}\,:\, i\ne k,\,j\ne\ell}
              \gcd(|F^0_{ij}|,|F^0_{k\ell}|)\right)^3 .
\]
At a tie the vanishing edge makes two incident products zero on its side. These supply the two selected positions with no valuation restriction. The two large incident valuations of the surviving side still give the same estimate, now with \(G_0\) the magnitude of that Vandermonde in primitive scores. Equivalently the gcds on the right can use the normalized defects in their valuations outside \(\delta m_0\). This estimate uses 18 unordered pairs and charges two defects per prime. [Mixed defect identity](../lean/WholeSquareScoreFermatDefects.lean) · [Two large incident valuations](../lean/WholeSquareFermatContent.lean)

Xiao's Theorem 1.3 would bound the logarithmic gcd of each such pair by \(\varepsilon\) times the height outside a proper Zariski closed exceptional locus, for a fixed \(S\) and sufficiently small outside-\(S\) height. Levin's finitely generated group hypothesis yields a related result. In the additive family just described all finite valuation mass of the torus coordinates can lie outside any prescribed \(S\). Even the reduced quotients \((T/(w^2e))^3\) and \((T/(w^2o))^3\) then have coprime numerator and denominator of size \(\asymp t^4\), all prime to \(S\), so the outside-\(S\) absolute valuation mass is \(8\log t+O(1)\) per quotient, with height \(4\log t+O(1)\). Local cubical data at \(S\) therefore leave the almost-unit hypothesis unproved. A theorem using these pairs would also need control of the physical grids in the exceptional loci. If these hypotheses were obtained, the immediate result would be an arbitrarily small power of \(N\) for the good common part, still permitting growing prime support. [Xiao, Definition 1.2 and Theorems 1.1 and 1.3](https://arxiv.org/html/2110.01751)

There is a direct sufficient almost-unit estimate which avoids those exceptional loci. Normalize the cubed trace by \(Y_2\) and take the five coordinates \(X_0/Y_2,X_1/Y_2,X_2/Y_2,-Y_0/Y_2,-Y_1/Y_2\). Their sum is 1. The original signed six-term trace has no nonempty proper vanishing subsum, including on ties. A vanishing mixed subsum and its complement would give two equalities between positive cube sums. Both have a term on each side, so one equality has a singleton on the even side and at most two terms on the odd side. A singleton on each side is excluded by disjointness of the scores across the two parities. One cube equal to two positive cubes is excluded by Fermat at exponent three.

Let \(T_\sigma\) denote the six primitive root scores with the denominator score labeled \(T_*\). The height of the five ratios together is \(3\log N\), since their homogeneous coordinates are the signed cubes of the six primitive scores. The outside-\(S\) absolute valuation mass of the ratios is \(3\sum_{p\notin S}\sum_{\sigma\ne *}|v_p(T_\sigma)-v_p(T_*)|\log p\). Thus the open sufficient estimate for Xiao's Lemma 2.11 is
\[
 \sum_{p\notin S}\sum_{\sigma\ne *}|v_p(T_\sigma)-v_p(T_*)|\log p
 \le \eta\log N,\qquad 0<\eta<1/30,
\]
with fixed \(S,\eta\). It would give finitely many projective score profiles and then finitely many primitive full grids by fixed-profile finiteness. This applies to both strict and tied grids. In the additive control the cubed scores are primitive as integers. After cancellation the two same-parity ratio numerators and denominators have degree three in \(t\), and the three cross-parity pairs have degree two. All are prime to \(S\) on the chosen parameters. Thus \(h_{\bar S}(\mathbf u)=24\log t+O(1)\) while \(h(\mathbf u)=3\log t+O(1)\). The complete rational cube lift supplies the additional arithmetic condition that would have to yield the displayed estimate. [Nondegenerate trace](../lean/WholeSquareFermatContent.lean) · [Xiao, §2.1 and Lemma 2.11](https://arxiv.org/html/2110.01751) · [Fixed-profile finiteness](../lean/WholeSquareScoreSexticLift.lean)

## The exact remaining cube-class estimates

With both Vandermondes nonzero define \(R_e=|V_e|/G\) and \(R_o=|V_o|/G\), which are coprime. For a nonzero integer \(n\), \(\operatorname{cf}_3(n)\) denotes the positive representative using prime exponents \(v_p(n)\bmod3\). An absolute bound on the two separate Vandermonde classes is equivalent to absolute bounds on
\[
 \operatorname{cf}_3(G_0),\qquad \operatorname{cf}_3(R_e),\qquad
 \operatorname{cf}_3(R_o).
\]
Indeed at each prime at least one quotient valuation is zero. Its Vandermonde recovers the common digit there, and subtraction of the two digits recovers the surviving quotient digit. For both actual twist classes \([K_e],[K_o]\), replace the first entry by \(\operatorname{cf}_3(\delta G_0)\), since the scaling contributes \(q^{15}\) and the signed factor \(4\) is common and fixed. Thus a common-part estimate for the twists must account for the digit of \(\Delta\) together with that of \(G\). A bound for the class ratio alone only requires the two quotient terms. At a tie \(G\) is the magnitude of the surviving Vandermonde and its quotient is one. The available Vandermonde or twist requires just the corresponding common term. The ordinary two-sided support identity applies only to the nonzero sides. [Digit identity](../lean/WholeSquareFermatContent.lean)

More explicitly, let \(e_p,o_p\) be the two primitive Vandermonde valuations. The common contribution to the logarithm of the twist representative is controlled by the weighted digits \(((v_p(\delta)+\min(e_p,o_p))\bmod3)\log p\), including at primes of \(\delta m_0\). The one-sided contributions are the two weighted digits \(((e_p-o_p)_+\bmod3)\log p\) and \(((o_p-e_p)_+\bmod3)\log p\). An absolute bound on the sum of each type suffices, and each is necessary for finiteness of both individual twist classes.

The fourth power and the disjoint-pair estimate charge the common valuation. The primewise excess on just one side still requires a separate global estimate, including at primes where the two valuations are both positive and unequal. Simultaneous local controls at \(101\) and \(107\) already give a prime with one Vandermonde a unit and the other of order one, while \(\Delta M\) is a unit. The shared descent class detects no such prime there. These controls leave open a global bound on the p-adic digits of the two quotients. In the height direction, \(H\) is WholeSquareMixedResidualHeight.minGap and any uniform \(H/Z\le C\) gives \(Z<C^3/600\) from the existing gap lower bound. The common credit and the additional axial factor currently yield no such upper estimate. [Local examples and shared descent](WholeSquareParityJointDescent.md) · [Subcritical gap bound](../lean/WholeSquareSubcriticalGap.lean)

For qualitative finiteness the strict branch already reduces to a finite menu of the two actual twist classes. On the tied branch the known criterion uses a finite menu for \([\delta]=[\Delta]\). For example, bounds for both the surviving Vandermonde class and its twist class on that branch would give this menu by division. The surviving twist class on its own leaves the tied criterion open. [Strict and tied criteria](WholeSquareParityFrameFiniteness.md)
