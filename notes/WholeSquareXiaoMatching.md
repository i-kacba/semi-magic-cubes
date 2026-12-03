# Transversal valuation mass and bounded residual arrays

Let \(E_i,O_j\) be the six positive root products over the even and odd transversals. Write \(M=\prod E_i=\prod O_j\), \(S=\sum E_i^3=\sum O_j^3\), and let \(\Delta\) be the product of the six axial cube gaps. Divide all six products by their common gcd \(q\), denote the resulting scores by \(T_\sigma\), and put \(M_0=M/q^3,\ \delta=\Delta/q^6,\ N=\max_\sigma T_\sigma\). Use \(\mathcal S\) for the fixed set of places in Xiao's estimate.

## What common cancellation removes

At a rational prime let \(a,b,c,x,y,z\) be the orders of the six primitive scores, and let \(m=v_p(M_0)=a+b+c=x+y+z\). For anchor \(a\), put \(W_p=\sum_{v\in(a,b,c,x,y,z)}|v-a|\). The common subtraction \(v_p(q)\) leaves \(W_p\) unchanged. At least two of the six orders are zero, since there is a unit by primitivity and the signed trace would have a nonzero single unit term if the other five scores vanished modulo \(p\).

For every anchor the unconditional inequalities are
\[
 m\le W_p\le4m,\qquad
 3W_p+2v_p(\delta)\ge4m.
\]
For the first lower bound, two zero orders in one parity give a contribution at least \(m\) from that parity. With a zero in each parity, the two zero distances contribute \(2a\) and the remaining distances contribute at least \(2|m-2a|\). For the upper bound each group of three contributes at most \(2m\), by sorting the terms on either side of \(a\).

The axial inequality has an exact gcd form. Use positive primitive scores \(P_i,Q_j\) for the two parities. The mixed row product is \(\prod_j(P_i^3-Q_j^3)=\pm\delta P_i^3\). Put
\[
 k_i=\frac{\prod_j\gcd(P_i,Q_j)}{P_i},\qquad C=\prod_i k_i .
\]
Each \(k_i\) is a positive integer because \(P_i\mid\prod_j Q_j\), and \(k_i^3\mid\delta\) by multiplying the cubes of the three gcds into the mixed row product. Thus \(C\mid\delta\). At the anchor \(P_i\) the sum of the three cross-parity distances is exactly \(m+a-2v_p(k_i)\). The within-parity distances are at least \(|3a-m|\), giving the asserted axial inequality. Summing just the cross-parity distances over all nine pairs gives exactly \(4m-2v_p(C)\). In particular all mixed gcd credit beyond the common product is supported on \(\delta\). [Mixed row product](../lean/WholeSquareScoreFermatDefects.lean) · [Divisibility and valuation inequalities](../lean/WholeSquareXiaoMatching.lean)

If \(p\nmid\Delta\), the nonunit cells form a partial matching. Two nonunits sharing a row or column would make the intervening axial gap divisible by \(p\). Extend the support to an even or odd transversal. After reindexing, if the three depths on that transversal are \(h_0,h_1,h_2\), allowing zeros, the two triples of orders are
\[
 (m,0,0),\qquad(h_0,h_1,h_2),\qquad m=h_0+h_1+h_2=v_p(M).
\]
The two disjoint transversals are units, so \(v_p(q)=0\). The anchor of order \(m\) in the first triple has \(W_p=4m\). All anchors have \(W_p\ge4m/3\), with equality for the opposite anchors at equal depths. With just one or two positive depths there are at most three positive score orders, so \(W_p\ge2m\) by summing \(v-a\) over nonzero orders and adding the distances to all zeros. At such a good prime each mixed gcd has precisely the order of its intersecting cell. If an opposite pair both has positive order it shares a nonunit cell, and at least one of the two permutations hits only that cell.

Let \(M_{0,\mathrm{good}}\) and \(M_{0,\mathrm{bad}}\) be the two parts of \(M_0\) away from and on \(\Delta\). The weighted mass outside \(\mathcal S\) is at least
\[
 \frac43\log (M_{0,\mathrm{good}})_{\mathcal S^c}
           +\log (M_{0,\mathrm{bad}})_{\mathcal S^c},
\]
and at most \(4\log (M_0)_{\mathcal S^c}\). Here the subscript keeps prime powers outside the indicated finite set of primes. In particular Xiao's hypothesis at \(\eta<1/30\) requires \((M_0)_{\mathcal S^c}\le N^\eta\), for any anchor, even one chosen per grid. Control of the \(\Delta\)-part by extra mixed gcds leaves the full contribution from primes of \(M_0\) outside \(\Delta\). With \(\mathcal S\) consisting just of the archimedean place, \(M_0\ge N\) so every anchor has weighted mass at least \(\log N\). [Exact form of Xiao's hypothesis](WholeSquareFermatContent.md#A-common-gcd-estimate-and-the-missing-hypotheses)

## Effective bounds for differences and Eisenstein norms

For a mixed pair cancel its integer gcd and write the resulting coprime roots as \(u,v\). Then \(u^3-v^3=(u-v)(u^2+uv+v^2)\), and a common divisor of the two factors divides 3 by subtracting \((u-v)(u+2v)\). Over \(\mathbb Z[\zeta_3]\) the conjugate factors \(u-\zeta_3 v,u-\zeta_3^2v\) have a common prime ideal only above 3: otherwise their difference forces that prime ideal to divide \(v\), and then also \(u\). The reduced mixed row product is \(\pm\delta/k_i^3\), so all three factors for each mixed pair have unit valuations away from \(\delta\). In particular a prime outside \(\Delta\) carrying a positive order in the scores contributes to Xiao's mass without appearing in any reduced mixed difference or its Eisenstein norm. [Checked common divisor](../lean/WholeSquareXiaoMatching.lean)

The power-gcd result of Bugeaud, Corvaja and Zannier uses fixed multiplicatively independent bases and a growing common exponent. Corvaja and Zannier's Corollary 1 fixes a finitely generated group even when replacing powers by general unit pairs. Here the exponent is 3 and the reduced bases and their denominator supports vary. For moving integer bases, \(\gcd((n+1)^3-1,(2n+1)^3-1)\ge n\), already ruling out a uniform small-power estimate of that form. The direction of a small gcd estimate for differences also leaves the positive mass at good primes described above. For an effective bound on a fixed reduced difference \(D\), the Bérczes–Evertse–Győry Theorem 2.1 does apply to \(f(X)=X^3-D\) and \(f(u)=v^3\) when \(D\ne0\). Its bound depends on the coefficient height containing \(\log|D|\), and allowing variable sets of finite places also changes its factor \(Q_{\mathcal S}\). The row identity bounds the support of \(D\) by the moving \(\delta\), with no uniform bound on either input. [Corvaja–Zannier, introduction and Corollary 1](https://arxiv.org/html/math/0311030) · [Bérczes–Evertse–Győry, Theorem 2.1](https://arxiv.org/html/1301.7168) · [Checked moving-base example](../lean/WholeSquareUniformGap.lean)

## An effectively finite slice with moving matching support

Index the nine cells by the pairs \((i,j)\) of transversals of opposite parity meeting there. Let \(g^\times_{ij}\) be the root at their intersection. First divide each row of \(g^\times\) by its gcd \(U_i\). Then divide each resulting column by its gcd \(V_j\). Write
\[
 g^\times_{ij}=U_i R_{ij} V_j,\qquad B(g)=\prod_{ij} R_{ij}.
\]
There are at most \(B^9\) positive sorted primitive full grids with \(B(g)\le B\), for any fixed \(B\). The integer product of the nine roots satisfies \(M=B(g)(\prod_i U_i\prod_j V_j)^3\), so the residual product also gives the cube class of \(M\).

At a prime outside \(\Delta\) the exact residual order is
\[
 v_p(B(g))=v_p(M)-3\min(h_0,h_1,h_2).
\]
A full equally weighted matching contributes zero, for arbitrarily deep \(h_i\) and for either parity. A short matching contributes its entire order, and a full matching contributes just the imbalance above its least depth. At a prime dividing \(\Delta\) the same two successive gcds define the residual without assuming a matching. Thus bounded \(B(g)\) allows an unrestricted number of primes and depths on fully stripped transversals. This differs arithmetically from bounding the outside-\(\mathcal S\) mass. At a balanced good prime that mass is still at least \(4h_0\).

On the opposite parity the three score orders are \(h_0,h_1,h_2\), so its trace has order at least \(3\min h_i\). It follows that \(v_p(\operatorname{den}(S/M))\le v_p(B(g))\) for \(p\nmid\Delta\). The good part of the denominator is therefore at most \(B(g)\), even though at a balanced good prime the five ratios may all carry moving valuation mass. The finite-slice proof below also allows primes on \(\Delta\) and needs no separate trace denominator bound.

The permitted support patterns form an infinite class, even restricting to ones realized by complete local cube lifts. For an inert prime \(p>3\), the additive values \(r-s+p^{3h}\) for \(r,s\in\{0,1,2\}\) have roots of depth \(h\) exactly on the diagonal and unit cube roots elsewhere. All six gaps are units. Permute columns to choose any matching. The same conditions survive sufficiently small perturbations in the five additive value parameters. CRT and real approximation combine these choices over any finite set of inert primes and impose a positive, strictly ordered real table. Only local cube roots are asserted by this construction. For \(B(g)\le B\), every other prime of the actual full grid must also satisfy the stated total residual budget. [Earlier local matching lift](WholeSquareTransversalSupport.md#Scope-of-the-ninth-equation)

To prove the finite slice, observe that every row and column of the crossed cube array meets a physical transversal. Every transversal has the same sum of cube values by additivity in the physical coordinates. Divide by this sum. The result is a positive matrix whose row and column sums are one, obtained by positive row and column scaling of \(A=(R_{ij}^3)\).

A fixed \(A\) determines the resulting matrix uniquely. If two such matrices differ by positive row ratios \(x_i\) and column ratios \(y_j\), choose a largest \(y_{j_*}\). If any column ratio is smaller, every row sum forces \(x_i y_{j_*}>1\). The sum of column \(j_*\) then exceeds one. Thus all \(y_j\) are equal, and the row sums force every \(x_i y_j=1\). The normalized cube values and therefore the positive projective roots are determined. A positive projective root array has at most one primitive integral representative. Since each \(R_{ij}\le B\), the number of residual arrays is at most \(B^9\). In particular \(B(g)=1\) gives only a constant normalized cube array and hence no sorted full grid. [Formal uniqueness and finiteness](../lean/WholeSquareXiaoMatching.lean) · [Matrix scaling background](https://arxiv.org/abs/1609.06349)

The finite slice can be enumerated effectively. Enumerate positive residual arrays with product at most \(B\). For each, the equations for the six positive scale factors with row and column sums one and one column factor normalized to one form a polynomial system over \(\mathbb Q\). The same uniqueness argument gives at most one positive solution in this normalization. Real algebraic elimination yields its exact coordinates, or proves emptiness. Divide the resulting cube values by one entry and check whether each is a rational cube, then clear positive root denominators and test the original grid and its residual budget. This gives a computable bound on \(S/M\), \(Z\), and \(H/Z\) for the stated slice. The proofs of uniqueness and finiteness in Lean use elementary arithmetic. The enumeration argument uses real algebraic elimination externally. [Basu–Pollack–Roy, Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2)

An absolute bound on \(B(g)\), or the required outside-\(\mathcal S\) estimate on \(M_0\), remains open on all full grids.
