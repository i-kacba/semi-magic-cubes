# The nine corner normalizations

For a primitive sorted full cube grid \(x\), index a chart by its omitted row \(i\) and column \(j\). Let \(L_{ij}\) be the gcd of the four complementary corners. The chart divides every grid root by \(L_{ij}\). Write \(P_{ij}\) for the reduced denominator on row \(i\) away from column \(j\), \(Q_{ij}\) for the denominator on column \(j\) away from row \(i\), and \(R_{ij}\) for the denominator of \(x_{ij}/L_{ij}\).

## Exact comparison across charts

Let \(U_i\) be the gcd of the six roots in rows other than \(i\), and let \(V_j\) be the gcd of the six roots in columns other than \(j\). Two distinct charts in a common row share exactly \(U_i\), and two in a common column share exactly \(V_j\). Charts with different omitted rows and columns are coprime by the earlier crossing lemma. These equalities apply to all powers of every prime. [Crossing lemma](../lean/WholeSquareRectangleCoprime.lean)

Cube additivity transports divisibility from three corners of any rectangle to its fourth. Apply it to a corner pair and one side entry. The common factors of the two side numerators with \(L_{ij}\) are then precisely \(V_j\) and \(U_i\), respectively. The two bands are coprime by primitivity. In particular, with \(G_{ij}=\gcd(P_{ij},Q_{ij})\),
\[
 P_{ij}=L_{ij}/V_j,\qquad
 Q_{ij}=L_{ij}/U_i,\qquad
 \operatorname{lcm}(P_{ij},Q_{ij})=L_{ij}=U_iV_jG_{ij}.
\]
The nine \(G_{ij}\) are pairwise coprime. For instance, a prime dividing the remainders of two charts on row \(i\) would make \(pU_i\) divide their common gcd \(U_i\). Crossing charts use the crossing lemma.

Let \(W_{ij}=\gcd(L_{ij},x_{ij})\) and let \(T_{ij}\) be the product of the three pairwise gcds of \(P_{ij},Q_{ij},R_{ij}\). The center equation gives three equal pairwise lcms. Its more precise consequence is
\[
 R_{ij}=L_{ij}/W_{ij},\qquad
 W_{ij}\mid G_{ij},\qquad
 T_{ij}W_{ij}^{\,2}=L_{ij}G_{ij}^{\,2}.
\]
A prime in \(W_{ij}\) occurs in no other chart scale. In a straight row or column this follows by adjoining the center root to an entire complementary band and using additivity to propagate divisibility to all nine roots. Thus another chart's \(G\) supplies none of the private denominator at a chart with \(W>1\). When \(G_{ij}=1\), the two other gcds are \(P_{ij}\) and \(Q_{ij}\), with \(R_{ij}=L_{ij}=U_iV_j\). [Lean declarations](../lean/WholeSquareNineCornerCharts.lean)

If \(H_{ij}\) is the largest normalized corner, \(L_{ij}H_{ij}\) is the raw corner maximum. Four charts contain the largest root \(Z=x_{22}\). The two charts omitting \((1,2)\) and \((2,1)\) have raw maxima \(x_{21}\) and \(x_{12}\). The far adjacent rectangle gives \(Z^3=x_{21}^3+x_{12}^3-x_{11}^3\). The larger of those two products therefore lies between \(2^{-1/3}Z\) and \(Z\), with strict inequality at the lower end. A uniform upper estimate for that maximum remains open.

## Simultaneous arithmetic control

Take the entrywise \(n\)-th powers, \(n\ge1\), of
\[
 \begin{pmatrix}
 462&546&858\\
 770&910&1430\\
 1155&1365&2145
 \end{pmatrix}.
\]
These are positive, strictly ordered, distinct primitive integer roots. Put \(u=(5,3,2)\) and \(v=(13,11,7)\). The nine exact corner normalizations have \(L_{ij}=(u_i v_j)^n\), \(P_{ij}=u_i^n\), \(Q_{ij}=v_j^n\), \(R_{ij}=L_{ij}\), \(G_{ij}=1\), and \(T_{ij}=L_{ij}\). All \(L_{ij}\ge2^n\), all \(H_{ij}\ge7^n\), and all \(L_{ij}H_{ij}\ge462^n\).

One can also keep all these denominator data fixed. For a fixed \(n\), translate the nine roots by \(kD\), where \(D\) is the product of one positive within-corner difference for each chart. A chart content divides its selected difference, hence divides \(D\), and the reverse divisibility argument uses the unchanged difference of the translated corners. Every normalized root changes by an integer. The chart denominators and \(T_{ij}\) stay fixed, and each \(H_{ij}\ge k\). The rank-one array fails the additive cube rectangle in the top left. Translation by \(kD\ge0\) keeps that failure, since \(A^3B^3\) contributes a strictly positive mixed difference to \((AB+kD)^3\) for \(A=6^n,10^n\) and \(B=77^n,91^n\), and the other contributions are nonnegative.

This obstruction concerns the simultaneous exact gcd, denominator, ordering and height data. The open input is a uniform upper estimate exploiting the simultaneous additive equations for the rational cubes, beyond the divisibility they induce among the nine charts. A bound on the common side overlap alone still leaves the two independent band factors in the scale. [Pinned kernel transcript](../evidence/WholeSquareNineCornerCharts.kernel.log)
