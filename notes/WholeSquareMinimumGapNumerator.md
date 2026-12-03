# The minimum gap in the crossed norm bound

Let \(H\) be the least of the six axial cube gaps in a full sorted grid, \(Z=g_{22}\), and \(\Delta\) the product of those gaps. Write \(J\) for the product of the eighteen ordinary steps, \(K\) for the mixed minor, and \(D=\det g\). Use

\[
  B=\gcd(\Delta^2,(KD)^2J),\qquad N=N_1=\Delta^2/B,\qquad \rho=H^3/Z^4.
\]

For the norm data let \(W\) be the product of the eighteen axial norms, \(P\) the product of the nine rectangle norms, \(U\) the product of the six step gcds, \(C=\mathrm{cancelled}(g,1)\), and \(M=\mathrm{medianQuotient}(g)\). Thus \(X=C^2M\), and the retained factor in the crossed norm bound is \(\Gamma=C^6M=C^4X\). The audited `weighted_whole_divisibility` proves \(N^8\Gamma P^2\mid W^7\) on every primitive full grid. The exact balances include \(\Delta^3=JW\), \(NB=\Delta^2\), and \(BU=JC\).

## Distinguished product bounds

The flat cap \(N^8\le3^{126}Z^{180}\) and \(4H^6\le\Delta\) give \(4^{16}H^{96}\le3^{126}Z^{180}B^8\). Even a bounded \(B\) leaves the exponent \(15/8\) for \(H\).

When \(2H\le Z^2\), neither terminal adjacent gap can attain \(H\). The first gap on the distinguished axis has two lines whose six squared roots are bounded by \(H\). The crossed norm monomial has exponent \(6(i+j)+8ij\) at root \(g_{ij}\), with total exponent 78 on the two small lines and 102 on the third. Keeping this shape gives

\[
  N^8\Gamma\le3^{126}H^{39}Z^{102}.
\]

The other two gaps on the distinguished axis are at least \(Z^3/2\) and \(Z^3/4\). The opposite axis has three gaps at least \(H,2H,H\), and its terminal line has upper roots at least \(Z/2\). These give the two product floors

\[
  H^4Z^6\le4\Delta,\qquad HZ^{12}\le256\Delta.
\]

Using the first floor with the flat cap yields \(H^{64}\le4^{16}3^{126}Z^{84}B^8\). The exponent is \(21/16+\theta/8\) for \(B\ll Z^\theta\), meeting \(4/3\) at \(\theta=1/6\). Using the shape cap with both floors gives the stronger pair, with \(R=B^8/\Gamma\), \(L_1=4^{16}3^{126}\), and \(L_2=256^{16}3^{126}\),

\[
  H^{25}\le L_1 Z^6 R,\qquad Z^{90}\le L_2 H^{23}R.
\]

Equivalently, \(\rho^{25}Z^{82}\le L_1^3R^3\) and \(Z^{178}\le L_2^3\rho^{23}R^3\). If \(H\asymp Z^\beta\) with \(4/3\le\beta\le2\), the two inequalities require the exponent of \(R\) to be at least \(\max(25\beta-6,90-23\beta)\). The second term dominates up to \(\beta=2\). At the reference scale \(H\asymp Z^{4/3}\), the two required exponents of \(R\) are \(82/3\) and \(178/3\). With \(\Gamma=1\) these correspond to \(B\) exponents \(41/12\) and \(89/12\). Uniformly in this branch \(\rho\le Z^2/8\), giving \(2^{23}Z^{44}\le L_2R\). In the other branch \(Z^2\le2H\), the flat weighted cap and the base product floor give \(Z^{12}\le16^{16}3^{126}R\). Thus a uniform \(R\ll Z^{12-\epsilon}\) suffices for a cutoff across both branches.

For fixed \(Z,R\), the exact interval imposed by these two bounds, the branch, and the known lower gap bounds is
\[
  \max\!\left((Z/B_0)^{1/355},
    \left(\frac{Z^{178}}{L_2^3R^3}\right)^{1/23}\right)
  \le \rho \le
  \min\!\left(\frac{Z^2}{8},
    \left(\frac{L_1^3R^3}{Z^{82}}\right)^{1/25}\right),
  \qquad \rho>600.
\]
A contradiction from these scalar inequalities requires this interval to be empty after imposing the strict lower endpoint. Eliminating \(\rho\) between the two weighted bounds alone gives \(Z^{6336}\le L_1^{69}L_2^{75}R^{144}\), again with exponent \(44\) for \(R\).

The unconditional `gap_power` gives \(\rho^{355}\ge Z/B_0\), with \(B_0=2^{355}\cdot\texttt{coefficient}\). Its companion accepts \(H^{2130}\le LZ^{2841}\), equivalently \(\rho^{710}\le LZ\). In the small branch a sufficient power condition from the first inequality is \(R^{142}\le LZ^{3883}\). Indeed, raising \(H^{25}\le L_1 Z^6R\) to 426 and the credit condition to 3 bounds \(H^{10650}\) by \(L_1^{426}L^3Z^{14205}\). Raising `gap_power` to 10 and cancelling yields \(Z^5\le B_0^{10}L_1^{426}L^3\). `near_height` certifies the unweighted specialization \(B^{1136}\le LZ^{3883}\). These are sufficient upper bounds on the quantity \(R\). The crossed budget and the product floors instead supply its required lower bounds.

## Exact cancellation and the exponent obstruction

For \(J=h^2s\) with \(s\) squarefree, put \(I=\gcd(\Delta,KDh)\), \(A=\Delta/I\) and \(G=\gcd(A,s)\). Then \(B=I^2G\). The isolated-step correction gives \(J^2\mid E^2h^6 X\), so \(G^2\le s^2\le E^2h^2X\). `cancellation_split` proves \(B^2\le I^4 E^2h^2X\). Pooling the exact balances gives the remaining quantity in two equivalent forms

\[
  R=\frac{B^2J^6}{U^6M}=\frac{I^4G^2J^6}{U^6M}
  \le\frac{I^4E^2h^2XJ^6}{U^6M}.
\]

The disjoint support of \(E\) and \(X\) leaves \(I\) and the displayed step quotient without a sufficient upper bound.

`scalar_obstruction` certifies unbounded scalar data for every integer \(q\ge10\). The other factors in the same arithmetic balances are displayed here.

| Quantity | Value |
| --- | --- |
| \(Z,H,\Delta\) | \(q^{1065},q^{1421},q^{14202}\) |
| \(B=J,h=I,A,N\) | \(q^{10656},q^{5328},q^{8874},q^{17748}\) |
| \(W,P\), product of the nine rectangle minors | \(q^{31950},q^{29820},q^{12786}\) |
| \(s,E,G,U,C,M,X,K,D\) | \(1\) each |

The exact gcd is \(B=J\), with \(J\mid\Delta^2\). Also \(J=h^2\), \(A^3J\mid\Delta^3E\), \(J^2\mid E^2h^6X\), and \(JW=\Delta^3\). The norm packet is \(NC=N\), with norm gcd product \(q^{3546}\) and spread \(q^{10656}\), so \((NC)^2M=Wq^{3546}\). The crossed divisibility reads \(q^{201624}\mid q^{223650}\). There is ample room in the shape cap since \(N^8=q^{141984}\le H^{39}Z^{102}=q^{164049}\). All three distinguished product floors hold. The unconditional power lower bound holds with \(Z^{1421}=H^{1065}\), and \(H^3/Z^4=q^3>600\). Meanwhile \(H^{2130}/Z^{2841}=q^{1065}\) is unbounded. This is a certificate for the scalar constraints and the listed exact balances. Its variables are abstract integers, with no assertion of a grid realizing them.

The earlier residual bounds concern different integers. `WholeSquareMixedResidualHeight.minimum_lower` gives \(2^{22}H^{48}<R_{\rm mix}^9\), and a cap \(R_{\rm mix}\le CH^5\) gives \(2^{22}H^3<C^9\). `WholeSquareJointResidual.beyond_lower` gives \(2^{266}H^{117}<U_{\rm beyond}^{126}\), and \(U_{\rm beyond}^9\le CH^8\) gives \(2^{266}H^5<C^{14}\). A transfer from the crossed numerator to either residual cap remains open. `WholeSquareOmittedGapNumerator.exact_omitted` gives \(N/\gcd(N,H^2)\) for the omitted-gap numerator, so any improvement using it requires a quantitative bridge to the relevant residual or to \(R\).

## The remaining ninth-cell inequality

For the array of roots

\[
\begin{pmatrix}a&b&c\\d&e&f\\u&v&t\end{pmatrix},
\qquad t^3=u^3+c^3-a^3,
\]

the eight known roots fix \(H\) and \(\Delta\) via the first row and column. The ninth entry changes exactly the following factors in the weight defining \(B\)

\[
  D(t)=D_0+(ae-bd)t,\qquad
  K(t)=K_0-(b+d-a-e)t,\qquad
  J(t)=J_0(t-c)(t-f)(t-u)(t-v).
\]

Put \(B(t)=\gcd(\Delta^2,(K(t)D(t))^2J(t))\), and evaluate \(U(t),M(t)\) on the same nine roots. `ninth_pooled_threshold` proves the inequality facing the completion. For \(2H\le t^2\), a sufficient missing strict bound beyond an explicit height is

\[
  256^{16}3^{126}H^{23}B(t)^2J(t)^6 < t^{90}U(t)^6M(t).
\]

It would contradict the pooled threshold at the actual ninth cube root. In the large branch one can use \(16^{16}3^{126} B(t)^8<t^{12}\Gamma(t)\), or the stronger assumption obtained by dropping \(\Gamma(t)\) on the right. A uniform exponent bound on \(R\) at the scales above would also suffice. The open step is an upper estimate for this actual gcd or step quotient evaluated at the positive integral cube root \(t\).

[Lean declarations](../lean/WholeSquareMinimumGapNumerator.lean) · [Pinned audit](../evidence/WholeSquareMinimumGapNumerator.kernel.log)
