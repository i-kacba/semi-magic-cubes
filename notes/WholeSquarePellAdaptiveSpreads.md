# Adaptive Pell gates and normalized spreads

For an ordered column pair \(j<l\), the three ordinary differences \(g_{il}-g_{ij}\) strictly decrease with \(i\). Write them in increasing order as \(da<db<dc\), where \(d\) is their gcd. Write \(s=c-a\) for the normalized spread. The three row pairs are defined by transposition. Thus the same statements apply to all six axial cube gaps.

## Height from four normalized spreads

Let \(d_0,d_1\) be the horizontal adjacent step contents and \(e_0,e_1\) their vertical analogues. Let \(S_0,S_1,T_0,T_1\) denote the corresponding normalized spreads and put
\[
 P=S_0S_1T_0T_1,\qquad h=\gcd(d_0,d_1,e_0,e_1),\qquad S=g_{02}+g_{20}-g_{00}-g_{22}.
\]
The two additional outer spreads both equal \(S\) before normalization. Let \(M_{ij}=g_{i,j+1}+g_{i+1,j}-g_{ij}-g_{i+1,j+1}\) for \(0\le i,j\le1\). These four positive integers have column sums \(d_jS_j\) and row sums \(e_iT_i\). Also \(d_j,e_i\mid M_{ij}\).

Take \(u=M_{00}/e_0,\ v=M_{01}/d_1,\ w=M_{10}/e_1\). Then \(k=uvw\le T_0S_1T_1\). We have \(d_0\mid k e_0,k e_1\), by the first and third entries used to define \(k\). We also have \(d_0\mid k d_1\), because \(k d_1=u w M_{01}\), \(e_0\mid M_{01}\), and \(u e_0=M_{00}\). Bézout now gives \(d_0\mid kh\), and hence \(d_0 S_0\le Ph\). Interchanging columns gives \(d_1S_1\le Ph\), so \(S\le 2Ph\).

For a primitive grid, \(h\) divides every ordinary increment in both directions. The cubic rectangle identity and primitivity give \(h^2\mid M_{ij}\). In particular \(2h^2\le d_0 S_0\le Ph\), so \(2h\le P\), and the shared minor \(K=M_{00}M_{11}-M_{01}M_{10}\) is divisible by \(h^4\). The existing weighted estimate gives
\[
 36 Z^2 h^4\le 36 Z^2 K <1460^2 S^6.
\]
Combining the inequalities gives **\(3Z<2920P^4\)**. In particular a bound on the product of all six normalized spreads suffices too, since the two outer normalized spreads are positive integers. A uniform power saving \(P=O(Z^{1/4-\varepsilon})\) for primitive grids would bound their height. For an arbitrary sorted grid, dividing by the common root scale preserves every normalized spread and applies the same estimate to the primitive height. [Lean height and scaling](../lean/WholeSquarePellAdaptiveSpreads.lean) · [Root-step product](../lean/WholeSquareRootStepProduct.lean) · [Weighted minor inequality](../lean/WholeSquareCubicMixedHeight.lean)

## Selecting a strip

A repeated square class in any triplet gives \(Z^4<(dc)^{21}\) by the earlier difference-of-squares lemma. For any strip satisfying \(1089s^{15}\le a\), the explicit simultaneous approximation bound specialized from Bennett gives
\[
 Z < 130^8 d^{17}c^{32}s^{32}.
\]
The same gate applies after dividing the step sizes by their gcd even if the roots of the strip have no such common divisor. In fact if \(U_r\) is the corresponding sum of roots, then \(4H=3drU_r^2+d^3r^3\). With \(q=aU_a\), both errors obey
\[
 q^2\left|\sqrt{r/a}-\frac{rU_r}{q}\right|
 \le d^2c^3s,\qquad r=b,c.
\]
Indeed the difference of the squares, multiplied by \(q^2\), is \(d^2r(r^3-a^3)/3\le d^2c^3s\), and \(\sqrt{r/a}\ge1\). The approximation bound has amplitude \(130as^3\) and denominator exponent \(7/4\). Multiplying by the error estimate gives \(q<130^4d^8c^{16}s^{16}\). Finally \(Z<H\le dq^2\). The Lean transfer takes the fourth-power specialization of Bennett's theorem as the explicit input `NearSquareInput`. [Bennett 1998, Theorem 3.2](https://doi.org/10.1515/crll.1998.049) · [Dujella, Lemma 15](https://web.math.pmf.unizg.hr/~duje/pdf/finit.pdf#page=25) · [Gate and repeated square classes](../lean/WholeSquarePellAdaptiveSpreadsGate.lean)

An outer horizontal gate also gives an unconditional perpendicular width estimate \(1089s^{14}(g_{20}-g_{00})<Z+S\). Its smallest raw step is at least \(1089S s^{14}\), and the outside rectangle bounds the product of the top and left widths by \(S(Z+S)\). If both outer gates hold, the two perpendicular estimates give \(2Z\le3g_{00}\). The shallow-grid minor bound \(ZK<1460S^3\) then yields \(Zh<11680P^3\) from \(h^4\mid K\) and \(S\le2Ph\). Consequently \(Z<11680P^3\) in this branch, independently of the external approximation estimate. [Perpendicular width and shallow-case transfer](../lean/WholeSquarePellAdaptiveSpreadsShallow.lean) · [Shallow minor bound](../lean/WholeSquareShallowMixed.lean)

## Failed gates and the ninth corner

A failed gate gives \(da<1089d s^{15}\) and \(dc<1090d s^{15}\). The raw spread \(ds\) is the sum of the two perpendicular curvature differences
\[
 C_i=(g_{il}-g_{ij})-(g_{i+1,l}-g_{i+1,j}),\qquad i=0,1 .
\]
Each satisfies
\[
 6\le C_i,\qquad da\, (g_{i+1,j}-g_{ij}) < 2Z C_i .
\]
The second inequality follows by bounding the product of the starting edges of that rectangle by its curvature times \(g_{il}+g_{i+1,j}-g_{ij}\le 2Z\). These are separate bounds in the physical perpendicular widths, also valid after transposition. If all gates fail, the two outer choices give, on each axis,
\[
 3Z < (1090d s^{15})^3.
\]
This follows from the earlier cubic height bound for the full top-row or left-column ordinary step. The two inequalities quantify the necessary growth when the two outer normalized gates fail.

Put \(R_1=M_{01}+M_{11}\) and \(C_1'=M_{10}+M_{11}\). The same corner gives \(K=S M_{11}-R_1 C_1'\). For horizontal and vertical outer contents \(d,e\), respectively, \(d\) divides \(C_1'\) and \(e\) divides \(R_1\). Therefore \(\gcd(S,de)\mid K\), in addition to the adjacent content credit \(h^4\mid K\). Holding the eight other roots fixed, changing the ninth root by \(t\) changes \(K\) by \(-M_{00}t\). The required integral minor is evaluated at the actual ninth cube root. [Curvature, gate failure, and minor identities in Lean](../lean/WholeSquarePellAdaptiveSpreadsGate.lean)

The resulting height bound is uniform in the product \(P\), including the case with all six gates failed and three distinct square classes on every strip. Bounding \(P\) below the critical \(Z^{1/4}\) scale, or forcing a gate whose height expression is bounded by an absolute constant, remains open. The failed-gate inequalities and the available minor divisibilities provide necessary conditions for this remaining case. [Pinned compiler, SHA-256, and axiom output](../evidence/WholeSquarePellAdaptiveSpreads.kernel.log)
