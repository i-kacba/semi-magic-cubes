# Coupled quadratic norms on the nine rectangles

Let \(Z=g_{22}\) on a sorted positive primitive root grid, with eighteen ordinary steps, six positive cube gaps, and gap product \(\Delta\). Let \(W\) be the product of the eighteen axial quadratic norms \(Q(x,y)=x^2+xy+y^2\). For each gap let \(u\) be the gcd of its three ordinary steps and \(n\) the gcd of its three norms. Write \(U=\prod u\), \(G=\prod n\), and \(F=\prod n^2(l/c)\) using the step lcm \(l\) and valuation median \(c\) from the exact numerator balance. Let \(N=N_1\) and \(C=\gcd(F,U(K\det g)^2)\). The existing balance gives
\[
 F=NC,\qquad F^2 M=WG,\qquad F\Delta=WU,\qquad M=\prod(c/u).
\]
The third equality follows from \(J W=\Delta^3\) and \(\Delta^2U=JF\), where \(J\) is the product of the eighteen ordinary steps. [Median identities](../lean/WholeSquareNumeratorNormMedian.lean) · [Exact numerator](../lean/WholeSquareNumeratorNormSaving.lean) · [Crossed product identities](../lean/WholeSquareCrossNormHeight.lean)

For a rectangle \((a,b;c,d)\) put \(X=ad-bc\), \(Y=ac-bd\), \(L=ab-cd\), \(H=b^3-a^3\), \(V=c^3-a^3\) and \(S=a^3+d^3\). Then
\[
\begin{aligned}
 XY &=Q(a,b)cd-Q(c,d)ab,\\
 XL &=Q(a,c)bd-Q(b,d)ac,\\
 XQ(ad,bc)&=-HV,\quad
 YQ(ac,bd)=-HS,\quad LQ(ab,cd)=-VS .
\end{aligned}
\]
If \(r,s\) are the depths of the common horizontal and vertical norm divisors, the first two equations give \(p^{r+s}\mid X^2 YL\) at every prime. At \(p\ne3\) with \(ad\) a unit, either \(X\) is a unit and the two depths go to \(Y,L\), or \(p\mid X\) and \(Q(ad,bc)\) is a unit. In the latter case \(X\) carries the sum of the **cube-gap** depths, which can be unequal. Thus \(p^{r+s}\mid XYL\). The nine rectangles each see one pair of gaps. Each of the six gaps occurs three times, so their product captures three times the sum of the six norm depths. The product over any finite set of unit primes follows by coprimality. [Lean](../lean/WholeSquareCrossNormCoupling.lean)

## Subtracting the ordinary steps and using the size of the complementary norms

Put \(A=\prod_{\mathrm{rect}}|X|\) and \(P=\prod_{\mathrm{rect}}Q(ad,bc)\). Positivity and the cube identities give \(X<0\) in the sorted orientation and \(AP=\Delta^3\). Fix a prime \(p\). Write \(e_H,e_V\) for the depths of the two gap-wise step gcds belonging to a rectangle. Define its surplus \(x=v_p(X)-e_H-e_V\).

**Ordinary step credit at every prime.** With \(f=\min(v_p(a),v_p(b))\), \(k=\min(v_p(c),v_p(d))\) we have
\[
 v_p(X)\ge e_V+\max(f,k).
\]
Indeed \(X=a(d-b)-b(c-a)=c(d-b)-d(c-a)\). The transposed estimate holds as well. If these estimates fail to certify \(x\ge0\), both horizontal pair contents are below \(e_H\), and both vertical pair contents are below \(e_V\). A step of greater depth than the smaller root valuation forces both endpoints to have that same smaller valuation. Hence all four roots have one depth \(f\), and after division by \(p^f\) they are congruent units. For repeated unit residues the norm has exact depth \(\epsilon=1\) at \(3\) and \(0\) otherwise. This follows from \(Q(a,b)\equiv3a^2\bmod p\) and, at \(3\), \(Q(a,a+3d)=3(a^2+3ad+3d^2)\). Apply the normalized identity \(XQ(ad,bc)=-HV\): the two normalized cube gaps have depths at least \(e_H-f+\epsilon\) and \(e_V-f+\epsilon\), while the normalized \(Q(ad,bc)\) has depth \(\epsilon\). Restoring the factor \(p^{2f}\) gives \(x\ge0\).

**Reduced norm credit at \(p\ne3\).** Fix a horizontal gap, putting \(e=v_p(u)\) and \(b=(v_p(n)-2e)_+\). The vertical proof is its transpose. If \(b=0\) the ordinary credit suffices. Otherwise every one of the three parallel pairs has root content \(f_j\ge e\). If a pair had \(f_j<e\), its normalized roots would be congruent units and its original norm would have depth \(2f_j<2e\). Put \(t_j=f_j-e\). For each rectangle crossing these two pairs \(j,k\), the elementary bound above gives \(x_{jk}\ge\max(t_j,t_k)\).

Suppose the three surpluses sum to less than \(b\). Each \(t_j\) occurs in two boxes, so \(2t_j<b\) for all \(j\). Divide each pair by its own \(p^{f_j}\). Its normalized norm has positive depth at least \(b-2t_j\), and at least one root is a unit. Both are then units because \(Q(x,y)\equiv y^2\) if \(x\equiv0\bmod p\). The normalized ratio of the two roots is one of the two roots of \(r^2+r+1\) modulo \(p\), so two of the three ratios coincide. Equivalently, the product of the three normalized minors belongs to the ideal of the three normalized quadratic norms. For the chosen pair write the normalized roots as \((A_0,B_0;C_0,D_0)\), and let \(t=\max(t_j,t_k)\), \(s=e_V\). Then
\[
 A_0^2Q(C_0,D_0)-C_0^2Q(A_0,B_0)
 =(A_0D_0-B_0C_0)(A_0C_0+A_0D_0+B_0C_0).
\]
The second factor is a unit since the ratios agree and \(1+2r\) cannot vanish at a root of \(r^2+r+1\) in characteristic other than \(3\). Thus the normalized minor has depth at least \(b-2t\).

If \(s\le\min(f_j,f_k)\), restore \(p^{f_j+f_k}\). The surplus in this box is at least \(f_j+f_k+b-2t-e-s\ge b-t\). If \(s>\min(f_j,f_k)\), the perpendicular steps force \(f_j=f_k=f\). Now all four roots were divided by the same \(p^f\), so cube additivity is preserved. The normalized horizontal cube gap has depth at least \(b-2t\), and the normalized vertical gap has depth at least \(s-f\). The repeated phase makes \(Q(A_0D_0,B_0C_0)\) a unit, so the normalized minor carries the sum of these depths. Restoring \(p^{2f}\) again gives surplus at least \(b-t\). A second rectangle touching the pair with \(t_j=t\) or \(t_k=t\) has surplus at least \(t\). This contradicts the assumed sum. Consequently the three surpluses on one gap pay its full reduced norm depth \(b\).

Define \(B\) by \(v_p(B)=\sum_{\text{six gaps}}(v_p(n)-2v_p(u))_+\) at \(p\ne3\), and \(v_3(B)=0\). Summing the line estimates uses each rectangle twice. The ordinary step credit uses each gap three times. Thus \(U^6 B\mid A^2\), including at \(3\). The exact balance gives \(N^2 M\mid W B\). At \(p\ne3\) where \(v_p(N)>0\), the identity \(F=NC\) implies \(v_p(C)<v_p(F)\). Since \(C\) is the gcd with \(U(K\det g)^2\), we have \(v_p(C)\ge v_p(U)\), hence \(v_p(G)\le2v_p(C)+v_p(B)\). When \(v_p(N)=0\), we have \(v_p(G)\le v_p(F)=v_p(C)\), since \(G\mid F\). This includes \(3\) on a primitive grid. Substitute this bound in the identity \(N^2C^2M=WG\). [Ramified proof](../lean/WholeSquareRamifiedNumerator.lean)

Multiply \(U^6B\mid A^2\) by \(F^6P^2\). Its right side is \(F^6\Delta^6=(WU)^6\). Cancel \(U^6\) to obtain \(F^6 BP^2\mid W^6\). Multiplying by \(N^2M\mid WB\) and cancelling \(B\) gives
\[
 N^8 C^6 M P^2\mid W^7.
\]
At the real place use \(Q(x,y)\le3y^2\) for positive \(x\le y\) and \(Q(ad,bc)\ge(bc)^2\). At \(g_{ij}\), with indices \(i,j=0,1,2\), the former bound contributes exponent \(2(i+j)\) to the envelope for \(W\). The latter contributes exponent \(4(i+j-ij)\) to the lower bound for \(P\). The remaining exponent in \(W^7/P^2\) is \(6(i+j)+8ij\), nonnegative at every cell and totalling \(180\). Therefore
\[
 \boxed{N^8 C^6 M\le3^{126}Z^{180}}.
\]
This improves the previous \(239/10\) exponent to \(45/2\) on all positive primitive sorted grids, including without a lower bound on \(g_{00}/Z\). The existing lower bound \(16Z^8<N\) gives \(16^8 C^6 M<3^{126}Z^{116}\). Thus a uniform \(Z^{117}\le L C^6 M\) would give \(16^8 Z<3^{126}L\). The crossed budget alone still leaves the eighth-degree threshold open. [Previous upper and lower bounds](WholeSquareNumeratorNormMedian.md) · [Height conversion](../lean/WholeSquareCrossNormHeight.lean) · [Global budget](../lean/WholeSquareCrossNormNumerator.lean)

The shared verification machine slot checked the local prime budgets, the global divisibility, both height estimates, and the sparse controls with Lean 4.33.1. The audit records the pins, source SHA-256 digests and `#print axioms` output. [Pinned audit](../evidence/WholeSquareCrossNormCoupling.kernel.log)

## Sparse unit controls for the raw phase budget

At \(43\), use the positive additive values with base row \((11,35,1)\) and row offsets \(0,t,96+43t\), where \(t=43^s\), \(s>0\). The root residues are
\[
 (17,41,6;\quad 16,31,1;\quad 24,32,17).
\]
All values have exact unit \(43\)-adic roots by simple-root lifting. The root determinant and the mixed minor are units. Only the gap between the first two rows is divisible by \(43\), at depth \(s\). Its three representations have ratio phases \((w,w,w^2)\) for \(w=6\). All steps are units and each of the three norms has depth \(s\), giving numerator depth \(2s\). One shared minor carries that gap and the two reciprocal readings carry it at the other two boxes. Replacing \(16\) by \(17\) in the residue table gives phases \((1,w,w^2)\). Then one ordinary step has depth \(s\), the norm depths are \((0,s,s)\), and the numerator depth is \(s\), with no shared minor hit. These are local unit controls on additive cube values. [Lean residue and lift checks](../lean/WholeSquareCrossNormSparse.lean)

The raw upper capacities on the nine \(X,Y,L\) and complementary \(Q(ad,bc)\) leave room for the previous \(239/10\) exponent. In units of \(\log Z/40\), put \(n\)-weights \((78,80,78)\) on each axis. Distribute each over the three choices of repeated pair in the first sparse phase using \((26,26,26)\) and \((26,27,27)\). On each adjacent gap add a second-phase weight \(1\) for each possible position of the ordinary step. The resulting eighteen norm weights are all \(80\), the sum of \(n\)-weights is \(472\), and the numerator weight is \(956\). Every single minor stays at or below \(80\), and every complementary quadratic norm at or below \(160\). The previous one-axis condition on the quotients of the norms is saturated in exponent on both axes. This calculation uses upper capacities only. It has no Archimedean lower bound on the complementary norms, which is the extra information in the improved bound above. The exponent assignment is a relaxation and gives no integer grid. [Lean exponent certificate](../lean/WholeSquareCrossNormSparse.lean)
