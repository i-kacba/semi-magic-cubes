# Conditioned arm correlations and the signed minor arcs

At \(H=\lfloor Z^{1/6}\rfloor\) the signed complementary-arc estimate remains open. The visible repeat diagonals can be removed exactly. The closest possible probe lies strictly above all eight visible roots, and one known large gap modulus removes every nonzero discrepancy in the window. Applying that modulus to the Fejér expansion collapses the widening back to the exact count. There is also a symbolic obstruction to constant-defect families on the archived Euler ellipse in every rational affine direction with rational leading ninth root.

## Removing the visible diagonals

For the fixed distinct anchor \((a,b,d,u)\), use the two independent far pairs \((c,v)\), \((e,w)\) with
\[
 h=b^3-a^3,\quad k=d^3-a^3,\quad
 u^3=a^3+h+k,\quad v^3=c^3+k,\quad w^3=e^3+h.
\]
We have \(a<b<c\), \(a<d<e\), \(d<u<w\), and \(b<u<v\). The missing value is \(F=c^3+e^3-a^3=v^3+w^3-u^3\). All eight visible roots are less than \(2Z\). This is the rectangle representation of the prior additive analysis. [Anchor product and cutoff convention](WholeSquareRarityPrincipalClass.md#a-separate-additive-distribution-problem)

Within any row or column the present cells strictly increase. A repeat between different rows and columns must have indices \((i,j),(i',j')\) with \(i<i'\) and \(j>j'\). The cells \((i,j'),(i,j),(i',j)\) then form an increasing arithmetic progression of values. Three distinct positive cubes cannot form such a progression. Thus the endpoint \((i',j)\) must be the missing \((2,2)\). The only possible visible repeats are the four diagonals
\[
           c^3+i k=e^3+j h,\qquad i,j\in\{0,1\}.
\]
Each gives a partial matching between the two independent far sets. These four matchings are disjoint. Two equalities sharing \(i\) or \(j\) would give \(h=0\) or \(k=0\). The two remaining pairs of equalities would give \(h=k\) or \(h=-k\), excluded by positivity and \(b\ne d\). Accordingly one can subtract the four diagonal sums from each anchored bilinear product after the same Möbius primitivity filter. This preserves all exact completions and removes the visible repeats from the widened statistic as well. [Positive cube progression obstruction](../lean/CubeProgressions.lean)

## Near-window spacing and the gap sieve

Put \(\delta=F-j^3\), where \(Z\le j<2Z\). Assume \(Z\ge3\) and \(|\delta|\le H\). For any positive integer roots \(y>x\), \(y^3-x^3>y^2\). The two fixed far readings give
\[
       e^3>d^3>v^2>c^2,\qquad c^3>b^3>w^2>e^2 .
\]
Since \(F\ge Z^3-H\ge Z^3/2\) and \(F<c^3+e^3\), \(\max(c,e)\ge Z/2\). It follows that \(\min(c,e)^3>Z^2/4\). Thus each of the two opposite visible gaps satisfies
\[
       G=F-v^3=e^3-d^3=w^3-u^3,\qquad
       J=F-w^3=c^3-b^3=v^3-u^3,\qquad
       \min(G,J)^3>Z^4/16.
\]
Both gaps exceed \(H\), so the probe satisfies \(j>\max(v,w)\), the largest of the visible roots. This excludes every cancellation caused by using a visible root as the probe. It also lets us restrict \(c,e\) independently to \(c^3,e^3>Z^2/4\) before forming the signed integral. [Lean gap and probe lemmas](../lean/WholeSquareRaritySignedMinor.lean)

Write \(s=w-u,\ t=j-v\). Each is positive and \(\gcd(s,t)\mid \delta\), by the two integer cube-difference factorizations. If \(s=t\), the absolute defect is exactly \(3s(v-u)(u+v+s)>H\). The same analysis applies to \((v-u,j-w)\). These filters preserve exact completions. A large gcd in either opposite comparison forces a near hit to be exact. [Lean step divisibility and exact equal-step difference](../lean/WholeSquareRaritySignedMinor.lean)

The two visible arm steps of every rectangle opposite the hole also have a product lower bound. For the rectangle based at \(u\), put \(T=v+w-u\). The mixed cube term is
\[
 T^3-F=3(v-u)(w-u)(v+w)>H ,
\]
since both steps are positive integers and \(v,w\gg Z^{2/3}\). It follows that \(T>j\), and \(T^3-j^3>j^2\) by integer cube spacing. Thus
\[
 (v-u)(w-u)>\frac{Z^2-H}{12Z}.
\]
The same calculation applies with anchors \(a,b,d\) and their corresponding pair of visible arms. If both ordinary steps of any one such rectangle are \(O(Z^\theta)\) with fixed \(\theta<1/2\), that entire stratum has no sufficiently large near hit, including exact hits. These four inequalities retain arbitrary asymmetry between the steps. [Lean mixed cube identity and product floor](../lean/WholeSquareRaritySignedMinor.lean)

In fact the independent congruence \(j^3\equiv v^3\bmod G\) removes all nonzero defects in the window. Every exact completion satisfies it, and \(|\delta|\le H<G\) gives the converse. On the Fourier side this amounts to replacing \(V_H(\alpha)\) by its average at the \(G\) shifts \(\alpha+\ell/G\) for \(0\le\ell<G\). Its Fourier coefficients are \(w_H(t)\mathbf 1_{G\mid t}\), with \(w_H(t)=(1-|t|/(H+1))_+\). Since \(G>H\), the resulting kernel is identically one. This exact removal returns the exact cube count at each anchor. It supplies no signed cancellation estimate for the complementary arcs, and a direct congruence analysis has a modulus \(G\) that varies with the other arm. [Lean exact sieve equivalence](../lean/WholeSquareRaritySignedMinor.lean)

## What the conditioned moments control

After imposing the independent size floor, delete the four matchings and apply the Möbius filter on \(\gcd(a,b,c,d,e)\). Let \(B_r(\alpha)\) sum \(e(\alpha(c^3+e^3-a^3))\) over the resulting pairs for an anchor \(r\). Write \(C=|C_r|\), \(E=|E_r|\) for the arm sizes after the independent restrictions and \(M_r\) for the number of retained pairs. Within each set the cube values are more than \(H\) apart. Exact Fourier orthogonality gives a uniform conditioned identity
\[
 \int_0^1 |B_r(\alpha)|^2 V_H(\alpha)\,d\alpha
   =M_r+
    \sum_{\substack{(c,e),(c',e')\ \mathrm{retained}\\
        (c-c')(e-e')<0}}
      w_H(c^3-c'^3+e^3-e'^3).
\]
Two different pairs sharing one arm give zero weight. The same holds when both comparisons go in the same direction. Once \(c,c',e\) are specified, there is at most one \(e'\) whose cube lies within \(H\) of the required difference, since consecutive retained cubes are farther than \(2H\) apart. The symmetric argument gives an off-diagonal bound by \(\min(C^2 E, C E^2)\). Each arm has \(O_\varepsilon(Z^\varepsilon)\) elements by the fixed-gap divisor bound. This controls each fiber, even after deleting the exact diagonal and allowing the remaining arms to have unequal sizes. Summing over anchors introduces the new phase \(e(\alpha(a'^3-a^3))\) and cross terms with unrelated gaps, beyond this conditioned estimate. [Gap-divisor argument](WholeSquareRarityCount.md#bounds-for-the-eight-root-set)

For a global bound, write \(A_Z=\sum_r B_r\), \(M=\sum_r M_r\), and \(\nu(m)\) for the multiplicity of the value \(m\). Uniformly \(\nu(m)\ll_\varepsilon Z^{1+\varepsilon}\) by the fixed-value three-arm projection. The same divisor proof applies when the missing value is slightly outside the actual band, as all five arms are less than \(2Z\). Consequently
\[
 M\ \le\ \int_0^1 |A_Z|^2V_H
   =\sum_{m,m'}\nu(m)\nu(m')w_H(m-m')
   \ \ll_\varepsilon\ (H+1)MZ^{1+\varepsilon}.
\]
On the main arcs of the prior argument the contribution to this energy is at most \(O(M^2(H+1)Q^2Z^{-3})=O_\varepsilon(MZ^{-7/6+\varepsilon})\) for \(Q=\lfloor Z^{1/6}\rfloor\). Thus almost the entire exact diagonal lower bound \(M\) survives on the complementary arcs. Since \(\int |f_Z|^2V_H=Z\) by spacing of the probe cubes, weighted Cauchy–Schwarz only gives \(O_\varepsilon(Z^{7/4+\varepsilon})\) for the signed complementary-arc integral. The direct bound \(O_\varepsilon(Z^{4/3+\varepsilon})\) is stronger, since each candidate can meet at most one probe within \(H\) and the main-arc contribution is \(O_\varepsilon(Z^{-1/6+\varepsilon})\). Neither bound gives decay. The surviving exact energy diagonal and the earlier \(L^1\) obstruction prevent a norm-only approach from delivering the required signed estimate. [Fixed-value bound](WholeSquareRarityCount.md#bounds-for-the-eight-root-set) · [Earlier main-arc and \(L^1\) estimates](WholeSquareRarityPrincipalClass.md)

## Efficient congruencing, decoupling and paucity

Wooley's cubic efficient congruencing theorem bounds \(J_{s,3}(B)\ll_\varepsilon B^{s+\varepsilon}+B^{2s-6+\varepsilon}\). The moment imposes equality of the first, second **and** third power sums. The decoupling theorem of Bourgain–Demeter–Guth uses the full moment curve with those same three frequencies. After the anchor is fixed, the far pair \((c,v)\) has \(v^3-c^3=k\). Its ordinary step \(v-c\) varies over divisors of \(k\), and its quadratic difference varies with the chosen solution. Neither condition enforces equality of lower moments between the two independent far pairs and the probe. Partitioning a cubic sum by its first and second power sums and then using Cauchy can cost \(O(B^3)\) different partitions, so even the diagonal \(J_{3,3}\) estimate gives only \(O(B^{6+\varepsilon})\) for the unrestricted sixth moment by that transfer. The conditioned divisor bound is stronger for the actual far fibers. [Wooley, cubic main conjecture](https://arxiv.org/abs/1401.3150) · [Bourgain–Demeter–Guth, Theorem 1.1 and §4](https://arxiv.org/html/1512.01565v3#S4)

For the global shifted energy coefficient, forgetting the far-arm restrictions projects to
\[
 (c^3+e^3+a'^3)-(c'^3+e'^3+a^3)=m-m'.
\]
The remaining visible roots cost subpower multiplicity by two fixed-gap divisor choices per triple. The unconditional bound \(O_\varepsilon(B^{7/2+\varepsilon})\) for the resulting six-cube shift, from the positive three-cube correlation bound of Brüdern–Wooley, is weaker than \(M B^{1+\varepsilon}\) already proved for the conditioned projection at each shift. Their higher-correlation theorem deals with independent forms in **unrestricted** three-cube representations and has no such sparse rectangular conditioning. Even \(O(B^{3+\varepsilon})\) on this projection would be weaker. The six-cube paucity asymptotic of Browning–Glas–Wang, Theorem 1.3, works over \(\mathbb F_q[t]\) with ratio hypotheses and includes a bulk term of order \(B^3\). Its linear exceptional spaces give no count for the signed, rectangle-conditioned integer integral. [Brüdern–Wooley, equation (1.3) and Theorem 1.1](https://arxiv.org/html/1404.3846v2#S1) · [Browning–Glas–Wang, Theorem 1.3](https://arxiv.org/html/2408.03668#S1)

## A symbolic test of the constant-defect construction

There is no growing primitive eight-root family along a fixed projective anchor on a rational parameter line. In that case divide by the common projective scale. Each far pair then gives a rational map from the parameter line to a fixed smooth cubic \(y^3-x^3=Dz^3\) with \(D\ne0\), hence is constant by Riemann–Hurwitz. In particular this rules out nonconstant eight-root families with all eight coordinates affine-linear in the same parameter: the anchor image would be a line on the Fermat cubic surface, whose geometric lines lie outside the positive distinct chamber, or a point. [Anchor line exclusion](WholeSquareDeterminantCount.md) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

A fixed integral affine parameter line in a binary quadratic eight-root family has visible root height comparable to \(n^2\) on an unbounded physical ray, if its leading root vector is nonzero and the content stays bounded. Write its raw missing value as \(F(n)\), a degree-six polynomial, and suppose its positive leading ninth root is rational. The polynomial part \(T(n)\) of the expansion \(F(n)^{1/3}\) has degree two and rational coefficients, with remainder \(O(n^{-1})\). If integers \(j_n\) have \(|F(n)-j_n^3|=O(n^{1/3})\) along an unbounded sequence, the cube-difference factorization gives \(j_n-F(n)^{1/3}=O(n^{-11/3})\). Because \(T(n)\) has a fixed denominator, \(j_n=T(n)\) for all sufficiently large terms of the sequence. Hence the polynomial \(F-T^3\) must be constant. The same reduction works with bounded varying content: rescale the probe back to the raw polynomial frame and absorb the bounded content into the constants. For the archived Euler ellipse, the common root content on a nonconstant affine parameter line is bounded. The two anchor binary quadratics have nonzero resultant, and the gcd of the two affine parameter coordinates divides the fixed determinant of the direction and translation vectors. [Root polynomials and content argument](WholeSquareRarityCount.md#structural-loci-and-comparison-with-published-bounds)

On that ellipse it suffices to rule out the binary identity \(F_6=G_2^3+D L_1^6\) over \(\mathbb Q\), with a quadratic \(G_2\), a nonzero linear \(L_1\) and any constant \(D\). An invertible affine chart on the parameter line is an invertible homogeneous binary change of coordinates, so a constant raw discrepancy would produce this identity. In the archived raw frame the reduction modulo 5 is
\[
  \overline F_6=2S^3-R^3,\qquad
  S=X^2+2XY,\qquad R=3X^2+3XY+Y^2 .
\]
It is squarefree. Indeed \(S,R\) have no shared projective zero and the three quadratic factors \(R-\lambda S\), \(\lambda^3=2\), have discriminants \(4\lambda^2-8\lambda-3\). At \(\lambda=3\) this is nonzero, and at the two other roots the discriminant differs from \(4(\lambda^2+3\lambda+4)\) by 1 modulo 5. [Archived coefficients and squarefree reduction](WholeSquareBandBranchSupport.md#exact-ninth-roots-on-the-ellipse)

Reduction of a rational decomposition is legitimate here. Scale \(L_1\) to be primitive over \(\mathbb Z_5\), and use an integral unimodular basis with \(Y=L_1\). If \(G_2=aY^2+bXY+cX^2\) has negative minimum coefficient valuation \(k\), integrality forces \(\nu_5(D)=3k\) and the first reduced cancellation forces the leading reduction of \(5^{-k}G_2\) to be proportional to \(Y^2\). Thus \(\nu_5(a)=k\). The integral coefficients \(3a^2b\) and \(3a^2c+3ab^2\) force \(\nu_5(b),\nu_5(c)\ge-2k>0\). Every coefficient of \(X^iY^{6-i}\) for \(i\ge3\) then vanishes modulo 5. This would give a repeated factor \(Y^4\) of the squarefree reduction. Therefore \(G_2\) is integral and so is \(D\).

Modulo 5 write \(D=d^3\) and \(T=dL_1^2\), so a decomposition would give \(F_6=G_2^3+T^3\). With \(U=R-3S=Y(2X+Y)\), the two rational branch points are \((1,0)\), \((2,1)\). Cubing is bijective over \(\mathbb F_5\), so \(G_2+T\) vanishes there and equals \(tU\) for some \(t\). At these points
\[
 \frac{F_6}{U}=-27S^2
       \quad\text{takes respectively the values }3,\ 2.
\]
Here \(F_6/U\) denotes the polynomial quotient before evaluation. But \(F_6=G_2^3+T^3\) would give \(F_6/U=3tT^2\) there. Nonzero fourth powers in \(\mathbb F_5\) all equal 1, so if both values are nonzero then \(T^2=d^2 L_1^4=d^2\) at both points. This contradiction rules out the constant-defect identity over \(\mathbb Q\). Lean checks the equivalent incompatibility of the two directional derivative values 1 and 4. [Lean mod-five obstruction](../lean/WholeSquareRaritySignedMinor.lean)

There is a necessary automorphism test for other fixed Euler fibres. In an affine coordinate with \(L_1\) at infinity, a decomposition of a squarefree sextic by \(G_2^3+D L_1^6\) makes the branch polynomial a cubic in a quadratic polynomial. The latter must have degree two, since otherwise the branch form is divisible by \(L_1^3\). Reflection about the quadratic's vertex gives a rational involution of the branch set with two rational fixed points. In contrast, the natural involution on the parameter conic of the fixed-\(m\) Euler fibre is \(y\mapsto-y\), where \(3y^2=3m^3 z^2+m^3-1\). Its two fixed points are \(y=0\) in the affine chart. A rational fixed point would give \((1/m)^3=1+3z^2\), forcing \(z=0\) and \(m=1\) by the rational cube progression theorem. This value is excluded on the physical fibre. A constant-defect decomposition on any physical fixed fibre therefore requires an extra rational branch involution. Uniqueness of the natural involution across the varying fibres remains open. [Euler fibre model](WholeSquareEulerCubicSurface.md#both-rulings-of-the-product-base) · [Cube progression reduction](../lean/CubeProgressions.lean#L315) · [Scope of the known involution](witness_search.md)

The mod-five certificate excludes an unbounded small-discrepancy sequence on rational-leading affine rays of the archived ellipse. Irrational leading roots, other parameter paths, and families outside this test remain open. No unbounded actual small-defect family is established here. The exact centered signed statistic still needs a bound across distinct surviving anchors.

Lean verifies nine declarations for the integer gap, probe and product bounds, the exact gap sieve, the two step relations, the disjoint visible matchings, the mod-five derivative incompatibility and the natural involution's fixed-point constraint. The arc estimates, binary sextic reduction and affine-ray transfer are written arguments. [Pinned Lean 4.33.1, SHA-256 and axiom output](../evidence/WholeSquareRaritySignedMinor.kernel.log)
