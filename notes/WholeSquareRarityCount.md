# A deterministic cubic sieve for the four closures

Write \(N_{\rm prim}(Z,2Z)\) for the number of sorted positive distinct primitive root grids with maximum in \([Z,2Z)\), for integers \(Z\ge2\). The best all-height bound below is \(O_\varepsilon(Z^{4/3+\varepsilon})\). At a fixed candidate value the bound is \(O_\varepsilon(Z^{1+\varepsilon})\), even before enforcing the last cube, with a shorter-side refinement. A single bound on the positive off-diagonal second moment at primes of size \(Z^{3/2}\) would imply eventual dyadic emptiness. That moment remains open.

## One cross, four common conditions

Let the five roots on the first row and column be \((a,b,c;d,e)\), with \(0<a<b<c\) and \(0<a<d<e\). Take the four interior candidate values in order \(11,12,21,22\):
\[
 b^3+d^3-a^3,\quad c^3+d^3-a^3,\quad
 b^3+e^3-a^3,\quad F=c^3+e^3-a^3 .
\]
They are entries of one additive table. Every candidate cell is positive and the maximum is \(F\). Keep only crosses with all nine cube values distinct, \(Z^3\le F<(2Z)^3\), and \(\gcd(a,b,c,d,e)=1\). This last filter is exact. A prime dividing all five roots divides all nine cube values to at least its third power. Whenever the other roots exist, it divides all of them. The reverse implication uses the five actual arm entries.

Each closure contributes its integer cube indicator, and the sum of the **product** of the four indicators over these crosses equals \(N_{\rm prim}(Z,2Z)\). Strict cube monotonicity makes each completed grid unique. Let \(S_Z\) be the crosses satisfying the first three closures, and write \(M_Z=|S_Z|\). On \(S_Z\) the sum is just \(\sum_{s\in S_Z}\mathbf1_{F(s)\ \text{an integer cube}}\). These statements also hold after restricting a cross to any specified subset. All root coordinates used to define \(S_Z\) are less than \(2Z\). [Lean equivalence and primitive filter](../lean/WholeSquareRarityCount.lean)

## Bounds for the eight-root set

Fix \(u=x_{11}\) and the anchor rectangle \((a,b,d,u)\), and put \(h=b^3-a^3,\ k=d^3-a^3\). The pairs \((e,x_{21})\) and \((c,x_{12})\) have gaps \(h,k\), respectively. For a positive integral pair \((v,v+t)\) of gap \(g\), \(t\mid g\) and \(g=t(3v^2+3vt+t^2)\). Each positive divisor \(t\) determines at most one \(v\). The eight-root candidates thus have the same \(\tau(h)\tau(k)\) majorant per anchor as the nine-root grids. The anchor lies off the 27 lines of the Fermat cubic surface. Heath-Brown's \(O_\varepsilon(B^{4/3+\varepsilon})\) bound applies because the surface is smooth and has three rational coplanar lines. Summing over the common content of the rectangle costs a convergent sum and does not impose rectangle primitivity. Uniformly for \(2\le U\le 2Z\),
\[
 \#\{s\in S_Z:x_{11}\le U\}\ll_\varepsilon U^{4/3+\varepsilon}.
\]
Indeed \(x_{11}\) is the largest anchor root and \(h,k<U^3\), so the divisor losses can be absorbed in \(U^\varepsilon\). In particular \(M_Z\ll_\varepsilon Z^{4/3+\varepsilon}\). [Anchor reconstruction and original count](WholeSquareDeterminantCount.md) · [Heath-Brown, Acta Arith. 79, pp. 17–30](https://doi.org/10.4064/aa-79-1-17-30)

There is an elementary limit to this imbalance. If \(y>x>0\) are integers, \(y^3-x^3=(y-x)(y^2+yx+x^2)>y^2\). Apply this to the two far pairs. Then \(e^2<h\), \(c^2<k\), and \(Z^3\le F< h^{3/2}+k^{3/2}<2U^{9/2}\). In particular \(Z^6<4U^9\). An anchor bound \(U\ll Z^\theta\) at any fixed \(\theta<2/3\) gives an absolute cutoff on that stratum. The estimates use the actual arm sizes and allow the remaining coordinates to range up to \(2Z\).

A second projection gives a uniform bound when \(F=m\) is fixed, for any integer \(m\) in the window. The triple \((a,c,e)\) satisfies
\[
 c^3+e^3-a^3=m .
\]
Fix \(a\). The sum \(s=c+e\) divides \(m+a^3\), and the product \(ce=(s^3-m-a^3)/(3s)\) determines the two roots up to order. Fixing \(c\) or \(e\) instead leaves a positive cube difference and uses the gap bound. Given the triple, the two positive gaps \(c^3-a^3\) and \(e^3-a^3\) determine the choices of \((d,x_{12})\) and \((b,x_{21})\) with the same divisor bound. The cube \(x_{11}^3\) is then determined. If \(a,c,e\) are restricted to sets of \(L_a,L_c,L_e\) possible roots, this proves
\[
 \#\{s\in S_Z:F(s)=m\text{ with those restrictions}\}
       \ll_\varepsilon \min(L_a,L_c,L_e)Z^\varepsilon.
\]
For \(H\) possible maximum roots the grid count is \(O_\varepsilon(\min(Z^{4/3+\varepsilon},\,H Z^{1+\varepsilon}))\), with the corresponding shorter-side improvement. This extends the earlier fixed-height bound to arbitrary ninth values. The affine cubic surface in this projection is geometrically integral and noncylindrical, since its leading ternary cubic is smooth and irreducible. The uniform cubic case of Cluckers–Dèbes–Hendel–Nguyen–Vermeulen, Theorem 1.5 and Proposition 3.1, gives the exponent \(2/\sqrt{3}\) for the three-variable surface, as does Vermeulen's Theorem 1.2 with an \(\varepsilon\) loss. The source TeX includes the square root, which the text-only rendering drops. The elementary divisor bound is stronger on this projection. [Affine theorem, Theorem 1.5 and Proposition 3.1](https://arxiv.org/html/2311.16871#S3.SS1) · [Vermeulen, Theorem 1.2](https://arxiv.org/html/2311.05433#S1) · [Earlier exact-height count](../lean/WholeSquareHeightCorner.lean)

For a positive cube-free integer \(\kappa\), let \(W_Z(\kappa)\) count the crosses with \(F=\kappa t^3\), \(t\in\mathbb Z_{>0}\). This is an exact multiplicity, including repeated values. There are fewer than \(2Z/\kappa^{1/3}\) possible positive \(t\), and hence
\[
 W_Z(\kappa)\ll_\varepsilon
 \min\bigl(M_Z,\ Z^{2+\varepsilon}\kappa^{-1/3}\bigr).
\]
In particular a large kernel \(\kappa\ge Z^{2+\xi}\) saves \(Z^{\xi/3}\) against the global exponent in each individual class. This has no implication of small multiplicity at small kernels.

## A second moment with an explicit error threshold

Take \(P>2Z\), let \(Q(P)=\{P<p\le2P:p\equiv1\bmod3,\ p\text{ prime}\}\), and let \(K=|Q(P)|>0\). Use the same real score for either choice of cubic character:
\[
 c_p(m)=\operatorname{Re}\chi_p(m)=
 \begin{cases}
  1 & m\text{ is a nonzero cube modulo }p,\\
  -1/2 & m\text{ is a noncube modulo }p,\\
  0 & p\mid m .
 \end{cases}
\]
Equivalently \(c_p(m)=(\#\{x\in\mathbb F_p:x^3=m\}-1)/2\). If \(F(s)\) closes, its root is less than \(2Z\), so every \(c_p(F(s))=1\). For any candidate \(F=\kappa t^3\) we also have \(t<2Z\), hence \(c_p(F)=c_p(\kappa)\). No estimate for the primes dividing \(F\) is needed.

Define one nonnegative dispersion
\[
 {\cal D}_Z(P)=\sum_{\kappa} W_Z(\kappa)
 \left[
       \left(\sum_{p\in Q(P)}c_p(\kappa)\right)^2
                  -\sum_{p\in Q(P)}c_p(\kappa)^2
 \right]_+ .
\]
Here \([u]_+=\max(u,0)\), and the sum is over the occupied kernels. Expanding the second moment and bounding the diagonal by \(K M_Z\) gives
\[
 N_{\rm prim}(Z,2Z)\le \frac{M_Z}{K}+
          \frac{{\cal D}_Z(P)}{K^2}. \tag{1}
\]
Taking the positive part after summing each candidate's products allows cancellation between prime pairs for that candidate. It also makes the bound monotone under restriction of the candidate set, and additive over disjoint subsets of crosses. It avoids requiring very small absolute character sums separately at every modulus \(pq\). [Finite second moment, majorant and cutoff in Lean](../lean/WholeSquareRarityCount.lean)

One sufficient estimate is the following. Fix \(\beta>4/3\), take \(P=Z^\beta\), and suppose that for every \(\varepsilon>0\) there are \(A_\varepsilon,B_\varepsilon\) such that, **for every integer** \(Z\ge B_\varepsilon\),
\[
            {\cal D}_Z(Z^\beta) \le A_\varepsilon\, M_Z K\, Z^\varepsilon. \tag{2}
\]
By the prime number theorem in the fixed progression \(1\bmod3\), \(K\asymp P/\log P\). With the unconditional bound for \(M_Z\), (1) is \(O_\eta(Z^{4/3-\beta+\eta})\) for each \(\eta>0\), absorbing the logarithm and both losses into \(\eta\). At \(\beta=3/2\) every \(\eta<1/6\) suffices. For a stratum with \(x_{11}\le Z^\theta\) the same argument uses \(\beta>\max(1,4\theta/3)\) to also keep \(P>2Z\). The critical full-box power from this diagonal is \(4/3\), where the supplied bounds do not give decay. More generally (1) can use any uniform \(o(K^2)\) bound for its dispersion once \(M_Z=o(K)\).

This estimates weighted fluctuations of a finite collection of residue characters. In particular, setting \(W_Z(1)=0\) leaves terms from every other cube-free class with positive excess, with possibly large multiplicities. For example, on any fixed finite split-prime list, CRT gives positive noncube classes with every score equal to \(1\): take \(m\equiv1\) at the list and impose \(m\equiv\ell\bmod\ell^2\) at a different prime \(\ell\), then take the cube-free kernel. They contribute \(K(K-1)\) per occurrence even though they never close. This example concerns finite local data and does not assert such bias occurs for physical candidates at the growing scale \(P=Z^\beta\). The estimate in (2) requires genuinely additional uniform control on the local data, including all noncube classes that occur, with a prescribed prime range. There is no random sampling of grids or survival probability in (1).

An upper bound \(C Z^{-\delta}\) from (1), valid above an effective \(B\), would ensure emptiness at every integer \(Z>\max(B,C^{1/\delta})\). Since any maximum \(n\) lies in the band beginning at \(Z=n\), this gives a global height cutoff. With ineffective constants it only gives finiteness. Even an effective cutoff alone leaves heights below it to deal with. The unconditional estimates here give neither type of global cutoff.

## What elementary local and moment estimates buy

Use the five value variables \(A_i,B_j\) on the additive space, with one additive gauge fixed. The nine linear forms \(A_i+B_j\) are pairwise nonproportional. Over \(\mathbb F_p\) with \(p\equiv1\bmod3\), delete at most \(9p^4\) value tuples with a zero cell. For the other tuples the cubic-residue indicator is \((1+\chi+\bar\chi)/3\). In the expansion of a product of up to nine such indicators, a nonconstant monomial is a product of distinct linear forms with exponents 1 or 2. Choose a direction transverse to all nine hyperplanes. The slices in that direction have distinct zeros off \(O(p^3)\) exceptional base points, each exception coming from equality of two distinct affine roots. On each remaining line the one-variable Weil bound is \(O(p^{1/2})\). Summing over \(p^4\) base points bounds every nonconstant monomial by \(O(p^{9/2})\), also accounting for the deleted zero cells by \(O(p^4)\).

The five chosen arms admit \(3^5\) root choices over each tuple of nonzero cube values, and the transformation from their values to the additive space is invertible. Therefore in a **complete residue box of arm roots** the density of four local closures is \(3^{-4}+O(p^{-1/2})\). In the uniform complete residue ensemble with the first three local closures, the mean of the last score is \(O(p^{-1/2})\), by the same expansion with a nontrivial exponent at the ninth form. CRT gives a complete-residue mean \(O((pq)^{-1/2})\) for the product of two distinct prime scores in that ensemble. Transferring this order to the **integer eight-root set** would require an error estimate for that sparse set. Multiplying the complete-residue means does not establish one. [Weil bound, Schmidt, *Equations over Finite Fields*, Theorem 2G](https://doi.org/10.1007/BFb0080431)

For an ordinary rectangular box of five arm roots of side counts \(L_j\ge1\), let \(\rho\) be the fraction of a complete residue box retained by a congruence condition modulo \(q\). The count differs from \(\rho\prod_j L_j\) by at most
\[
           \rho\prod_j L_j\left(\prod_j(1+q/L_j)-1\right).
\]
In each residue class the coordinate count is \(L_j/q\) with absolute error at most one. Expanding the product of these five counts and summing over \(\rho q^5\) residue classes proves the formula. Thus the usual CRT argument can have an error \(O(\rho\prod_j L_j\,q/\min L_j)\) when \(q\le\min L_j\). Short sides make it worse. For \(q=pq'\asymp P^2\) at the moment scale, even \(L_j\asymp Z\) cannot give a small error, before any restriction to exact eight-root candidates. Conversely, sieving the ordinary box with a squarefree product of polynomial size in \(Z\) uses only \(O(\log Z/\log\log Z)\) different primes. The product of the local four-closure densities at sufficiently large split primes then saves at most \(Z^{o(1)}\) against the ordinary box volume. Fixed small primes may cut classes exactly and are a separate finite factor. This calculation explains the scope of the direct congruence-box argument. It does not bound (2).

The unfiltered additive Fourier identity uses four integrations and the nine cubic Weyl sums at the respective coefficient columns. Positivity and the height interval can be inserted as coordinate cutoffs. The repeated-row and repeated-column planes already contribute order \(Z^3\) in such an unrestricted count. The distinctness filter removes them. Bounding only marginal closure counts by Hölder does not force four simultaneous closures to have product density. On \(S_Z\) each of the first three indicators is identically one, so only a correlation with genuinely new data can save over \(M_Z\).

The usual large sieve also has a quantitative limitation here. Put \(X=8Z^3\). For each \(p\), expand \(c_p(n)\) in additive characters of \(n\bmod p\). Its constant coefficient is zero and Parseval gives a sum of squares of at most one for the other coefficients. Between distinct reduced frequencies \(a/p\) with \(p\in Q(P)\) the distance modulo one is at least \(1/(4P^2)\). The dual additive large sieve gives
\[
 \sum_{1\le n\le X}\left(\sum_{p\in Q(P)}c_p(n)\right)^2
                    \ll (X+P^2)K .
\]
One can restrict the sum to occupied kernels, but using only their maximum multiplicity \(W_{\max}\) then gives the normalized upper bound \(O(W_{\max}(X+P^2)/K)\). Even with \(W_{\max}=1\), the best exponent from this expression is \(Z^{3/2}\), up to a logarithm. It does not estimate the off-diagonal error in (1). [Montgomery–Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

## Structural loci and comparison with published bounds

The primitive filter removes homothetic copies. The injectivity filter removes the repeated rows and columns, all cross-cell coincidences and the line contributions on the anchor surface. A certified nonclosing eight-root subset can be removed entirely. This includes the published Boyer fixed-gap orbit under positive rescaling and compatible relabelling, by the existing fixed-gap rational exclusion, and the specified noncube progression on the polynomial Euler ellipse. Finite unions of specified genus-four Euler fibres have a qualitative primitive cutoff by Faltings, since a rational projective lift determines a unique primitive representative. The same applies to a finite menu of fixed normalized axial line keys by the genus-ten completion argument. [Boyer's source](http://www.multimagie.com/English/SquaresOfCubes.htm#3x3) · [Fixed-gap exclusion](../lean/EightCubeDescent.lean) · [Euler ellipse progression](../lean/WholeSquarePivotDenominatorEscape.lean) · [Physical Euler fibres](WholeSquareEulerExceptionalCurves.md) · [Faltings](https://doi.org/10.1007/BF01388432)

The known Euler ellipse contributes \(\gg Z\) primitive eight-root candidates in **every sufficiently large dyadic band**, even on a congruence branch where the ninth value is provably a noncube. To see this, homogenize the eight quadratic root polynomials \(\mathrm{rawRoot}(n)\) in \((n,m)\), where the polynomials in the existing certificate are the \(m=1\) specialization. Homogeneity extends all three closure identities. The two first-row anchor forms \(a,b\) have mod-five reductions
\[
 a=3n^2+3nm+m^2,\qquad b=2n^2+4nm+4m^2.
\]
The difference \(b-4a=2nm\) shows there is no common projective zero even over the algebraic closure of \(\mathbb F_5\), since \(a\) is nonzero at either coordinate point. Thus \(a,b\) are coprime binary forms over \(\mathbb Q\). Dehomogenizing in each coordinate and using a Bézout identity in each affine chart yields a fixed nonzero integer \(R\) such that the ideal generated by the two forms contains \(Rn^u\) and \(Rm^v\) for suitable \(u,v\). Consequently for coprime \(n,m\) the gcd of the five arm roots divides \(|R|\). Fix \(n\equiv-1,\ m\equiv1\bmod 31|R|\). The gcd has one value \(d\) in this class and the ninth value is a noncube modulo \(31\), by the archived \(m=1\) certificate. Dividing all eight roots by \(d\) preserves the three closures and the rational noncube condition at the ninth value.

At \(m/n=0\) the eight leading root coefficients in increasing order are \(26048,103452,113220,136456,140676,157048,181596,195064\), in the respective cell order \(00,01,10,11,20,21,02,12\). The leading missing value is larger than \(195064^3\), since \(180^3+140^3-27^3>196^3\). Thus a small positive interval of slopes preserves all strict inequalities. In that interval the normalized maximum real root is \(n^2 q(m/n)\) for a positive continuous \(q\). Choose a fixed rectangle in the positive \((n/\sqrt Z,m/\sqrt Z)\)-plane where the slopes lie in this interval and \(1<(n/\sqrt Z)^2q(m/n)<2\). The number of coprime pairs inside the dilated rectangle in the specified residue class is \(c Z+O_R(\sqrt Z\log Z)\), \(c>0\). To obtain this, apply Möbius inversion to the common divisor. For divisors coprime to \(31|R|\), CRT leaves one residue class per coordinate and the main coefficient contains \(\prod_{p\nmid31|R|}(1-p^{-2})\). The divisor sum of boundary errors is \(O_R(\sqrt Z\log Z)\). Different coprime pairs give different slopes. The ratio \(b/a\) is a nonconstant rational function of the slope of degree at most two, so each normalized cross is obtained at most twice. This proves the claimed lower bound and shows why a sublinear estimate on the unpruned eight-root set is unavailable. The certified branch can be removed entirely from the candidate count. [Root polynomials and homogenizable identities](../lean/WholeSquareMovingUnits.lean) · [Ordering and noncube certificate](../lean/WholeSquarePivotDenominatorEscape.lean)

The same lower bound, with constants depending on the prime list, holds even when all scores at any fixed list of sufficiently large good split primes equal \(1\). The smooth projective curve \(z^3=F(n,1)\) has genus four. Outside finitely many primes, Hasse–Weil gives at least \(p+1-8\sqrt p\) points. For large \(p\) this exceeds the at most nine points at the branch values and infinity. Choose an affine point with \(z\ne0\) and add its \(n\)-residue and \(m\equiv1\bmod p\) to the CRT construction, omitting primes dividing \(31R\). Primitivizing preserves the unit-cube scores. These physical nonclosing crosses contribute \(K(K-1)\) each to the dispersion on that fixed list. This establishes that even after imposing the three exact closures, the modular moment contains information beyond the tally of exact ninth cubes. The CRT lattice estimate here depends on the fixed list and gives no bound for prime lists growing with \(Z\). [Genus-four slice and cube controls](WholeSquareBandBranchSupport.md) · [Hasse–Weil bound, Weil](https://doi.org/10.1073/pnas.34.5.204)

The moving Euler surface has a genuine cubic cover for the ninth root. General type of that surface and genus four for each physical fixed-\(m\) fibre give no uniform cutoff as the parameter varies. To apply (2) off the known exceptional loci, remove the certified empty branches and a finite fixed menu of genus-ten or genus-four fibres as above. For sufficiently large \(Z\), (1) then holds with the candidate count and dispersion of the retained set. Keep the whole unresolved part of the Euler surface and any other unresolved loci in that set, or include their contributions by additivity of \({\cal D}_Z\). This handles all sizes and does not require classifying eight-root families. [Euler cover and branch equation](WholeSquareEulerCubicSurface.md) · [Low-degree exclusions and scope](WholeSquareLowDegreeBranch.md)

- The fixed-degree projective determinant bound of Castryck–Cluckers–Dittmann–Nguyen (Theorem 1) gives \(O(Z^4)\) on the degree-81 root fourfold. Dehennin v2 (Theorem 3) gives \(O(Z^4(\log Z)^\kappa)\) there with uniform quadratic degree dependence. The auxiliary hypersurface degree \(O(Z^{5/12})\) for the generic projection grows with the box. Neither result produces exclusion off one bounded exceptional locus. The rectangle bound is a stronger unconditional upper bound for this problem. [CCDN, Theorems 1 and 3.1.1](https://arxiv.org/html/1904.13109) · [Dehennin v2](https://arxiv.org/html/2602.23942v2) · [Application to the root fourfold](WholeSquareDeterminantCount.md)
- The full shift curve \(C_{h,k}\) is a degree-nine genus-ten complete intersection. The affine curve theorem of CCDN bounds integral points by \(O(Z^{1/9}\log Z)\). Binyamini–Cluckers–Kato give \(O(Z^{2/9}(\log Z)^{12})\) for projective points. Dimitrov–Gao–Habegger, Theorem 1.1, bounds rational points by \(A^{1+\operatorname{rank}J}\), and the existing rank support proof gives \(O_\varepsilon(Z^\varepsilon)\) primitive completions per bounded line key. Summing the latter over two unequal small cores on one axis gives \(O_\varepsilon(Z^\varepsilon\min(Y,Z^3)^2)\). This can be better on a small-core stratum, and a fixed finite core menu has a qualitative cutoff by the existing fixed-class theorem. A moving catalogue still grows, and the per-line estimates control multiplicity without bounding how often an admissible line acquires the necessary companions. [CCDN, Theorem 3](https://arxiv.org/html/1904.13109) · [Binyamini–Cluckers–Kato, Theorem 1](https://arxiv.org/html/2401.03982) · [Dimitrov–Gao–Habegger, Theorem 1.1](https://arxiv.org/html/2001.10276#S1) · [Genus-ten calculation and two-core count](WholeSquareGenusTenUniformCount.md)
- Brüdern–Wooley, Theorem 1.1, demands \(s>6r\) and every maximal coefficient minor nonzero. Here \(s=9,r=4\), and the three coefficient columns on the first row sum to zero. Their existence theorem supplies no moment bound in this range. Croot–Mao–Yip, Lemma 6.13, gives a sumset dichotomy with growing bounds in the value cutoff, compatible with two sets of size three. Neither input gives the required correlation scale at integer points. [Brüdern–Wooley](https://arxiv.org/html/1304.5165v2#S1) · [Croot–Mao–Yip v1](https://arxiv.org/html/2603.14654v1#S6.SS4.SSS1)

Lean checks the four-closure equivalence, the prime-by-prime primitive filter, the exact count bijection, the second moment and its positive-part majorant, the score on an exact cube, the universally quantified dyadic cutoff, and the resulting height bound. All ten audited declarations passed in the original environment with Lean 4.33.1. The determinant estimates, Euler family count, local character-sum and CRT estimates, prime asymptotics, and the implications of the power exponents are written arguments. Estimate (2) is the missing input. [Pinned compiler, SHA-256 and axiom output](../evidence/WholeSquareRarityCount.kernel.log)
