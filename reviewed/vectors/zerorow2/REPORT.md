# Nine further exclusions for the semi-magic square of cubes

**PROVEN.** Within the twelve sextic classes of the input census, nine are excluded at every scale. The three open classes for $|d|\le 200$ are **68, 181 and 199**. All five formerly missing rank-one points and all three requested independent rank-two pairs have exact coordinates. For the three specified fixed zero marks, the genus-two quotient has exactly four rational points, including its two infinities. Each mark has exactly one positive completion up to interchanging its partners. Inputs are the certified descent upper bounds and forced shapes in the preceding study, together with the exact certificates below. None of these conclusions uses GRH, a rank parity conjecture, BSD or a numerical nonvanishing criterion. [Input rank and shape results](../zerorow/REPORT.md) · [Final census](certificates.csv) · [Points on the minimal model](points.csv) · [Replay](verify.py)

| Status | $d$ | Rank on the fixed cubic field | Decisive information |
|---|---:|---:|---|
| PROVEN excluded | −182 | 1 | The marked pairs at 1483 and 74257 have disjoint projections modulo 39. |
| PROVEN excluded | −157 | 1 | No allowed one-line order at 13. The paired test also excludes at 1483. |
| PROVEN excluded | −109 | 1 | No allowed one-line order at 67. |
| PROVEN excluded | −107 | 1 | No distinct marked pair at 2179. |
| PROVEN excluded | −23 | 1 | No distinct marked pair at 151. |
| PROVEN excluded | 33 | 1 | No distinct marked pair at 907. |
| OPEN | 68 | 0, 1, 0, 2 in directions 1–4 | Directions 1 and 3 were excluded in the input. Two direction-2 lines sharing a zero mark are impossible at 463. A zero axis is optional. Direction 4 and mixed-direction configurations remain. |
| PROVEN excluded | 96 | 1 | No distinct marked pair at 1123. |
| PROVEN excluded | 173 | 1 | One-line orders at 43 and 67 contradict one another. The marked pair is also impossible at 367. |
| OPEN | 181 | 2 | At 7 every line is in a flex disk, with the two coordinate conditions in §4. |
| PROVEN excluded | 182 | 1 | One-line orders at 19, 31 and 61 contradict one another. The marked pair is also impossible at 367. |
| OPEN | 199 | 2 | At 7 every line is in a flex disk, with a different coordinate condition from 181. |

**CHECKED.** The status “excluded” uses the six same-field lines and shared zero marks forced for the eleven classes other than 68. The direction-2 result at 68 has exactly the shared-mark hypothesis in the table. The existence of a single signed direction-2 line survives. [Geometry and examples](../zerorow/REPORT.md) · [One-line orders](certificate-one.txt) · [Single-line maximal-exponent residues](certificate-max.txt) · [Paired certificates](certificate-pair.txt)

## 1. Recovering the points

**PROVEN / CHECKED.** All coordinates in the point catalogue are on $E:y^2+y=x^3-7$, in the generator of the associated polynomial from the input CSV. On the short model they are $(4x,8y+4)$. The verifier substitutes all sixteen catalogue entries in their curve equations and checks $[18]P\ne O$. The torsion bound and certified rank upper bound in the input give rank exactly one for each of the five new single witnesses. Independence in rank two is certified separately in §4. [Coordinates](points.csv) · [Input upper bounds and torsion argument](../zerorow/REPORT.md) · [Verifier](verify.py)

**CHECKED.** For the three negative classes the search succeeded on the actual 3-isogeny covers over $N$. Below are the coordinates in the integral basis of PARI's `nfinit(polredabs(f))`. The identity is $\beta X^3+Z^3=\gamma Y^3$, with $\beta\gamma=w^3$ in $N$.

| $d$ | $\beta$ | $\gamma$ | $X$ | $Y$ | $Z$ |
|---:|---|---|---|---|---|
| −182 | (−8299,−2814,−903) | (4625,−1092,525) | (364,−82,30) | (−774,−272,−91) | (−10,−6,5) |
| −157 | (68347,3378,−19221) | (523,96,51) | (172,−218,69) | (−6528,−310,1835) | (80,106,26) |
| −109 | (19,0,−3) | (163,−54,21) | (−472,169,−61) | (82,18,−5) | (34,−35,2) |

**PROVEN.** Put $U=4wXY/Z^2$ and $V=8\beta(X/Z)^3+4$. Then $V^2=U^3+16$. The 3-isogeny to the short Fermat model gives the minimal-model point
$$
 \left(\frac{U^3+64}{4U^2},\ \frac{V(U^3-128)/U^3-4}{8}\right).
$$
The short exact covering tuples suffice for verification, independently of how the search found them. [Exact basis rows and points for −182 and −109](cubepoints.txt) · [Exact row for −157](lastpoint.txt) · [Cover map](cubepoints.gp)

**CHECKED.** The original balanced LLL bases give solutions inside coordinate boxes of half-width 32 and 50 for −182 and −109. For −157 the successful search bounded only the two coordinates $X,Z$. For each candidate sum it tested for a cube after reduction at degree-one places above primes up to 600. A bit mask groups candidate $Z$'s sharing a residue. At half-width 126 a survivor has balanced coordinates $X=(28,-42,37), Z=(80,106,26)$. Taking the cube root in $N$ verifies the tuple in the table. The initial square boxes, the tested quadratic covers and the smaller search with varying real weights did not supply this point. Balanced inputs · Cubic search · Finite-place search · [Exact reconstruction](last.gp)

**CHECKED.** For positive $d=173,182$ the imaginary quadratic resolvent made a numerical CM search effective. Starting with quadratic forms of discriminant $9\operatorname{disc}\mathbb Q(\sqrt{-3d})$, the script sums the Fourier primitive of the conductor-27 newform over cosets of the unique index-three subgroup. It takes real traces, tries divisions modulo the real period, recognizes the abscissa in the real embedding of $N$, and solves the ordinate equation exactly. The resulting points are
$$
\begin{array}{c|l|l}
d&x&y_P\\\hline
173&30\theta^2-93\theta+87&-609\theta^2+1962\theta-1916\\
182&(57\theta^2-33\theta+741)/13&(-11079\theta^2+2484\theta-143359)/338 .
\end{array}
$$
Here $\theta$ satisfies the corresponding cubic in the catalogue. The Fourier sums, the class-group computation used to guide them and the recognition step are search devices. Exact substitution and the torsion test certify the points. This avoids any requirement to identify a specific Gross–Zagier test vector at the ramified prime 3. CM search · Recognition output · [Local hypotheses in the input](../lines/REPORT.md)

**PROVEN / CHECKED.** The rank-two search used twists over $K=\mathbb Q(\sqrt d)$. Write $\alpha=A+B\sqrt d$, $N(\alpha)=n^3$, and take $\theta^3-3n\theta=2A$ in the original cubic field. In $NK$,
$$
 v=\tfrac12\left(\theta+\frac{2B\sqrt d}{\theta^2-n}\right),
 \qquad v^3=\alpha,\quad \bar v=n/v.
$$
The twist $y^2+\alpha y=x^3-7\alpha^2$ maps to the short Fermat curve by $(4x/v^2,8y/\alpha+4)$. For the twist with right side $x^3$, the same scaling lands on $Y^2=X^3+16$, followed by the rational 3-isogeny. Adding a point to its conjugate over $N$ produces the displayed cubic-field witness. Simon's quadratic-field 2-descent supplied points for 68 and 181. For 199 the quadratic diagonal cubic search supplied a point using $\alpha=-98+18\sqrt{199}$. The large traces for 181 and 199 divide by three exactly. Quadratic trace map · Diagonal cubic search · [Basis before and after division](sat2.txt) · [Exact division and saturation](sat2.gp)

## 2. A two-line sieve with a rank-one logarithm

**PROVEN (inputs).** Fix a rank-one field and let $G=mH+T_G$ for a generator of the free quotient. A line point $P=nH+T_P$ has relative index $s=n/m$. On a common zero cell, two physical lines have the same normalized $u=bc,\ l=a^3-b^3-c^3$, and $J=(bc)^3/D$. Their unordered coefficient triples are inequivalent, so their absolute free indices differ. Each zero mark has a rational solution of $t^3-3ut=l$. All decisive paired primes in this report split completely in $N$, satisfy $p\equiv1\pmod3$, and are good and prime to $d$. [Input §§1, 3 and 6](../zerorow/REPORT.md) · [Zero-class criterion](../zeroaxis/REPORT.md)

**PROVEN (enumeration).** Reduce in the ordered product of three residue groups modulo the diagonal rational 3-torsion. If the order $e$ of the witness equals the exponent of $E(\mathbb F_p)$, it also bounds the order of every possible reduced free generator. Hence $(m,e)=1$, and $s$ has a definite residue $j\bmod e$. Enumerate $jG$ up to sign and keep only tuples of trace zero. A rational 3-torsion shift cycles the Fermat coordinates, and inversion interchanges two, so all possible arm labels remain represented. For each regular reduced line take projective coefficients $L=(a,b,c)$ and enumerate every $k\in\mathbb F_p$ with $k^6D(L)=d$. For each arm, retain
$$
 (u,l)=\left(k^2bc,\ k^3(a^3-b^3-c^3)\right)
$$
if its trace cubic has a root in the base field. A pair must occur under the very same key $(u,l)$. Positivity is unnecessary in this local enumeration. [Implementation](pair.gp) · [Residues and counts](certificate-pair.txt)

**PROVEN (singular disks).** The input logarithmic discriminant test handles triple collisions. A double collision with a different third point gives a tangent at a nonflex, whose three coefficients are nonzero. Its three values of $J$ have negative valuation, and hence cannot equal a regular mark. The code admits every double–double pairing and treats allowed triple disks as unrestricted against the surviving single lines. Every decisive paired row in the certificate has *empty* double and triple lists. [Input discriminant digit](../zerorow/REPORT.md) · [Certificate](certificate-pair.txt)

**PROVEN (injectivity).** Lift the three embeddings to $\mathbb Q_p$. Let $c=(c_1,c_2,c_3)$ be the vector of their elliptic logarithms of $G$, divided by a common power of $p$ so its minimum valuation is zero. Only its first digit is needed. The input formal-group calculation obtains it from multiples of $G$ reducing to the identity. Differences within a fixed residue disk of the rank-one closure have logarithms $t c$, $t\in p\mathbb Z_p$. The same holds for any two points in the disk whose logarithms lie in $\mathbb Q_p c$. On a regular marked disk $J$ is integral analytic. If its directional derivative along $c$ is a unit, $J$ is injective on that one-dimensional disk. Indeed repeated differentiation along an integral invariant vector field gives integral numerators for the coefficients of order $k$ after multiplication by $k!$. On $p\mathbb Z_p$ the linear term in a difference strictly dominates the higher terms for $p>3$.

**PROVEN (derivative).** For a short-model affine point take Fermat coordinates $F=(36-Y,36+Y,-6X)$. In its embedding the tangent vector is
$$
 F'=c_i(-3X^2,3X^2,-12Y).
$$
At the origin take $F=(1,-1,0)$ and $F'=(0,0,-6c_i)$, using $-X/Y$ as parameter. Two distinct points give $L=F_1\times F_2$ and $L'=F'_1\times F_2+F_1\times F'_2$. Differentiate $a_j^3a_k^3/D(L)$ by the quotient rule. Changing the scalar gauge leaves its derivative unchanged. [Code](pair.gp) · [Independent formal-series controls](controls.gp)

**PROVEN (different residue indices).** A common Fermat automorphism consisting of a coordinate permutation and cube-root phases preserves $J$ after relabeling the arm. It acts on the elliptic group as a torsion translation followed by an automorphism multiplying the invariant differential by a single unit in $\mathbb Q_p$. It consequently preserves the logarithm *line* simultaneously in all three embeddings. If two labeled regular tuples become equal modulo $p$ by such an automorphism, and the directional derivative is a unit, equality of their exact $J$'s forces equality of the transformed tuples over $\mathbb Q_p$. The automorphism must be the same in all three components, with their order fixed. This is what the marked orbit comparison in the code tests.

**PROVEN (return to the number field).** Exact equality in one embedding is an identity of algebraic points in $N(\omega)$. Conjugation over $N$ fixes both original line points and reverses the cube-root phases. Since the three Fermat coordinates of a nontorsion cubic point are nonzero, equality with its conjugate forces all relative phases to be one. The two global points thus differ only by a rational coordinate permutation. The input distinct-line theorem excludes this case. A finite-prime test that simply discards equal residue indices would be invalid. The unit derivative and the common automorphism are responsible for that exclusion here. [Global line inequivalence](../zerorow/REPORT.md) · [Marked orbit test](pair.gp)

**CHECKED.** At $d=-23,p=151$, the six regular absolute index residues are $1,7,8,10,13,23$ modulo 57 up to sign. Before applying injectivity there are 216 matching entries, with different normalizations and arm labels counted by the program. All 216 satisfy the unit-derivative orbit criterion. For $d=-182$ the only surviving pair at 1483 projects to $(13,13)$ modulo 39. At 74257 the four projections, sorted up to sign, are $(0,5),(0,10),(2,8),(6,14)$. Their intersection is empty. The maximal-exponent file also records the surviving single-index residues before pairing. [Paired rows](certificate-pair.txt) · [Single-index rows](certificate-max.txt) · [Projection verifier](verify.py)

## 3. All rational points of the three fixed genus-two curves

**PROVEN / CHECKED.** For each mark the full rational point set is the two points at infinity and the two affine points in the table. The sign of $h$ swaps the two partners. Written in normalized coordinates, the complete list is

| $d$ | $u$ | $l$ | affine $(a,h)$ | positive unordered $\{b,c\}$ |
|---:|---:|---:|---|---|
| −23 | 8 | −45 | $(3,\pm56)$ | $\{2,4\}$ |
| −107 | $33/4$ | $185/4$ | $(6,\pm163)$ | $\{3/2,11/2\}$ |
| 96 | $10/9$ | $-272/27$ | $(3,\pm37)$ | $\{1/3,10/3\}$ |

**LITERATURE.** The divisor-evaluation description of the Kummer map is given in E. F. Schaefer, *2-descent on the Jacobians of hyperelliptic curves*, Journal of Number Theory 51 (1995), 219–232, and in B. Poonen and E. F. Schaefer, *Explicit descent for Jacobians of cyclic covers of the projective line*, Journal für die reine und angewandte Mathematik 488 (1997), 141–188.

**PROVEN (2-descent).** Use integral models $f(x)=x^6-2Lx^3+D$ with $(L,D)=(-45,-23),(370,-6848),(-272,69984)$. The integral abscissae of the known points are 3, 12 and 9. Each sextic is irreducible. Write $F=\mathbb Q[T]/f$. The standard $x-T$ descent injects $J(\mathbb Q)/2J(\mathbb Q)$ into $F^\times/(F^{\times2}\mathbb Q^\times)$ here. To see the even-degree issue explicitly, let $V=\mathbb F_2^6/\langle\mathbf1\rangle$ on the roots. Its even subspace is $J[2]$. The two cubic factors over $\mathbb Q(\sqrt{L^2-D})$ give an invariant *odd* element of $V$ because conjugation exchanges complementary triples. Thus $V^G\to\mathbb F_2$ is onto and $H^1(J[2])\to H^1(V)$ is injective, globally and locally. Kummer theory identifies the image of the descent with the indicated squareclasses by evaluation on divisors. A monic infinity supplies the rational base divisor. Also $J(\mathbb Q)[2]=0$. A stable class of even subsets can be exchanged with its complement only if its size is three, which is odd, and irreducibility rules out a nontrivial stable even subset. [Explicit descent](jacobian.gp)

**PROVEN / CHECKED (global calculation).** Outside the primes dividing $2\operatorname{disc} f$, divisor evaluation has even valuations up to a common rational scalar. One can see this after unramified base change by summing local intersection multiplicities of $x-T$ at the distinct reduced Weierstrass points. At a branch point its order is two, while the two infinities supply a common pole term. Remove the common parity by rational primes. Adjoin primes above norms of class group generators to the bad set, enumerate the resulting $S$-unit squareclasses, remove extra valuations, quotient by rational scalars, and impose square norm. PARI `bnfcertify` at flag zero certifies all three field computations. Before the local tests the dimensions are respectively 4, 4 and 3. [Global and local dimensions](jacobian.txt)

**PROVEN / CHECKED (local calculation).** Over $\mathbb Q_p$ the actual local image has dimension
$$
 g_p-1-\mathbf1_{\text{some factor has odd degree}}+2\mathbf1_{p=2},
$$
where $g_p$ counts the irreducible local factors. The first two terms are the dimension of the even unions of root orbits modulo complements, and the last comes from the dimension-two formal group. The same odd-triple argument makes the local evaluation injective on $J/2J$. The code generates divisor classes from rational local points and degree-two closed points. For a monic quadratic $U$ irreducible over $\mathbb Q_p$, it verifies that $f$ at a root is square in that quadratic field before using $U(T)$. Local valuations and unit logarithms modulo $\mathfrak p^{2e+1}$ at 2, and modulo $\mathfrak p$ at odd primes, give the squareclass coordinates. The rational local scalar subspace is removed. In all cases the sampled images attain the exact target dimensions. The final global dimension is one in all three cases. The known point minus infinity has nonzero squareclass at 5, 5 and 17 respectively. With no rational 2-torsion these facts certify **rank one for all three Jacobians**. [Descent code](jacobian.gp) · [Exact ranks](jacobian.txt)

**PROVEN / CHECKED (residue disks).** Both infinities have zero logarithm in the embedding based at one infinity, because their difference has order three. Every rational affine point has one of two global $x-T$ squareclasses, the trivial one or that of the known point. Reducing the squareclasses at good odd primes and quotienting by the scalar nonsquare gives the following finite abscissae. At a simple branch root the vanishing component uses $f'(x)$ modulo squares, by the curve equation. For −23 at 5 only $x=3$ survives. For −107 at 5 only $x=2$ survives. For 96 at 37 precisely $x=9,12,16$ survive, all three simple branch roots. The infinity disks must also be kept. [Residue algorithm](disks.gp) · [Rows](disks.txt)

**PROVEN / CHECKED (formal logarithm at 5).** For the first two curves the differential basis is $(dx/h,x\,dx/h)$. With $P=(a,h)$ the known positive-ordinate integral point, the first nonzero digit of the logarithm of $6(P-\infty_+))$, divided by 5, is respectively $(1,0)$ and $(3,4)$ in this basis. An annihilating differential consequently vanishes only at the finite abscissa 0 and 3 respectively in reduction. It is nonzero at all surviving disks for the respective curves, including both infinities. On each such disk its local primitive has at most one zero, by its unit linear term. The four known rational points occupy the four disks. [Exact formal calculation](tangent.py) · [Logarithm digits](tangent.txt)

**PROVEN (formula for those digits).** For $n=6$, take a function in $L(n\infty_+)$ vanishing $n-2$ times at $P$. A basis is 1 and $x^j h$ plus the polynomial part of $x^j\sqrt f$ at the positive infinity, for $0\le j\le n-3$. This cancels the pole at the negative infinity. With $t=x-a$, the remaining expansion is $t^{n-2}(A+Bt+t^2+Et^3+\cdots)$ modulo 25. Here $A,B\in5\mathbb Z_5$. Reduction has precisely the zero $nP$ and pole $n\infty_+$. Hensel preparation gives the two residual roots with sum $S=-B+EA$ and product $R=A$ modulo 25. The class $n(P-\infty_+)$ is the sum of the differences from these two roots back to $P$. Integrating the two differentials gives $v=-S/h-Rh'/h^2$ and $av+R/h$ modulo 25. Higher power sums have valuation at least $\lceil j/2\rceil$, which suffices after division by $j$ for all $j\ge3$ at 5. All the linear algebra uses integers modulo 25. [Implementation and pencil coefficients](tangent.py)

**PROVEN (the three branch disks at 37).** For 96 a local Weierstrass point $W$ in any of these disks satisfies $2(W-\infty_+)=\infty_- -\infty_+$, so its logarithm is zero. The disk of $x=9$ also contains the two distinct rational points with ordinates $\pm999$ on the integral model. A primitive rank-one annihilator must therefore vanish in reduction at this Weierstrass point. A regular differential on this curve is $(A+Bx)\,dx/h$. It has a double zero there and is nonzero on the other surviving disks. At 37 the local primitive of a differential reducing to order two has at most three zeros in that disk, by the power-series bound (the leading cubic has unit denominator). These three zeros are already accounted for. The other two branch disks contain only their Weierstrass zero, which is not rational by irreducibility of $f$. The two infinity disks each contain their known point. This completes the rational point sets without a height bound. [Good-prime disks](disks.txt) · [Integral models and lifts](genus.gp)

## 4. What survives in rank two

**PROVEN / CHECKED.** Use the two points $A,B$ in the catalogue for each rank-two field. To prove independence, test $A,B,A+B$ for nondivisibility by 2 using good degree-one reductions. If the finite group has exponent $e$, then $[e/2]R\ne O$ proves that $R\notin2E(N)$. Each of the three nonzero mod-2 combinations has a witness for each field. Together with the input rank upper bound two, this proves all three ranks. Exact point division, allowing a rational torsion shift when testing 3, also checks that the catalogue pairs generate subgroups of index prime to 2, 3, 5 and 7. A full integral basis is unnecessary here. [Independence primes and field roots](certificate-ind.txt) · [Saturation replay](certificate-sat2.txt) · [Algorithm](sat2.gp)

**PROVEN / CHECKED.** Write a line's free coordinates in this basis as $(i,j)\in\mathbb Q^2$. They have denominators prime to these saturation primes. At a place where the residue exponent has only those factors, enumerate $iA+jB$ modulo the exponent, with a common rational torsion shift absorbed by permuting the line. Require trace zero and the sextic discriminant, retaining all singular branches. For 181, $i=0\bmod3$ and $j=4i\bmod7$. For 199, $i=0\bmod3$ and $j=i\bmod7$. Exactly 21 out of 441 residue pairs survive at 7 in each case. Ordinary regular lines have discriminant in $\{1,4,5\}\bmod7$, whereas 181 and 199 have residues 6 and 3. The cubic splitting type is $1+2$, and $E(\mathbb F_7)=E[3]$. A double collision would have its repeated quadratic-conjugate point rational, forcing the third point to equal it by trace zero. Hence every physical line in either class must reduce to a **triple flex** at 7. For 68 direction 4, the test at 19 retains 63 of 81 pairs modulo 9. Its eighteen rejected pairs are listed in the certificate. [Rank-two reduction code](rank2res.gp) · [Coordinate restrictions](certificate-rank2.txt)

**OPEN.** For 181 and 199 one must exclude all compatible line pairs or their full six-line configuration in a rank-two group, or exhibit a grid. The rank-one injectivity argument in §2 has a one-dimensional logarithm hypothesis. For every one of the three rank-two fields the two leading logarithm vectors at 7 have rank two after individual normalization, so the closure there actually has dimension two. A single scalar mark on such a disk cannot supply the same injectivity argument. The most direct next calculation is to couple the six forced flex disks at 7 using *all nine* shared grid cells and the displayed index congruences, keeping denominator depths. For 68 a complete argument must also cover the direction-4 case and configurations using both surviving directions without a zero axis. The direction-2 paired obstruction alone does not impose a common zero mark across different fields. [Input shape for 68](../zerorow/REPORT.md) · [Surviving coordinate constraints](certificate-rank2.txt) · [Local logarithm ranks](certificate-logrank.txt)

## 5. Controls and reproduction

**CHECKED.** The original 800-line reduction controls at 7 and 13 reproduce their published counts, including 67 maximal-exponent checks. The exact identities on all 400 shared cells and their two inequivalent rational lines also reproduce. New controls compare the directional derivative with an independent series obtained by actual elliptic addition of $E$'s formal point, and compare the marked orbit before and after a phase and cyclic coordinate permutation. At 7, 13 and 19 respectively, 357, 603 and 411 ordinary lines are in the chosen chart. All 4,113 arm derivatives agreed, including 42 vanishing derivatives. Both partners yielded the same normalized marked key in all 997 grid–prime pairs with unit discriminant. Of those, 658 also had a local trace-cubic root. Canonical field polynomials differ within every one of the 400 pairs, and zero of the 400 shared marks have a rational trace-cubic root. Thus none is an instance of the common-field, global-zero-mark exclusion itself. Both full number-field grids and both repeated-cell grids also replay their original shared-mark and completion identities. [Applicability check](pairfields.txt) · [New controls](controls.gp) · [Counts](controls.txt) · [Original reduction counts](oldcontrols.txt) · [Exact shared-cell controls](shared.txt)

**CHECKED.** From this directory, set `GP` to the supplied PARI/GP binary and run the command below. It checks every point, every rank and modular certificate, exact local-image dimensions for the three Jacobians, their rational-point disks, and both sets of controls. Search logs are unnecessary for replaying the proofs. [Verifier](verify.py)

```sh
nice -n 19 python3 -B verify.py "$GP"
```


The saved coordinates suffice for the exclusions. The earlier point-discovery searches and the seed-based shared-cell replay are outside this certificate replay. Their published counts are archival controls.
