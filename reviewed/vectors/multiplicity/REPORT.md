# Mordell–Weil rank and Albanese factors of the nine-cube grid

**Editorial note.** The function-field calculation and the bounded-height application have different hypotheses. For the nine cell marks the sharp anomalous index is six, which puts the latter application in rank at most three. See the [anomalous-index calculation](../../../notes/WholeSquareHeronHabegger.md).

**PROVEN. The grid curve has geometric Eisenstein rank \(m=9\), geometric integer rank 18, and rational integer rank 9.** The nine cell points are an integer basis of \(E_D(\mathbb Q(X))\). Over \(\mathbb C(X)\) they span a sublattice of index \(3^5\) over \(R=\mathbb Z[\omega]\). The six known transversal isogeny lifts supply the entire enlargement. There is no torsion. The rank threshold in the stated bounded-height strategy is 5.

**LITERATURE / PROVEN.** One transversal has Alexander polynomial \((t^2-t+1)^3\), geometric \(R\)-rank 3, and index 3 for its three marks. The primary source is Cogolludo-Agustín and Libgober, *Mordell–Weil groups of elliptic threefolds and the Alexander module of plane curves*, J. Reine Angew. Math. **697** (2014), 15–55, Theorems 1.1 and 3.1, Corollary 3.10, and Example 6.1, equation (69). [Published paper](https://doi.org/10.1515/crelle-2012-0096) · [Read version, arXiv:1008.2018v2](https://arxiv.org/abs/1008.2018v2)

**PROVEN.** These are the entire Albanese varieties, up to complex isogeny, of smooth projective models of the listed covers. Let \(E_F\) denote the Fermat cubic and \(E_0\) the curve \(y^2=x^3+16\). They are 3-isogenous over \(\mathbb Q\) via the short Fermat model \(y^2=x^3-432\). In the gap covers a gap is divided by a fixed nonzero reference cell value before extracting its cube root.

| Target | Multiplicity | Source |
|---|---:|---|
| Any abelian variety | 0 | \(X\) and its orientation double cover \(\sqrt D\) |
| \(E_0\) | 9 | Sixth-root cover of \(D\), nine cell maps |
| \(E_F\) | 3 per gap | One gap cube-root cover, three parallel pairs of cells |
| \(E_F\) | 6 | Two gap cube roots on one axis, six parallel pairs |
| \(E_F\) | 13 | Three gap cube roots on one axis, ten triangle pencils and three cross-ratio pencils |
| \(E_F\) | 35 | All six gap cube roots, twenty triangle pencils and fifteen cross-ratio pencils |
| \(E_F\) | 1 per transversal | Cubic incidence cover, one chosen Fermat intersection point |
| \(E_F\) | 2 per transversal | Ordered splitting cover, two out of three collinear Fermat points |
| \(E_F\) | 12 | Common ordered splitting cover, two maps per transversal on the same connected cover |
| \(E_F\) | 12 | Orientation and all nine cell descent cube roots, with the same twelve maps |

The table concerns the indicated compact covers and constant abelian targets. The gap-pair construction also produces relative factors with nonconstant \(j\). [Gap-pair Jacobian and its relative factors, §3.5](../../vectors/uniform/REPORT.md#L313)

## 1. Conventions and the transversal plane

Use \(M_{ij}=P_i-Q_j=c_{ij}^3\). The additive positions give the ordinary semi-magic layout after reindexing as \(A_{rs}=M_{1+r+2s,r+s}\) with indices modulo 3. Each row or column of \(A\) picks one of each \(P_i\) and \(Q_j\), and both linear models have dimension five before projectivizing. Write
\[
h(T)=\prod_j(T-Q_j)-\prod_i(T-P_i)=ST^2-E_2T+E_3,\quad S=\sum P_i-\sum Q_j,\quad D=E_2^2-4SE_3.
\]
Let \(L_{ij}\) be the quadratic given by the grid identity \(D=L_{ij}^2-4\prod_{\mathrm{arms}(ij)}M_{kl}\), so \(Z_{ij}=(4u_{ij},4L_{ij})\) in weighted notation. On the chart \(c_*\ne0\), divide \(x,y,D\) by \(c_*^4,c_*^6,c_*^{12}\), respectively. Square and sixth roots of \(D\) below use the corresponding chart normalization. [Cell identity and isogeny formulas, §§1–3](../../vectors/kill/REPORT.md) · [Additive reindexing and quartic, §1](../../vectors/coble/dictionary/REPORT.md)

**PROVEN / LITERATURE.** Set \(\lambda(A,B,C)=A^2+B^2+C^2-2AB-2BC-2CA\). On the transversal plane \(D=\lambda(a^3,b^3,c^3)\). The Gauss map of \(x^3+y^3+z^3=0\) sends \([x:y:z]\) to \([x^2:y^2:z^2]\), which satisfies \(D=0\). Its image is the irreducible dual of degree six. Each of the three coordinate axes has three cusps, with local form a square minus a cube from the simple contact of the conic \(\lambda=0\) with the axis before cube pullback. Away from the axes the cube map is étale. Example 6.1 gives the exact Alexander polynomial for this Kummer model. Theorem 1.1 identifies its degree six with integer rank six for \(u^2+v^3=D(a,b,1)\). The change \(x=-4v,\ y=4u\) gives the specified model. If \(a,b,c\) are read as three independent affine variables, scaling \(x,y\) by \(c^2,c^3\) reduces to the plane model. Adjoining a transcendental variable preserves the group because every map from a projective line to an elliptic curve is constant. [Cogolludo-Agustín–Libgober, Theorems 1.1 and 3.1, Corollary 3.10, Example 6.1](https://arxiv.org/abs/1008.2018v2)

**PROVEN / LITERATURE.** In the three mark coordinates the lattice is \(R^3+R(1,1,1)/\rho\) with \(\rho=1+2\omega\). Its quotient by the marks is \(R/\rho R\), of order 3. This is the replacement of one mark by the fourth relation in Example 6.1, equation (69), whose coefficient is \(2\omega_6-1=\rho\) with \(\omega_6=1+\omega\). The direct index argument in the current conventions uses §3. The marks are orthogonal of norm one, and any larger lattice in their \(\mathbb Q(\omega)\) span lies in \(\rho^{-1}R^3\). A nonzero residue word must use all three positions. Otherwise subtracting integral coordinates and choosing unit representatives on its nonzero positions produces norm at most \(2/3\), below the minimum of one. A code with that property injects into a single residue coordinate. The written transversal lift supplies \((1,1,1)\), so the residue code has dimension one. [Cogolludo-Agustín–Libgober, Example 6.1, equation (69)](https://arxiv.org/abs/1008.2018v2) · [Explicit lift and group identity](../../vectors/kill/REPORT.md#L91)

## 2. Upper bound on the grid rank

**LITERATURE.** Hamm and Lê, *Un théorème de Zariski du type de Lefschetz*, Ann. Sci. École Norm. Sup. (4) **6** (1973), 317–355, §0.1, Theorem 0.1.1 and Corollary 0.1.2, give an isomorphism on fundamental groups by restricting the complement of a projective hypersurface to a general plane. A connected finite étale cover restricts to a connected cover with the same fundamental group. On compact smooth models, restriction injects \(H^1\). Indeed their \(H^1\) injects into that of the corresponding open cover since loops can avoid the boundary, and the plane pullback is defined after resolving the rational map. This applies to the nonabelian ordered cover as well as abelian ones. [Hamm–Lê, Corollary 0.1.2 and proof in §0.3](https://www.numdam.org/articles/10.24033/asens.1250/)

**LITERATURE.** For an abelian cover of a plane the character of fractional branch weights \(r_i\) on curves \(B_i\) contributes \(h^1(\mathcal O(k-3)\otimes\mathcal J(\sum_i r_iB_i))\) to irregularity, with \(k=\sum_i r_i\deg B_i\in\mathbb Z\). The weight label can be inverted according to the eigensheaf convention. Round down the divisorial valuations of a character eigenfunction on a log resolution, then apply Serre duality and the multiplier-ideal pushforward. Normalization over a normal-crossings divisor has rational quotient singularities. See Daniel Naie, *Mixed multiplier ideals and the irregularity of abelian coverings of smooth projective surfaces*, Expo. Math. **31** (2013), 40–72, in particular Theorem 3.9 and its proof in the plane version. [Published paper](https://doi.org/10.1016/j.exmath.2012.08.005) · [Read plane version, arXiv:0905.4936](https://arxiv.org/abs/0905.4936)

**PROVEN.** In trace-zero coordinates \(y_i\) on the cell-value \(\mathbb P^4\), \(F=\{D=0\}\) is \(\sum y_i^4-(\sum y_i^2)^2/4=0\). The gradient condition at a singular point is that all \(4y_i^3-p_2y_i\) agree, where \(p_2=\sum y_i^2\). There are at most three coordinate values. With two values their ratio is fixed by the multiplicities and \(\sum y_i=0\). With three values the sum of the three distinct values is zero by the missing quadratic term. For each of the finitely many assignments this has projective dimension at most one. A general plane section \(F_A\) is therefore smooth by Bertini and irreducible, which also gives irreducibility of \(F\). The nine lines \(\ell_{ij}=\{M_{ij}=0\}\cap A\) have two distinct simple tangencies each with \(F_A\), since \(D|_{\ell_{ij}}=(b_{ij}-e_{ij})^2\) for the products \(b,e\) of the row and column arms. Their pair intersections are off \(F_A\) and no three concur. The open conditions for the lines and contacts are certified below. [Trace-zero coordinates](../../vectors/coble/dictionary/REPORT.md#L7) · [Contact identity](../../vectors/kill/REPORT.md#L11)

Over the complement of \(F\) and the nine hyperplanes, adjoining the eight cube ratios \(c_{ij}/c_*\) and \(t=(D/M_*^4)^{1/6}\) gives a connected cover with group \(C_3^8\times C_6\). The ratios are independent by their valuations at the eight corresponding hyperplanes. At a generic point of \(F\) the cube cover is étale and the quartic has order one, so the sixth-root extension still has degree six. The weights on \(F_A,\ell_j\) are \(r\in\{0,1/6,\ldots,5/6\}\) and \(s_j\in\{0,1/3,2/3\}\), subject to \(4r+\sum s_j\in\mathbb Z\), which accounts for the reference denominator.

At a tacnode of \(F_A\) and \(\ell_j\), the two blowups have exceptional total-transform multiplicities \((1,1),(2,2)\) and discrepancies 1, 2. The ideal is trivial for \(r+s_j<3/2\) and is the reduced contact ideal at equality. All ordinary nodes have trivial ideal. Thus only \(r=5/6\) contributes, with a condition at both contacts of each line of weight \(2/3\). Let \(n\) be the number of these lines, \(b\) the number of lines of weight \(1/3\), and \(Z\) the \(2n\) selected contacts. The relevant group is \(H^1(\mathcal I_Z(k))\) with \(k=(1+2n+b)/3\). Empty \(Z\) and \(k=1\) give zero. For \(k\ge2\) the quartic restriction sequence and Serre duality give
\[
h^1(\mathcal I_Z(k))=h^0(F_A,\mathcal O_{F_A}(1-k)(Z)),\qquad
\deg(\mathcal O_{F_A}(1-k)(Z))=(8-2n-4b)/3.
\]
For \(n>0\), the only nonnegative degrees are \(0\) at \((n,b)=(2,1)\) and \((4,0)\). In the first case a nonzero section would give \(B_i+B_j\sim H\) for distinct contact divisors, each satisfying \(2B_i\sim H\). That forces \(B_i\sim B_j\), impossible on the nonhyperelliptic quartic. In the second case the contribution is 1 exactly when the eight contacts lie on a conic.

**CHECKED / PROVEN.** Write \(M_{ij}=m+(0,r_1,r_2)_i+(0,s_1,s_2)_j\). On the plane \((m,r_1,r_2,s_1,s_2)=(x,y,z,13x+11y+z,6x+y+18z)\), work modulo 1009. For each line, requiring the conic to restrict to a multiple of \(b_{ij}-e_{ij}\) gives two linear conditions on six conic coefficients. Among 126 tetrads, 117 systems have rank six and nine have rank five, precisely the four arms of one cell. The program also certifies that pair intersections avoid the quartic and contact quadratics have distinct roots. For each of those 117 systems a nonzero minor modulo 1009 certifies rank six in characteristic zero and hence on a general plane. The nine cell identities supply the conics \(L_{ij}=0\) on their arm sets over characteristic zero. The plane-cover irregularity is exactly nine, bounding the fourfold-cover irregularity by nine. This is an exact minor certificate. [Certificate](../../vectors/multiplicity/conics.py) · [Output](../../vectors/multiplicity/conics.txt)

## 3. Independence and saturation

**PROVEN.** On the sixth-root cover, each rational section gives the map \((x/t^2,y/t^3)\) to \(E_0\), equivariant for \(t\mapsto \zeta_6t\) and \((x,y)\mapsto(\zeta_6^{-2}x,\zeta_6^{-3}y)\). The only constant equivariant map is \(O\), since the elliptic automorphism minus the identity has degree one. Torsion maps are constant. On a smooth projective model this injects the section group into \(\operatorname{Hom}(\operatorname{Alb},E_0)\), whose \(R\)-rank is at most \(\dim\operatorname{Alb}\). Compare the equivariant Hom description for isotrivial families in Libgober, *On the Mordell–Weil groups of isotrivial abelian varieties over function fields*, Theorem 1.2 and §5. [Libgober, arXiv:1209.4106](https://arxiv.org/abs/1209.4106)

On a reference chart the eight cell phases send each \(Z_{ij}\) to its phase multiplier, the product of the four arm phases, and fix \(t\). Hence pullbacks of the invariant differential from the nine maps are in distinct character spaces. The characters remain distinct with the reference phase zero, since two different four-element arm sets cannot differ only at that cell. The differentials are nonzero because the equivariant maps are affine at the generic point and therefore cannot be constant. An \(R\)-linear relation would give a relation among the differentials with \(R\) acting through its faithful complex embedding. This proves \(m\ge9\). The dimension bound proves equality and that the Albanese is isogenous to \(E_0^9\). The lift \(t\mapsto\zeta_6t\) acts on all nine differentials through the same primitive sixth-root eigenvalue. Consequently the order-three quotient that keeps \(\sqrt D\) has zero irregularity, as does \(X\).

**PROVEN.** The minimum norm argument applies to the grid and the transversal plane. Restrict on the grid to the inverse image of a very general line in value space, or on the transversal plane to a very general line. Use the smooth degree-six splitting cover of the resulting smooth curve and set \(h(P)=\deg f_P^*(O)/N\), where \(N\) counts the simple zeros of \(D\) before adjoining \(t\). The line can be chosen general for all sections since the injection into Albanese homomorphisms gives countability. The degree is quadratic, as follows by integrating the squared norm of the pullback invariant differential. At each simple zero of \(D\), regular affine coordinates must both be units, since otherwise the equation forces valuation one on a square. A section with a pole has orders \(2n,3n\) with \(n>0\), and the pole order of \(x/t^2\) after ramification is \(12n+2\). In both cases the intersection with \(O\) is at least one. A cell point has exactly one there and no other contributions. Thus every nonzero section has norm at least one, and the marks have norm one.

On the grid the arm phase matrix over \(\mathbb F_3\) is \(I+J\otimes I_3+I_3\otimes J\) with \(J\) the all-ones \(3\times3\) matrix. It is invertible because the two square-zero summands commute. The missing global root phase acts on all cells by the same phase and is supplied by the CM unit. On the transversal plane the phase matrix is \(J-I_3\) and is also invertible. Thus the symmetries rotate each mark coordinate independently. The degree form is invariant under them, giving the squared norm \(\sum |z_i|^2\) in mark coordinates. Any point supported on one coordinate has integral \(R\)-coefficient, since otherwise subtracting a nearest Eisenstein integer gives a nonzero point of norm strictly less than one. Subtracting a point from its single-coordinate rotation gives the one-coordinate coefficient \((\omega-1)z_i\). It follows that every \(z_i\) belongs to \(\rho^{-1}R\).

**PROVEN.** The explicit transversal point on \(E':y^2=x^3-432D\) is
\[
(12H,-36N_1),\qquad H=s_1^2-s_2,\qquad N_1=s_1^3-s_1s_2-s_3,
\]
where \(s_1,s_2,s_3\) are the elementary symmetric polynomials in the three product coordinates. The dual 3-isogeny sends it to the sum of its three marks. Under \(E'\simeq E_D\) given by dividing the coordinates by \(\rho^2,\rho^3\), the dual isogeny becomes \([-\rho]\), as one checks on the multiplier at \(O\). The six transversal indicators \(v_\pi\) therefore generate a subspace \(C\subset\mathbb F_3^9\) of allowed residues. Each cell belongs to one even and one odd transversal, and each even–odd pair meets at one cell. A dependence makes all even coefficients equal and all odd coefficients their opposite. Thus \(\dim C=5\). [Isogeny and transversal identity](../../vectors/kill/REPORT.md#L91)

For the upper bound on the residue code, the oriented cell-value base is birational to the torus obtained by setting \(a_i=P_i-\eta,\ b_j=Q_j-\eta\) for the chosen zero \(\eta\) of \(h\). Its homogeneous equation is \(\prod a_i=\prod b_j\) modulo simultaneous scaling. The character lattice is
\[
L=\{(v,w)\in\mathbb Z^3\oplus\mathbb Z^3:\sum v+\sum w=0\}/\mathbb Z(1,1,1,-1,-1,-1).
\]
The cross characters \(d_{ij}=e_i-f_j\) span \(L\). The divisor \(a_i=b_j\) in the torus is irreducible since its defining character is primitive. For instance, a cocharacter increasing the \(i\)-th \(a\) and a different \(b\) together pairs with \(d_{ij}\) as 1. Thus valuations on the eight nonreference divisors distinguish the cube ratios \((a_i-b_j)/(a_*-b_*)\) from all torus characters, which are units there. Kummer theory implies \(L/3L\) injects into the cube-class group after adjoining those eight cube roots.

Over this oriented extension, evaluation \(y+4s\), with \(s=\sqrt D\), gives the 3-isogeny Kummer homomorphism into cube classes. The homomorphism follows by multiplying evaluations on a chord, and triviality on the dual-isogeny image follows from \(y(\widehat\phi(x',y'))+4s=((y'+36s)/(3x'))^3\). The classes of the cell points are \(a_i/b_j\), since
\[
a_i/b_j=M_{ij}(L_{ij}+s)/(2\prod_k c_{kj}^3).
\]
Using \(y+4s=4(L_{ij}+s)\) and passing to the reference chart changes the cube class only by cubes. The ordinate stays fixed by \([\omega]\). Therefore a residue giving a \(\rho\)-divisible sum of the marks lies in the kernel of \(\mathbb F_3^9\to L/3L\), sending the cell basis to \(d_{ij}\). This kernel has dimension \(9-4=5\), which proves
\[
E_D(\mathbb C(X))=\rho^{-1}\{a\in R^9:a\bmod\rho\in C\}.
\]
All generators of this lattice are defined over \(\mathbb Q(\omega)(X)\). Conjugation acts coordinatewise because the cell basis is rational. The real part of \(\rho^{-1}R\) is \(\mathbb Z\), so the rational group is exactly the integer span of the cells. This proof works in the generic field. The independent cubic-residue control also replays successfully. [Cross-class identity](../../vectors/kill/REPORT.md#L11) · [Cubic-residue control script](../../vectors/genericmw/controls.py) · [Replay](../../vectors/multiplicity/saturation.txt)

## 4. Gap covers and the additional Fermat maps

**PROVEN.** The common gap cover adjoins the cube ratios of all 15 pairwise differences of the six labels \(P_0,P_1,P_2,Q_0,Q_1,Q_2\), with a single cell reference. The mixed-label differences are the nine cell values already present, and the same-label differences are the six gaps. Independence of the ratios is again divisorial. A general plane section of this arrangement has pair intersections and exactly twenty prescribed three-line intersections, one per three labels. When two pair labels overlap, their two equalities imply the third. Two disjoint pairs impose exactly their own equalities. These describe the rank-two intersections, so a general plane has no other concurrences.

The weights are \(0,1/3,2/3\) and sum to an integer. A triple point contributes a reduced point to the multiplier ideal exactly when all three of its lines have weight \(2/3\), since the single exceptional divisor has discrepancy 1. If \(n\) and \(b\) count lines of weights \(2/3\) and \(1/3\), the degree is \(k=(2n+b)/3-3\). The contribution is the defect of evaluating degree-\(k\) forms at the triples selected by the weight-\(2/3\) lines, with zero domain for \(k<0\).

**CHECKED / PROVEN.** The finite-field program goes through all subsets of the fifteen lines of weight \(2/3\). Given that subset, for each compatible number of weight-\(1/3\) lines the selected triple points depend only on the subset. The program counts the choices with a binomial coefficient and bounds their defect using ranks modulo 1009 on the same rational plane as in §2. The only defects arise when the selected lines form a triangle or the six edges on four labels. They give one each. The bounds for one gap, two on an axis, three on an axis, and all gaps are \(3,6,13,35\). As in §2, nonzero minors in reduction remain nonzero generically in characteristic zero. [Certificate](../../vectors/multiplicity/gaps.py) · [Output](../../vectors/multiplicity/gaps.txt)

**PROVEN.** For three labels the differences satisfy \(T_{12}+T_{23}=T_{13}\). For four labels they satisfy
\[
T_{12}T_{34}+T_{14}T_{23}=T_{13}T_{24}.
\]
Taking cube roots of the three terms and dividing by the cube root on the right gives a map to \(U^3+V^3=1\). These maps are nonconstant because the pencil ratios vary. On invariant differentials their nontrivial cube characters have support exactly on the respective triangle or six-edge set. In fact for the three cube roots with phases \(p,q,r\), the differential \(dU/V^2\) has phase exponent \(p+q+r\) modulo 3. The supports distinguish all maps, so they give the matching lower bounds and exhaust the Albanese up to isogeny. A mixed-label triangle on one gap uses the two cells in one parallel line and that gap. The three maps on a single-gap cover are therefore exactly the three given marks on the Fermat twist, up to isogeny. That twist has geometric \(R\)-rank 3 and rational integer rank 3 over the grid field, by the same differential and conjugation argument. The pure-axis triangles and the cross-ratio pencils account for the rest on the common cover.

## 5. Exact multiplicity for the ordered Fermat covers

**PROVEN.** Over the orientation field the splitting extension of a transversal is the cube root of the difference of two of its three cell classes in \(L/3L\). This follows by Cardano on the line intersection, with the radicand \(\mu=q_2\bar q_0\), \(q_2=(a^3+b^3-c^3+s)/2\), \(q_0=(b^3+c^3-a^3+s)/2\). The norms of the \(q_i\) are cubes, and \(q_2,q_0\) are conjugates of signed cell descent evaluations. The alternating sheet over \(\mathbb Q\) uses \(\sqrt{-3D}\), which gives the same geometric sheet. The six character lines generated by \(m_\pi=d_{0,\pi(0)}-d_{1,\pi(1)}\) are distinct. Their span \(V\) is the three-dimensional subspace where the two blocks separately sum to zero modulo three, after the product relation. Indeed the first block of \(m_\pi\) is \((1,-1,0)\), and the second block runs through the six permutations of \((-1,1,0)\). Their differences span the second block augmentation plane. The twelve signed characters are all different. The injectivity of \(L/3L\) in §3 gives connectedness. [The Cardano formula and its discriminant](../../vectors/lines/REPORT.md#L7)

The ordered line intersections map to \(E_F^2\) by keeping two points, with the third equal to their negative sum. Each plane line map is dominant. For example on the repeated-axis plane the map on product coordinates is the plane Cremona map \([a:b:c]\mapsto[bc:ca:ab]\). Hence each ordered projection is dominant and its two differentials have characters \(m_\pi,-m_\pi\), since the cyclic permutation acts by \((P,Q)\mapsto(Q,-P-Q)\). Their twelve distinct characters prove the lower bound \(q\ge12\) on the common cover.

**PROVEN.** For an upper bound, make the general plane reduction of §2. Let \(B\to A\) be the double plane branched over the smooth quartic \(F_A\). Put \(H=\pi^*\mathcal O_A(1)\), so \(K_B=-H\), \(H^2=2\), and \(q(B)=0\). Each of the nine lines splits into rational \((-1)\)-curves \(C_{ij}^+,C_{ij}^-\), with \(H\cdot C=1\). The plus component has the chosen root \(\eta=P_i=Q_j\) at its generic point. At each of the two tangencies the two curves cross transversely upstairs. The complete intersection rules are
\[
C_{ij}^+\cdot C_{ij}^-=2,\qquad
\begin{cases}
C_{ij}^+\cdot C_{kl}^+=C_{ij}^-\cdot C_{kl}^-=1 & (i=k\ \text{or}\ j=l),\\
C_{ij}^+\cdot C_{kl}^-=C_{ij}^-\cdot C_{kl}^+=1 & (i\ne k,\ j\ne l).
\end{cases}
\]
Unlisted intersections between distinct curves are zero. When two cells share an index, their equalities specify the same root of \(h\). When disjoint they specify the two different roots. This gives the two rules because the line intersections are off \(F_A\). The eighteen curves have simple normal crossings.

Over \(B\) the additional cover is abelian of exponent three. For a torus character \((v,w)\in V\) with cell weights \(s_{ij}\in\{0,1,2\}\) and \(\sum s_{ij}=0\bmod3\), its fractional weights are \(n_{ij}^-/3=s_{ij}/3\) and \(n_{ij}^+/3=(s_{ij}+v_i+w_j\bmod3)/3\). At the generic plus curve \(a_i,b_j\) each vanish to order one by the simple-root identity \(h(P_i)=M_{ij}\prod_{\ell\ne j}(P_i-Q_\ell)\) and its column counterpart. Neither vanishes on the minus curve. Away from the cell curves, the potential pole at the root at infinity over \(S=0\) has the same order on all six factors and cancels in a degree-zero character. Cube ratios give the same weight on the two curves over a cell. On the full nine-descent-root cover the formulas hold for every \((v,w)\in L/3L\).

The eigensheaf is \(\mathcal O_B(-M)\) with numerical class \(M=\sum(n^+ C^++n^- C^-)/3\), by rounding valuations on the smooth base. The normalized cover has rational quotient singularities over this simple normal crossings support. The class \(M\) is nef. Its intersection with any component of the branch support is integral and at least \(-2/3\), using its self-intersection \(-1\), and all other irreducible curves have nonnegative intersection. If \(M^2>0\), Kawamata–Viehweg vanishing and Serre duality give \(h^1(\mathcal O_B(-M))=0\). If \(M^2=0\) and \(M\ne0\), then \(h^0(-M)=0\) by ampleness of \(H\), and \(h^0(K_B+M)=0\) since \((K_B+M)\cdot M<0\). Riemann–Roch gives
\[
h^1(\mathcal O_B(-M))=\tfrac12 H\cdot M-1=\tfrac16\sum_{ij}(n_{ij}^++n_{ij}^-)-1.
\]
The zero class gives no contribution.

**CHECKED / PROVEN.** The program evaluates these integer intersection formulas for the \(3^8\) choices of cell weights and for all \(81\) torus characters, representing the latter by \(v_2=0\) and \(\sum v+\sum w=0\bmod3\). Only the twelve signed line characters contribute, each by one. The other fifteen characters of \(V\) and all 54 outside it give zero. Restriction therefore bounds the irregularity by twelve on the common ordered cover and the full cell descent cover. The twelve known maps attain this bound on both. For one transversal, keep only the character pair \(m_\pi,-m_\pi\), giving exactly two factors for its splitting cover. The cubic incidence cover is the quotient by a transposition, which exchanges those two eigenspaces and fixes one direction. Its Albanese has precisely one Fermat factor. [Integer certificate](../../vectors/multiplicity/ordered.py) · [Output](../../vectors/multiplicity/ordered.txt)

**OPEN.** The Albanese of arbitrary further finite covers and mixed composita between the gap, ordered and sixth-root families remains undetermined here. The generic result leaves both rank jumps on specialization and the existence of a positive distinct rational grid open.

## Reproduction

Run from this directory. The first three commands use only the Python standard library. The last replays the separate arithmetic control from the sibling report.

~~~sh
nice -n 19 python3 -B conics.py
nice -n 19 python3 -B gaps.py
nice -n 19 python3 -B ordered.py
nice -n 19 python3 -B ../genericmw/controls.py
~~~
