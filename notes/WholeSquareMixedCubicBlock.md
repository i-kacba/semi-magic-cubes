# Five mixed cube classes on a block and its complementary card

For each omitted row and column, let $V_i,H_j$ be the positive physical row and column gaps of the corresponding rectangle. Let $r_{ij}\in(0,1)$ be the product of its increasing diagonal roots divided by the product of its decreasing diagonal roots. Fix a finite menu in $\mathbb Q^\times/\mathbb Q^{\times 3}$. Only finitely many primitive full grids have the classes of $V_iH_j$ in the menu on the four cards of a complete $2\times2$ block and its one complementary card. The placement can vary. The four unselected classes are unrestricted. The conclusion is qualitative.

## Physical ratios and all signs

Write $A$ and $B$ for the increasing and decreasing opposite-root products. Then $B^3-A^3=V_iH_j$, so a representative $d$ with $V_iH_j=dq^3$ gives $1-r_{ij}^3=d(q/B)^3$. Choose positive representatives and write $z=q/B>0$. A representative $d=w^3$ would give $r_{ij}^3+(wz)^3=1$ with all three roots nonzero. Rational Fermat at exponent three excludes this case. [Lean defect and Fermat checks](../lean/WholeSquareMixedCubicBlockRatios.lean)

Along either omitted-index axis, the ratio for the outer pair is the product of the two ratios for the adjacent pairs. This cancels the middle physical roots in the two products. To express the isolated card, use exponents $(1,1)$ when the isolated index denotes the outer pair and the appropriate $(1,-1)$ or $(-1,1)$ when it denotes an adjacent pair. Multiplying the two axis rules gives one monomial
$$
 \prod_{i=1}^{5} r_i^{\epsilon_i}=1,\qquad \epsilon_i\in\{1,-1\}.
$$
The isolated card has exponent $-1$. Every placement is covered by this argument. Fix one placement and one assignment of five positive representatives from the menu. There are finitely many placements and assignments. [Lean monomial for all orientations](../lean/WholeSquareMixedCubicBlockRatios.lean)

## Elliptic data over the rationals

For representatives of the same class use the rational isomorphism obtained by scaling $Y$, which preserves $r=X/W$. For each class take $E_d:X^3+dY^3=W^3$ with the rational flex $O=[1:0:1]$ as origin. Use $r=X/W$ and $z=Y/W$. The three zeros and three poles of $r$ are the six simple intersections with $X=0$ and $W=0$. Each intersection is a flex, as its tangent cuts the curve with multiplicity three there. Together with the three intersections at $Y=0$ these give all nine geometric $3$-torsion points. The support $S$ of $\operatorname{div}(r)$ therefore has size six and contains only nonzero $3$-torsion. The class $d$ is noncubic, so neither the zeros nor the poles are rational. Only $O$ is rational on $Y=0$. Hence $E_d(\mathbb Q)[3]=0$.

The nontrivial involution $[X:Y:W]\mapsto[W:-Y:X]$ fixes $O$, so it is inversion and $r(-P)=1/r(P)$. Its fixed points satisfy either $X=W,\ Y=0$ or $W=-X,\ 2X^3+dY^3=0$. The second case has at most one projective rational point, since $X\ne0$ and the rational ratio $Y/X$ is unique if it exists. Thus $\# E_d(\mathbb Q)[2]\le2$.

Over $\mathbb Q(\zeta_3)$ the geometric endomorphisms of the Fermat model are defined and commute with its cubic automorphisms. Identifying $E_d,E_{d'}$ with that model by scaling $Y$ makes Galois act on their geometric homomorphisms by the quotient cubic character. For inequivalent rational cube classes this character is nontrivial even after the quadratic extension. Indeed a rational cube class that becomes trivial in the quadratic field is already trivial by taking norms. The nontrivial character has no fixed vectors, hence $\operatorname{Hom}_{\mathbb Q}(E_d,E_{d'})=0$. For each $E_d$, its geometric endomorphism algebra is $\mathbb Q(\zeta_3)$ and complex conjugation fixes precisely $\mathbb Q$. Thus $\operatorname{End}_{\mathbb Q}(E_d)=\mathbb Z$. [Related twist calculation](WholeSquareTwistCoupling.md) · [Isogenies and complete reducibility](https://www.jmilne.org/math/xnotes/AVs.pdf)

## From a rational coset to a common elliptic parameter

Take the Zariski closure of the admissible rational tuples in the product of the five elliptic curves, subject to the monomial equality. Mordell–Weil and Mordell–Lang give finitely many cosets contained in this closure. Each relevant component has dense rational points, so is defined over $\mathbb Q$ and can be written $Q+A$ with $Q$ an admissible rational point. In particular every $r_i(Q)$ lies strictly between zero and one. The monomial equality holds as a rational-function identity on the coset. [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7)

By rational complete reducibility there is a $\mathbb Q$-isogeny $\psi:\prod_d E_d^{s_d}\to A$. Indeed any rational simple factor of $A$ has a nonzero projection to one ambient elliptic factor and is isogenous to it. On one block $E=E_d$, the nonconstant projections of $\psi$ are integral linear forms in the $s_d$ elliptic coordinates because $\operatorname{End}_{\mathbb Q}(E)=\mathbb Z$. The projections to the other classes vanish on this block.

Choose an integer vector $v\in\mathbb Z^{s_d}$ outside the kernels of every nonzero projection and every nonzero sum and difference of two projections within the block. The finite family of proper hyperplanes cannot cover the integer lattice. For instance one can take $v=(1,t,t^2,\ldots)$ outside a finite list of integer parameters. Restrict the coset to
$$
 Q+\psi([v_1]P,\ldots,[v_{s_d}]P)
$$
with the other blocks set to the origin and $P\in E$. This direction preserves every nonconstant projection in the block. Its projections are $[m_i]P+Q_i$ for nonzero signed integers $m_i$ and rational translations $Q_i$. It is a common parameter over $\mathbb Q$ even if $\psi$ has nontrivial kernel. If two coefficients agree up to sign on this direction, the corresponding global homomorphisms agree up to sign, by the hyperplanes excluded above and surjectivity of $\psi$. The open chart contains $P=O$, so the pulled-back monomial still holds as a rational-function identity.

## Pair cancellation and the extremal multiplicities

On the chosen elliptic direction, replace each negative coefficient by its positive opposite using inversion on its target coordinate. This also negates the translation and the monomial exponent. The varying functions are then
$$
 f_i(P)=r([m_i]P+Q_i),\qquad m_i>0,\quad Q_i\in E(\mathbb Q),
$$
with exponents $+1$ or $-1$. Their monomial is a nonzero constant after the other factors are fixed. Each support is the inverse image of $S$ and has size $6m_i^2$, since multiplication is étale.

Consider maps with coefficients $m,n$ and translations $A,B$. If a point belongs to both supports, its images $U,V$ lie in $S$, and for $h=\gcd(m,n)$, $m'=m/h$, $n'=n/h$,
$$
 [n']A-[m']B=[n']U-[m']V\in E(\mathbb Q)[3]=0.
$$
If either $m'$ or $n'$ is divisible by 3, this equality with $U,V\in S$ is impossible. Otherwise each $U$ determines at most one $V$. For each such image pair, two solutions differ by a point in $E[m]\cap E[n]=E[h]$, giving at most $h^2$ preimages. The intersection therefore has size at most $6h^2$. For $n<m$ it covers at most $1/4$ of the support belonging to $m$.

When $m=n$, distinct translations have disjoint support. Equal translations give identical functions. With opposite adjusted exponents remove such a pair. It is also an exact cancellation on the original coset. The direction distinguishes homomorphisms up to sign, and opposite original homomorphism signs in an identical adjusted pair would make the two original $r_i(Q)$ reciprocal. Their positive values below one exclude that possibility. The original functions thus coincide and their original signs are opposite.

After removing these pairs, fix a remaining index with maximal $m$. Other indices with the identical map and translation contribute the same sign at every point of its support. To cancel its divisor, the strictly smaller maps must consequently cover its full support. With at most four factors in the block this is impossible, because the other three cover at most $3/4$. This handles $2+3$, $4+1$ and every distribution with at least two distinct classes.

With five factors the only potential equality case has four smaller maps, each covering exactly $1/4$. Then $m'=2$, so every smaller coefficient is $m/2$, and its translation satisfies $[2]B=A$. The rational fibre has at most two points since $\# E(\mathbb Q)[2]\le2$. Thus at most two different supports can contribute, and they cover at most half of the maximal support. This closes the fivefold same-class case. The argument leaves no varying functions outside disjoint exact cancellation pairs.

Apply this on each class block of the coset. Two such pairs would cancel four of the five factors in the original monomial. The fifth would satisfy $r_i^{\epsilon_i}=1$, contrary to $0<r_i<1$. Hence each relevant coset has at least three constant physical ratios. The finitely many cosets give a finite menu for at least two distinct cards per grid. Finiteness of primitive grids now follows from the genus-four rectangle fibres and the genus-two shift fibres via the two-rectangle theorem. [Two distinct rectangles](../lean/WholeSquareTwoRectangleLines.lean)

## Four cards

The divisor pairing proof also works for a four-term signed monomial. Its obstruction is two pairs of equal ratios with opposite exponents. Both pairs can cancel, leaving zero constant coordinates. The four cards of a single $2\times2$ block have no universal monomial by themselves. The two selected row pair vectors and the two selected column pair vectors are each bases, so their four tensor products are independent in the cocycle space. This also excludes an identity on the generic additive cube table. After cubing a proposed monomial, its factors are the distinct linear cell forms in the base and the four independent axis increments. Unique factorization forces each cell exponent to vanish.

There are other four-card circuits. For example, take the four arms that express the outer-outer ratio as the product along either axis. The two opposite matching equalities are compatible with positive sorted additive real cube values. Take base $1$, successive row gaps $2,1$ and successive column gaps $4,5$. The nine values are $(1,5,10;\,3,7,12;\,4,8,13)$, all distinct. For the two cross adjacent rectangles the respective differences $1-r^3$ are $2\cdot5/(10\cdot7)=1/7$ and $1\cdot4/(7\cdot4)=1/7$. The cocycle gives the two matching equalities on the arms. This checks the even-sign obstruction in the real chart. Excluding two such pairs for a specified four-card circuit on integral grids would require additional arithmetic.

## Checked implication

Lean checks the five physical indices, the signed monomial for all nine placements, the mixed defect identity, the rational Fermat exclusion, and the impossibility of two cancellation pairs among five coordinates. The final declaration `finite_five_mixed_classes` takes the written geometric conclusion as `EllipticCosetPairing` and uses `FibreFinite` and `ShiftFiniteness` as explicit hypotheses. In particular the rational coset decomposition, rational isogeny statement, generic direction and divisor-support classification are proved above in writing. [Lean reduction](../lean/WholeSquareMixedCubicBlock.lean) · [Kernel output](../evidence/WholeSquareMixedCubicBlock.kernel.log)
