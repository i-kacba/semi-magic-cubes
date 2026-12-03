# Two transversal coordinates for the semi-magic square of cubes

**PROVEN.** Two disjoint transversals give a birational map from the projective space of additive grids to the Klein quadric. On the cubed Kummer cover, the inverse requires just three additional rational cube tests. Two transversals meeting in a cell give a different map. Its value-grid fibres are rational curves, and the smooth model of the nondegenerate full cube-grid fibre has genus **82**. The genus-10 intermediate curve already captures the eight cube cells outside the intersection.

**PROVEN / CHECKED.** A positive-rank elliptic curve produces infinitely many positive pairs of different transversal shapes and lifts them to positive nine-cube grids with repeated cells. Two explicit rational curves also produce positive off-diagonal pairs. Each has an infinite congruence subfamily excluded from both types of grid lift. In the complete box of 138,978,548 primitive shapes with largest coordinate at most 1,000, three classes contain six shapes. None has a compatible pair of disjoint transversals. A second search starts from three equal-sum-of-two-cubes identities. It excludes all compatible choices in its 8,000 box, giving guaranteed coverage through largest root 89. For each fixed projective triple of distinct complementary roots, there are only finitely many rational lifts. No square of nine distinct positive rational cubes was constructed. [Shape search](search-1000.log) · [Compatibility output](compatibility.log) · [Complementary-cube search](taxicab-compatibility.log)

## 1. Disjoint transversals and the inverse Klein map

**PROVEN.** Work in the semi-magic presentation of the grid. The six transversals of the additive presentation correspond to its three rows and three columns. Write its rows as $x,y,z$, all of length three. Use the transversals corresponding to rows $y$ and $z$. Their off-transversal triples in aligned order are
\[
 A_i=x_i y_i,\qquad B_i=x_i z_i \qquad (i=0,1,2).
\]
In the additive presentation this means using two disjoint permutations, such as the identity and a 3-cycle. Use the common complementary row or column to align the coordinates. Opposite-cell products there are exactly the coordinatewise products here. Write $L=A_0+A_1-A_2$, $L'=B_0+B_1-B_2$. The equation is
\[
 (L-L')(L+L')-4A_0A_1+4B_0B_1=0.
\]
The three hyperbolic pairs give Plücker coordinates $(p_{01},p_{23})=(L-L',L+L')$, $(p_{02},p_{13})=(2A_0,2A_1)$, $(p_{03},p_{12})=(2B_0,2B_1)$. Thus the form is split over $\mathbf Q$, and the target is $\operatorname{Gr}(2,4)$ over $\mathbf Q$. The triangle interpretation uses the positive real locus with $D<0$. [Discriminant identity, kill §2](../kill/REPORT.md)

**PROVEN.** Put $t_i=A_i+B_i$, $E_i=(t_j+t_k-t_i)/2$ for $\{i,j,k\}=\{0,1,2\}$, and $P=E_0E_1E_2$. Then $t_i=E_j+E_k$. On a grid $t_i=x_i(S-x_i)$, so $E_i=x_jx_k$. Polarization of $\lambda$ gives
\[
 \lambda(A)-\lambda(B)=-2\sum_i E_i(A_i-B_i).
\]
The inverse into projective cell values is
\[
 x_i=E_jE_k,\qquad y_i=E_i A_i,\qquad z_i=E_i B_i. \tag{1}
\]
Every column sums to $\sum_{j<k}E_jE_k$. Polarization makes the last two row sums equal, and the total sum makes both equal to the first row sum. The two forward triples of (1) are $PA,PB$. For an input grid (1) multiplies the whole grid by $x_0x_1x_2$. The degree is one on $P\ne0$. All positive grids lie in this open set, and positive pairs $A,B$ there give a positive grid exactly when every $E_i>0$. Distinctness still requires nine distinct entries in (1).

**PROVEN.** In the scale of (1), the other row-pair triple is $(E_i^2 A_iB_i)_i$. For each pair of columns $j,k$, the three products are $(P E_i,\ E_jE_k A_jA_k,\ E_jE_k B_jB_k)$ with $i$ the remaining column. These supply the other four transversals. Divide all their entries by $P$ to put them on the same squared-value scale as the data $A,B$. The nine additive cells are (1) with the inverse of the relabelling in [the Coble note](../coble/NOTE.md).

## 2. Cube roots and the two different fibre problems

**PROVEN.** The coordinatewise cube map gives $W\to\operatorname{Gr}(2,4)$, geometrically of degree $3^5$ with group $\mu_3^5$. The cubic-root grid cover $X\to\mathbf P^4$ has degree $3^8$, from independent valuations along the nine distinct cell hyperplanes. By §1, the map $X\dashrightarrow W$ from a disjoint pair has degree $3^3$. For a chosen rational representative of $W$, put $A_i=a_i^3,\ B_i=b_i^3$. Over any characteristic-zero field, on the nonzero open, the lift exists exactly when all three $E_i$ are cubes in the field. Necessity follows from $E_i=x_jx_k$ on a genuine grid, with the representative of $W$ changing the $E_i$ only by a common cube. If $E_i=e_i^3$, the root matrix is
\[
 R_{0i}=e_j e_k,\qquad R_{1i}=e_i a_i,\qquad R_{2i}=e_i b_i. \tag{2}
\]
Its two triples in root products are multiplied by $e_0e_1e_2$. Formula (2) also exhibits the three independent geometric cube-root choices in the fibre. With positive rational roots, clearing denominators gives the sought integer grid exactly when the roots in (2) are distinct.

**PROVEN.** The three complementary cubes are the first components of the three column-pair triples on the common scale of §1. The other components and the remaining row-pair triple are then cubes automatically. One may also ask for projective cube ratios within all six triples separately. This gives the same criterion on this open. In $\mathbf Q^\times/\mathbf Q^{\times 3}$, let $d_i$ be the class difference of two columns in row $i$. Constancy of the classes inside each row-pair triple gives $d_i+d_j=0$ for every $i\ne j$, hence all $d_i=0$. Applying the column-pair equations likewise makes the rows have equal classes. Thus all cell ratios are cubes. The prescribed representative of the first two triples has a rational lift by (2).

**PROVEN.** The sextic $W$ is geometrically integral and normal, with dualizing sheaf $\mathcal O_W$ by hypersurface adjunction. If $F(a)=\lambda(a_0^3,a_1^3,a_2^3)$, its three partial derivatives vanish at the affine origin and on the nine rays where one coordinate vanishes and the other two have equal cubes. The projective singular locus of $W$ is the union of the 81 joining lines between these left and right points. Its dimension rules out a nonreduced component or an intersection of two hypersurface components in $\mathbf P^5$, and gives regularity in codimension one. This calculation establishes the statement before resolution. It gives no claim of a smooth Calabi–Yau resolution.

**PROVEN / LITERATURE.** On $F\ne0$, $W$ is birational to the diagonal $\mu_6$ quotient of the product of two copies of the surface $F(a)=u^6$ in $\mathbf P^3$. Use $([a:u],[b:v])\mapsto[va:ub]$. Fixing the projective shape of $a$ on $W$ gives instead the surface $F(b)=d w^6$ for a fixed nonzero $d$, up to rescaling $d$. Over $\overline{\mathbf Q}$ these are the cyclic sextuple planes of the nine-cuspidal sextic. Their smooth models have irregularity three, so this projection does not give K3 fibres. Other projections are open here. [Cogolludo-Agustín–Libgober, Example 6.1 and §3](https://arxiv.org/abs/1008.2018) · [Application to the transversal surface, wildcard §2](../wildcard/REPORT.md)

### Adjacent transversals

**PROVEN.** For two transversals meeting at $(0,0)$ write the additive grid as
\[
 \begin{pmatrix}m&X&Y\\ Z&U&V\\ W_0&R&T\end{pmatrix}.
\]
Order the two triples as $A=(XZ,YW_0,VR)$ and $B=(XW_0,YZ,UT)$. Their image has equations $A_0A_1=B_0B_1$ and $A_0+A_1-A_2=B_0+B_1-B_2$. They follow from the common arms and $UT-VR=(Z-W_0)(Y-X)$. This three-dimensional Schubert divisor is cut out by $p_{01}=0$ in §1. Normalize $X=1$, put
\[
 \alpha=B_0/A_0,\quad\beta=B_1/A_0,\quad\gamma=A_2/A_0,\quad
 \gamma'=\gamma+(1-\alpha)(\beta-1)=B_2/A_0 .
\]
Then $Y=\beta$, $W_0=\alpha Z$, $VR=\gamma Z$ and $V-R=(1-\alpha)Z+\beta-1$. Conversely $t=V$ parametrizes the generic fibre by
\[
 Z=\frac{t(t+1-\beta)}{(1-\alpha)t+\gamma},\qquad m=Z+\beta-t. \tag{3}
\]
All cells follow by additivity. This proves dominance onto the adjacent locus and the claimed fibre structure. In particular this choice of pair gives no generically finite inverse.

**PROVEN.** Now prescribe a rational point on the adjacent lift of $W$ with the above two identities and nonzero data. Then $\alpha,\beta,\gamma,\gamma'$ are cubes. Use $s^3=V$ and $z^3=Z$. The four arms are cubes exactly when $z$ exists, and $R$ is a cube automatically from $VR=\gamma Z$. The exact six-cube fibre outside $U,T,m$ on the nonzero open is
\[
 (z/s)^3=\frac{s^3+1-\beta}{(1-\alpha)s^3+\gamma}. \tag{4}
\]
The cells $U,T$ are cubes simultaneously because $UT=\gamma'Z$. Imposing them gives
\[
 u^3=s^3+1-\beta,\qquad h^3=(1-\alpha)s^3+\gamma,\qquad z=su/h. \tag{5}
\]
Here $u^3=U$, and (3) gives the final condition $m_{\rm root}^3=z^3+\beta-s^3$. The chosen phases of the original pair products, if working over a field containing $\mu_3$, are achieved using $R_{\rm root}=(a_2/a_0)z/s$ and $T_{\rm root}=(b_2/a_0)z/u$, along with the prescribed ratios for the four arms.

**PROVEN.** If $\alpha,\beta,\gamma,\gamma'$ are nonzero and $\alpha,\beta\ne1$, the two branch sets in the $s$-line consist of three distinct roots each and are disjoint. Equation (4) has genus 4 by Riemann–Hurwitz. The cover (5) has degree nine. Above the six branch points there are three points of ramification index three, and infinity is unramified. Its genus is 10. Let $t=s^3$. The final cube function in (3) is
\[
 m=\frac{\alpha t^2+(1-\alpha\beta-\gamma)t+\beta\gamma}{(1-\alpha)t+\gamma}. \tag{6}
\]
The quadratic numerator has discriminant $\lambda(1,\alpha\beta,\gamma)=D/A_0^2$. If this is nonzero, its roots are simple and nonzero, and neither is in the two finite branch loci from (5). Indeed at $t=\beta-1$ the numerator is $\gamma'$, and at the denominator root its value is $t(t+1-\beta)\ne0$. Its six zeroes in the $s$-line lift to 54 simple zeroes on (5). The poles have order three on (5), including those at infinity. The cyclic cubic extension by (6) is geometrically connected and has
\[
 2g-2=3(2\cdot10-2)+2\cdot54=162,\qquad g=82.
\]
These hypotheses hold for a positive pair coming from distinct cells: $\alpha=1$ or $\beta=1$ repeats an arm, and $D=0$ for a positive rational shape would give three positive rational cubes in a Fermat relation. Thus each fixed nondegenerate adjacent pair has finitely many projective eight-cube and nine-cube lifts over $\mathbf Q$ by Faltings. The pair still varies in a threefold.

## 3. Constructions on \(W\) and their lift conditions

### An elliptic curve with positive points that lift

**PROVEN / CHECKED.** Fix $(x_0,y_0)=(1,2)$ and $(x_1,y_1)=(17/38,73/38)$ on $y^3-x^3=7$, and let $(x_2,y_2)$ vary on the same curve. Take the additive root matrix with first and second rows $(x_0,x_1,x_2)$ and third row $(y_0,y_1,y_2)$. The cubed row difference is constantly 7, so this is a full additive cube grid. The curve has positive rank. In the model $V^2=U^3-432\cdot7^2$, the point $(1,2)$ maps to $(84,756)$ and its fifth multiple has nonintegral abscissa $116004/841$, which excludes torsion by Nagell–Lutz. The real elliptic curve is connected, since its real Weierstrass cubic has just one real root. Multiples of an infinite-order point are dense on its real circle. One can choose infinitely many rational points with $x_2>0$ arbitrarily close to zero and $y_2>0$.

**PROVEN.** The identity and the permutation $[1,2,0]$ in zero-based notation give, in their pair order,
\[
 (x_0x_1,x_2y_0,x_2y_1),\qquad(x_1x_2,x_0y_1,x_0y_2).
\]
For $x_2$ near zero their unordered shapes differ: the first tends to a triple with two zero entries, and the second tends to a triple with one. The image curve on the disjoint version of $W$ is birational to the elliptic curve. The grid inverse recovers the projective values, and recovering $x_2^3$ specifies the projection of degree three of the gap curve. The displayed pair products recover $x_2$ and $y_2$ directly after normalizing by its constant coordinate $x_0x_1$ or $x_0y_1$. All three $E_i$ are cubes by construction. The identical rows in the additive grid prevent distinctness. A positive point with $x_2=65882/40049$, $y_2=90271/40049$ was checked exactly. [Family checks](families.log)

### A split-torus conic

**PROVEN.** On the binary form $[A_0,L,A_1]$ use the determinant-normalized action of $\operatorname{diag}(t^3,1)$, $0<t<1$. It sends $(A_0,A_1,L)$ to $(t^3A_0,t^{-3}A_1,L)$. Set $k=1-t^3$. To make the remaining two entries cubes, use pairs $(a,t b,c)$ and $(t a,b,d)$ with
\[
 c^3-d^3=k(a^3-b^3).
\]
This is a weighted equal-differences-of-cubes surface. Write $a=x+1,b=x-1,c=y+k,d=y-k$. The equation becomes $y^2-x^2=(1-k^2)/3$, which is a split conic. Taking $t=1/2$ and $y+x=q/8$, $y-x=5/(8q)$ gives homogeneous representatives
\[
 (2a,b,2c),\quad (a,2b,2d),
\quad
 \begin{array}{ll}
 a=q^2+16q-5,& b=q^2-16q-5,\\
 c=q^2+14q+5,& d=q^2-14q+5.
 \end{array} \tag{7}
\]
For rational $q\ge17$ all entries are positive and $2a$ is larger than every entry of the second shape. These give infinitely many projectively different pairs, as seen from the nonconstant ratio $b/(2a)$. The adjacent identities hold in their displayed order. This construction uses the same difference-of-cubes expansion that underlies classical taxicab parametrizations, with a weight chosen to preserve the quadratic-form discriminant. [Ono–Trebat-Leder, equation (1.2) and §1.1 on Euler and Ramanujan](https://arxiv.org/abs/1510.00735)

**PROVEN / CHECKED.** Consider any $q\ge17$ with $q\equiv3\bmod37$. Cubing (7) modulo 37 gives $(27,27,1),(8,31,23)$ and $D_W\equiv4$. For each of the six matchings at least one $E_i$ is a noncube, as the rows of this table show. A rational cube of integral nonzero residue must reduce to a cube. Thus this entire subfamily has no disjoint lift over $\mathbf Q_{37}$.

| Matched second triple modulo 37 | Complementary products \(E_i\bmod37\) |
| --- | --- |
| \(8,23,31\) | \(5,27,8\) |
| \(8,31,23\) | \(5,19,16\) |
| \(23,8,31\) | \(27,5,8\) |
| \(23,31,8\) | \(27,19,31\) |
| \(31,8,23\) | \(19,5,16\) |
| \(31,23,8\) | \(19,27,31\) |

**PROVEN / CHECKED.** The same subfamily has no adjacent eight-cube lift. The two adjacent identities restrict the matching modulo 37 to $(\alpha,\beta,\gamma)=(14,8,11)$ or $(8,14,11)$. The reduced projective equations (5), with homogenizing coordinate $H$, have no point at $H=0$, since $1-\alpha$ is a noncube in each case. At $H=1$, the respective possible $s^3$ satisfying the first equation are $\{1,6,8,36\}$ and $\{14,23,27,36\}$. In both cases the corresponding values of $(1-\alpha)s^3+\gamma$ lie in $\{7,18,24,35\}$, all noncubes. Integral projective coordinates over $\mathbf Q_{37}$ would reduce to a point, so all adjacent alignments are excluded. Outside this congruence family, any disjoint lift of (7) is one of finitely many rational parameter values: for each matching at least one polynomial $2E_i(q)$ has degree six and square-free reduction at 37. The equation $w^3=E_i(q)$ then has genus 4, with six simple finite branch points and unramified infinity. Finiteness is by Faltings. I did not determine those rational points, or the rational points on the varying adjacent family away from the obstruction. [Modular checks](families.log) · [Square-free certificates](fields.log)

### Form inversion and an Euler-type weighted sum

**PROVEN.** Changing $[A_0,L,A_1]$ to $[A_0,-L,A_1]$ replaces $A_2$ by $2(A_0+A_1)-A_2$. For primitive integral forms of negative discriminant this is Gauss class inversion. To keep the third entries cubes require $c^3+d^3=2(a^3+b^3)$. Set
\[
 (a,b,c,d)=(1+x,\ 1-x,\ 3/2+y,\ 3/2-y).
\]
The weighted sum condition is the conic $48x^2-36y^2=11$, with rational point $(1/2,1/6)$. Write
\[
 x=\tfrac12-\frac{48-12t}{48-36t^2},\qquad
 y=\tfrac16+t(x-\tfrac12)
\]
by intersecting a line of slope $t$ with the conic. Rational $t$ in a neighbourhood of 2 gives two different positive shapes. In the displayed matching, the shared first two coordinates imply $E_2=0$, ruling out a positive disjoint lift. Even allowing every matching, all rational $t$ in this neighbourhood with $t\equiv0\bmod13$ have no grid lift. Modulo 13 the cubed shapes are $(5,5,8)$ and $(5,5,12)$. The three different matched triples give $E$ equal to $(10,10,0),(10,3,7),(3,10,7)$, respectively, and each contains a noncube. No ordering satisfies both adjacent identities modulo 13. For example $t=26n/(13n+1)$ for large $n$ gives infinitely many parameters in the neighbourhood. [Exact examples and local checks](families.log)

**PROVEN.** Ordinary equal sums of two cubes with a common third coordinate do not automatically supply pairs. If $A_0+A_1=B_0+B_1$ and $A_2=B_2$, equality of $\lambda$ forces $A_0A_1=B_0B_1$. Then the two shapes coincide. Direct Gauss composition retains the cube condition on a product of coprime leading coefficients, with no corresponding implication for its other coefficients. For instance the forms $[729,-1439,5832]$ and $[4096,-6353,3375]$ of discriminant $-14935391$ come from two of the six shapes in the search. Composition by the common middle coefficient $-1775825$ gives $[2985984,-1775825,264031]$. Its last coefficient is between $64^3$ and $65^3$. Varying the representative or shearing still leaves simultaneous cube conditions. At any fixed sixth-power class, the prior elliptic-translate argument already gives finiteness of positive shapes, so composition within one discriminant cannot yield an infinite family of distinct positive shapes. [Class composition rule, Bhargava, Introduction](https://annals.math.princeton.edu/2004/159-1/p03) · [Fixed-twist argument, Frey §1](../coble/frey/REPORT.md)

### What the \(S_6\) symmetry moves

**PROVEN.** Transporting the linear $S_6$ action on the six centred coefficients through (1) gives a birational action on the Klein value quadric. As a Kummer extension of the grid function field, the disjoint $W$ cover is branched at all nine cell hyperplanes. In the six row-pair products every cell appears in at least one product and is absent from some other product, so its valuation is nonzero modulo three in some Kummer ratio. The omitted $S=0$ hyperplane is unramified. An $S_6$ element exchanging the omitted trope with an included one therefore does not lift as an action on this Kummer cover over the base. On a given grid a switch of omitted trope can preserve the full cube property when the old magic sum is a cube. The previously checked signed construction uses this extra cube. [Centred coordinates and trope action](../coble/NOTE.md) · [Signed constructions, wildcard §6](../wildcard/REPORT.md)

**PROVEN.** A positive split of the six coefficients must omit the trope with largest absolute value, since the positive magic sum strictly exceeds each of the nine positive cells. In the repeated-row elliptic construction two centred coefficients coincide. A re-splitting either keeps them in the same part, giving repeated cells, or puts them in opposite parts, giving a cell equal to the sum. The latter is impossible for a positive grid. Thus re-splitting cannot repair distinctness in that family.

## 4. Finite compatibility search

**PROVEN.** Six different unordered shapes are necessary. If two disjoint triples agree as multisets, their aligned values differ by a permutation. A fixed coordinate repeats two cells in a column in (1). For a 3-cycle, each $E_i$ is the unused third value at position $i$. Each row in (1) then permutes the same three pairwise products. Again cells repeat. If two adjacent triples agree as multisets, the adjacent product equality and equality of total products force $A_2=B_2$. Their first two entries are equal up to permutation. The two orders force $Z=W_0$ or $X=Y$, respectively. Distinctness thus excludes all coincidences. This applies to projective root shapes too, because a positive scale between triples with the same nonzero $D$ must be one.

**PROVEN.** The nine positions are the edges of the intersection graph $K_{3,3}$ between row and column transversals. The 18 products are weights on edges of its line graph, which is the three-by-three array of row and column triangles. For positive edge data, the nine alternating rectangle identities and a single square test on the product of the three edges of one triangle suffice for rational vertex weights. To see the real existence part, factor the three row triangles independently with positive real square roots. The ratios between prescribed and reconstructed column edge products for any pair of rows then satisfy $k_j k_\ell=1$ for every two different columns, by the rectangle identities. Thus all $k_j=1$. The square condition gives one rational vertex, after which connectedness propagates rational weights. This proves the cycle criterion and includes every even closed-walk constraint. For the finite search, (1) solves the stronger problem that also enforces additivity of the cubed weights, so it avoids trying all six-triple placements. A successful reconstruction can be checked against the rectangle and triangle formulas directly.

**CHECKED.** I enumerated all sorted positive integer triples $a\le b\le c\le1000$ with $\gcd(a,b,c)=1$. For each, the signed key is $D$ after division by all prime sixth powers. Since $|D|\le3c^6$, enumerating primes through $2,000$ suffices. The resulting keys are exact signed 64-bit integers within this box. The counts by class multiplicity 1 through 6 were 138,912,889, 31,847, 537, 74, 8, and 3. The 75-box independently reproduces the previous counts. The class 111524 now has five shapes within the larger box, with the extra shape $(25,98,107)$ having $D=7^6\cdot111524$. [Search source](search.cpp) · [75-box](search-75.log) · [1,000-box and the 18 shapes](search-1000.log)

**CHECKED.** For each candidate class write $D=dv^6$ for each primitive shape and divide its entries by $v$. Then all six rational shapes have the same actual $D=d$. For each unordered pair and each relative ordering, (1) supplies a candidate on $E_i>0$. I applied the exact projected $D$ residue tables at $8,64,9,27,243,729,7,13,19,37$ to the reconstructed primitive integer **value grid**. A primitive integer cube grid is primitive as a value grid, so this normalization is necessary for a successful lift. A reduced sixth-power class alone would be insufficient for such a test. Independently I tested the three $E_i$ for rational cubes. [Local image and scale caveat, ranksieve §2](../ranksieve/REPORT.md) · [Compatibility script](verify.py)

| Sixth-power class | Shapes | Pair orders | Positive value grids | Pass selected exact \(D\) projections | Pass all three cube tests |
| ---: | ---: | ---: | ---: | ---: | ---: |
| \(-14935391\) | 6 | 90 | 34 | 17 | 0 |
| \(17304293601\) | 6 | 90 | 24 | 12 | 0 |
| \(617427487089\) | 6 | 90 | 14 | 8 | 0 |
| \(111524\), control | 5 | 60 | 4 | 0 | 0 |

**CHECKED.** No grid has all six primitive pair-product shapes in this box. Any grid of distinct positive integer roots with largest root $H$ has each pair product at most $H(H-1)$. Therefore the bound guarantees coverage through $H=32$. It also covers larger-root grids if the six shapes reduce into the box. It does not guarantee coverage at $H=33$. [Compatibility output](compatibility.log)

**LITERATURE.** Morgenstern's January 2013 report excludes grids with all entry roots strictly below $10^6$. I read the stated bound and did not rerun it. The guaranteed root coverage here is much smaller. Directly matching the earlier root bound by the shape box would require pair products of order $10^{12}$. The finite gain here is the six-shape data and the compatibility result. [Morgenstern, opening paragraph](http://www.multimagie.com/English/Morgenstern21.htm)

### Search with complementary cubes first

**PROVEN.** With $E_i=e_i^3$, the condition $A_i+B_i=E_j+E_k$ says that $a_i^3+b_i^3=e_j^3+e_k^3$. For distinct cells, every unordered alternative $\{a_i,b_i\}$ must differ from $\{e_j,e_k\}$. Otherwise $e_i a_i$ in (2) is already a root in the first row. Also $e_0,e_1,e_2$ are pairwise distinct. Thus the complementary roots must form a triangle in the graph on box integers whose edges are pairs with a second two-cube representation in the same box. Test the alternatives for each of the three edges by the one remaining equation
\[
 \sum_i e_i^3(a_i^3-b_i^3)=0 .
\]
This test, combined with distinctness in (2), is sufficient as well.

**CHECKED.** The complementary-cube-first search enumerated 32,004,000 sorted pairs in $[1,8000]^2$. There were 30,432 sums with multiple representations and 61,044 edges with distinct endpoints. The graph contained 3,384 triangles. Across them, 27,936 oriented choices of alternatives were tested, with zero solutions of the remaining equation. This covers all grids for which the three complementary root products and the six recorded root products are at most 8,000 in one disjoint chart and one common integral scale. Its guaranteed largest-root coverage is $H\le89$, using $H(H-1)\le8000$. [Pair enumeration](taxicab.cpp) · [Compatibility script](taxicab.py) · [Output](taxicab-compatibility.log)

**PROVEN.** For every fixed projective triple of pairwise distinct positive rational complementary roots $e_0:e_1:e_2$, there are only finitely many projective positive cube grid lifts. Write $T_i=e_j^3+e_k^3$. For fixed representatives, project the Fermat twists onto their degree-three elliptic quotients
\[
 (a_i,b_i)\longmapsto (X_i,Y_i)=(-a_ib_i,\ a_i^3-b_i^3),\qquad
 Y_i^2=4X_i^3+T_i^2 .
\]
This projection has finite fibres, since $Y_i$ fixes both cubes. The balance locus on the product of the three quotient curves is $\sum_i e_i^3Y_i=0$ on the affine chart.

**PROVEN.** Two of the quotient curves can be $\mathbf Q$-isogenous only if $T_i/T_j$ is a cube. Over $\overline{\mathbf Q}$ an isomorphism scales by $c$ with $c^6=(T_i/T_j)^2$, and any homomorphism is this isomorphism composed with an Eisenstein endomorphism. The endomorphisms are defined over $\mathbf Q(\omega)$, so an isogeny over this field forces $c\in\mathbf Q(\omega)$. Multiplying $c$ by a sixth root of unity to make it real then gives $c\in\mathbf Q$. Conversely the cube condition gives a rational isomorphism.

**PROVEN.** Suppose a positive-dimensional abelian translate in the balance locus has a dense set of rational points and meets the affine chart. The translate and its underlying abelian subvariety are defined over $\mathbf Q$. Take the polarized dual of a nonzero projection to an elliptic factor to obtain a rational elliptic direction in the subvariety. All nonconstant coordinates of this direction are in the same isogeny class. Identify those curves using a reference $T_*$ and the rational scalings above. Their contributions to the balance equation become $w_iY(P_i+[n_i]t)$ on a single curve $Y^2=4X^3+T_*^2$, with $w_i=e_i^3T_i/T_*>0$ and $n_i\in\mathbf Z$ because the rational endomorphism ring is $\mathbf Z$.

**PROVEN.** Let $n=\max_i|n_i|>0$. The pole set of a maximal moving term is a coset of the $n$-torsion with $n^2$ points. A smaller slope can share at most $\gcd(n,|n_j|)^2\le n^2/4$ of these poles. There are at most two such slopes, so some pole has only maximal terms. Their pole sets are equal or disjoint. At a shared pole the functions differ only by the sign of their slopes, since they are translates of $Y([n]t)$ after moving the pole to the origin and $Y(-P)=-Y(P)$. The possible coefficient sums $\sum\pm w_i$ at that pole are nonzero. The weights are positive and pairwise distinct, since $T_*(w_i-w_j)=e_k^3(e_i^3-e_j^3)$. For three terms, $T_*(w_i+w_j-w_k)=2e_i^3e_j^3>0$. Thus the pole cannot cancel. Constants are affine at the chosen translate and supply no poles. Mordell–Lang now gives finiteness of the rational balance points on the affine chart, including the case of coincident cube classes. This argument gives no effective or uniform bound as $e_0:e_1:e_2$ varies. [Faltings, general case of Lang's conjecture](https://arxiv.org/pdf/1401.1628#page=24)

## 5. Controls and reproduction

**CHECKED.** The first 400 eight-cube controls in the established seed order each had exactly two rational triples and these shared the missing position. The script recovers both triples, checks (3)–(6), confirms both sides of (5) have rational roots, and confirms the pivot is not a rational cube. It also reproduces 2,400 disjoint value inverses, and all six discriminants and distinct shapes on each control. These controls belong to the adjacent locus because no disjoint pair has both triples rational. The two explicit rational curves in §3 are slices of the pair varieties, with no claim that their parameters sweep the controls. [Seed reader](../foundations/check.py) · [Control output](controls.log)

**CHECKED.** For each of the real cubic grid and the Eisenstein grid, exact PARI arithmetic checks six transversal products, six disjoint inverses at the level of roots, and nine adjacent full fibre points. Their discriminants are respectively $-233349566335403570674885634751$ and $-106875777024$. The Eisenstein check uses the prescribed phases and no positivity claim. The computations verify that neither field is accidentally excluded by the birational formulas or fibre conditions. [Field calculations](fields.gp) · [Output](fields.log)

**LITERATURE / CHECKED.** In addition to the prior team survey, I read the reported Morgenstern bound, the Roberts problem statement, and the Ono–Trebat-Leder account of Euler's surface and the 1729 K3 construction. I searched bibliographic combinations of equal Heron discriminants, cubic surface conic fibrations, Klein coordinates, and semi-magic cubes. Several index queries were rate-limited and the exact problem page returned HTTP 403. I did not locate the explicit inverse or the adjacent genus-82 fibre in those sources. The formulas and branch computations above stand on the proofs given here. Priority remains unverified. [Prior survey](../../literature/LITERATURE.md) · [Roberts, problem statement](https://unsolvedproblems.org/index_files/SquareofCubes.htm) · [Ono–Trebat-Leder, §§1–3](https://arxiv.org/abs/1510.00735) · [Formal problem](https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes)

**CHECKED.** From this folder, run the following. The 1,000-box run took 85.6 seconds with one nicened search process and about 1.11 GB of actual key storage. The binary and GP output require no package installation. Use the existing PARI executable for the final line. [Timing](search-1000-time.log)

~~~sh
nice -n 19 g++ -O3 -std=c++20 -Wall -Wextra -pedantic search.cpp -o search
nice -n 19 ./search 1000 > search-1000.log
nice -n 19 python -B verify.py
nice -n 19 python -B verify.py search-1000.log
nice -n 19 python -B families.py
nice -n 19 g++ -O3 -std=c++20 -Wall -Wextra -pedantic taxicab.cpp -o taxicab
nice -n 19 ./taxicab 8000 > taxicab-8000.log
nice -n 19 python -B taxicab.py taxicab-8000.log
nice -n 19 gp -fq < fields.gp
~~~

## 6. Next attempts in order

1. **OPEN.** Start with adjacent pairs from the known eight-cube grids. Study the degree-three cover (6) via the genus-10 curve (5), first via its intermediate elliptic quotients and local obstructions with the fixed ratios $\alpha,\beta,\gamma$. This attacks the missing cube on a known nonempty curve and can detect whether a fixed pair has a second lift. The genus-82 statement alone gives finiteness and no effective list.
2. **OPEN.** On the disjoint side, use the three coupled Fermat twists from the complementary-cube search. Seek nontrivial points by varying the complementary triple or by arranging coincident twist classes with a common rank-positive group. The residual equation then couples points on that group, while any trivial alternative repeats a root.
3. **OPEN.** Determine the rational points on the genus-four curves from (7), starting with one matching and its cubic-cover Jacobian. This would convert the current finite exceptional set for the disjoint family into an actual classification. Expand the shape search only as an experiment for richer classes, or after a height reduction that overcomes the gap between pair-product and root bounds.

