# No twisted cubic through a distinct positive semi-magic cube grid

Let \(X\subset\mathbb P^8\) be the variety of semi-magic cube grids in root coordinates. As in the [README](README.md), write each grid as an additive grid \(x_{ij}^3=a_i+b_j\). Together with the [plane cubic exclusion](plane_cubic_exclusion.md), the following result covers every irreducible curve of degree at most three.

**Theorem.** No real twisted cubic \(C\subset X\) passes through a point \(P\) with nine distinct positive root coordinates.

The proof is computer-assisted in three places:

- an exact Singular computation over \(\mathbb Q\) classifies the squarefree 3-by-2 grids;
- an interval-arithmetic certificate shows that this grid has no third column;
- an exact Singular computation over \(\mathbb Q\) excludes the base-point configurations.

No step relies on uncertified floating point. The 80-digit enumeration [`twisted_cubic_sections.py`](../evidence/twisted_cubic_sections.py) is kept only as an independent cross-check.

## Binary cubics and rectangles

A real twisted cubic is \(\mathbb P^1\) over \(\mathbb R\), since its hyperplane class has odd degree. The root coordinates restrict to nine real binary cubics \(f_{ij}\) spanning the four-dimensional space \(V\) of binary cubics. For rows \(i\ne k\) and columns \(j\ne l\), put
\[
a=f_{ij},\quad b=f_{kl},\quad c=f_{il},\quad d=f_{kj},\qquad a^3+b^3=c^3+d^3 .
\]
Then \((a:b:c:d)\) maps \(\mathbb P^1\) to the Fermat surface \(S\). The *rank* of the rectangle is \(\dim\langle a,b,c,d\rangle\). At a real parameter, cube roots are unique, so \(x_{ij}=x_{il}\) holds exactly when \(b_j=b_l\), and then in every row.

**Lemma 1.** Every rectangle has rank 3 or 4, and the nine forms are pairwise nonproportional.

*Proof.* Three independent forms have independent cubes. Otherwise \(\alpha u^3+\beta v^3+\gamma w^3=0\), and the rational curve \((u:v:w)\) would lie on a smooth plane cubic, or two of the forms would be proportional. A rectangle of rank at most 2 is excluded as in the [conic note](conic_exclusion.md). There, proportionality classes cancel separately, and a cancelling pair contradicts positivity or distinctness at \(P\).

Suppose all four forms of a rectangle are multiples of \(h\). Then a neighbouring rectangle sharing a row segment satisfies \(f_{mj}^3-f_{ml}^3=\kappa h^3\) with \(\kappa\ne0\) by distinctness. The first paragraph forces \(f_{mj},f_{ml}\in\langle h\rangle\). Propagation puts all nine forms in \(\langle h\rangle\), contradicting \(\dim V=4\).

In a rank-3 rectangle, a proportional pair such as \(a=\mu c\) leaves \((1-\mu^3)a^3+b^3-d^3=0\) with \(a,b,d\) independent. This is impossible. Any two cells share a rectangle. \(\square\)

A rectangle whose four forms share a zero \(z\) is a **base-point rectangle**. Its forms span \(\ell_z\operatorname{Sym}^2\), so \(z\) is its only base point. The point \(z\) is real, because a nonreal \(z\) would also give \(\bar z\) and rank at most 2.

All other rectangles are **ordinary**. A rank-4 rectangle is a twisted cubic on \(S\). An ordinary rank-3 rectangle is the projection of the dual twisted cubic from a point off it. This is an irreducible rational plane cubic, hence the whole plane section. So it is the tangent section at its real singular point \(Q\). No line of \(S\) passes through \(Q\), because the section would then contain that line.

## Lines and the two real classes

The 27 lines of \(S\) are \(\mathrm I_{\alpha\beta}:a=-\zeta^\alpha b,\ c=-\zeta^\beta d\), \(\mathrm{II}_{\alpha\beta}:a=\zeta^\alpha c,\ b=\zeta^\beta d\), and \(\mathrm{III}_{\alpha\beta}:a=\zeta^\alpha d,\ b=\zeta^\beta c\). The real lines are \(\mathrm I_{00},\mathrm{II}_{00},\mathrm{III}_{00}\). They correspond to antidiagonal sums \(z_{ij}+z_{kl}=0\), equal columns and equal rows.

A twisted cubic class is \((-K+\sum E)/3\) for a sixer \(E\). [`twisted_cubic_lines.py`](../evidence/twisted_cubic_lines.py) ([output](../evidence/twisted_cubic_lines.log)) finds 72 sixers, exactly two of them conjugation-invariant. Both classes meet every real line once. In each family they meet the nine lines with multiplicities \(\begin{psmallmatrix}1&1&1\\1&0&2\\1&2&0\end{psmallmatrix}\) or \(\begin{psmallmatrix}1&1&1\\1&2&0\\1&0&2\end{psmallmatrix}\). A tangent section has class \(-K\) and meets every line once.

The parametrization is an isomorphism near each intersection, so the intersection number is the degree of the gcd of the two pulled-back linear forms. For every ordinary rectangle this gives:

- \(\deg\gcd(f_{ij}-f_{il},f_{kj}-f_{kl})=1\), and likewise for equal rows and for antidiagonal sums;
- for \(T_m^\alpha\) the roots of \(f_{mj}-\zeta^\alpha f_{ml}\), the matrix \(N_{\alpha\beta}=\deg\gcd(T_i^\alpha,T_k^\beta)\) is all ones or one of the two matrices above. Its row sums are 3, because \(\sum_\beta\mathrm{II}_{\alpha\beta}\) is the plane section \(a=\zeta^\alpha c\). Its entries are at most 2.

For columns \(j,l\), the real cubics \(g_m=f_{mj}-f_{ml}\) have the common real zero set \(\{b_j=b_l\}\), which is nonempty by odd degree. If one rectangle of the pair is ordinary, the gcd bound makes it a single point \(p\).

## Ordinary column pairs

**Lemma 2.** Suppose the three rectangles of columns \(j,l\) are ordinary. Write \(D=f_{mj}^3-f_{ml}^3\), \(x_m=f_{mj}\) and \(y_m=f_{ml}\). Then:

- \(D\) is squarefree, and \(p\) is its only real root;
- \(g_m=\ell_pq_m\), where the quadratics \(q_m\) have three distinct pairs of nonreal roots \(w_m,\bar w_m\).

*Proof.* (a) Suppose \(x_k\) and \(y_k\) share a root \(z\). In the ordinary rectangle \((i,k)\), the forms \(x_i\) and \(y_i\) do not both vanish at \(z\), so \(z\) lies in exactly one \(T_i^\alpha\). Also \(z\in T_k^\beta\) for all \(\beta\). The row sum \(3\) forces \(T_i^\alpha=3z\). The third row behaves the same way, so the rectangle of those two rows has an entry of \(N\) at least 3, which is impossible. Rows are therefore coprime, and each has disjoint sets \(T_m^\alpha\).

(b) A real root of \(D\) satisfies \(x_m=y_m\), so it is \(p\). Its multiplicity in \(D\) is \(\operatorname{ord}_pg_m\) for every \(m\). A pairwise gcd of degree 1 makes this multiplicity 1.

(c) A multiple nonreal root lies in \(T_m^1\cup T_m^2\) with full multiplicity for every \(m\). An entry of \(N\) at most 2 makes it exactly double. This would give the roots \(p\), a double pair and the three simple pairs of the \(q_m\), which is 11 roots in degree 9. \(\square\)

Under Lemma 2, \(T_m^0=\{p,w_m,\bar w_m\}\). A fourth pair \(v,\bar v\) completes the roots, and \(T_m^1\) takes one root from each pair other than \(w_m\). Move \(p\) to \(\infty\) and \(w_0\) to \(i\) by a real affine map, with all \(w_m,v\) in the upper half-plane.

For any complex cubic \(F=R+iI\), the real cubics \(x=R+\sqrt3 I\) and \(y=R-\sqrt3 I\) satisfy \(x-\zeta y=\frac{\sqrt3}{2}(\sqrt3-i)F\) and \(x-y=2\sqrt3I\). Every real pair with \(x-\zeta y\) proportional to \(F\) arises from a complex multiple of \(F\). For monic \(F_m\) with roots \(T_m^1\), the row condition is therefore \(\operatorname{Im}F_m\propto(t-w_m)(t-\bar w_m)\).

With \(c(w,u)=(w-u)/(w-\bar u)\), which has modulus less than 1 for \(u\) in the upper half-plane, each row reads
\[
c(w_m,w_a)\,c(w_m,w_b)=c(w_m,w_{c_m}),\qquad \{a,b,c_m\}=\{0,1,2,3\}\setminus\{m\}.
\]
Inverting all three exponents gives the same equation and replaces the row \((x,y)\) by \((-y,-x)\). Conversely, every solution gives three real rows with a common \(D\).

**Proposition 3 (Singular over \(\mathbb Q\)).** [`twisted_cubic_hyperbolic.py`](../evidence/twisted_cubic_hyperbolic.py) ([log](../evidence/twisted_cubic_hyperbolic.log)) saturates the six real equations of each of the 27 patterns by \(y_1y_2y_3\prod|w_i-w_j|^2\) and decomposes the result.

- Twelve patterns give the unit ideal.
- Six components of positive dimension have no real points in the upper half-plane. Four contain \(x_3^2+3y_3^2\pm2y_3+3>0\). In the remaining two, the generator \(y_2^2(y_3^2\mp y_3+1)+y_2(y_3^2\pm y_3)+y_3^2\) has discriminant \(-3y_3^2(y_3\mp1)^2\) in \(y_2\), and is positive for \(y_2,y_3>0\).
- Nine patterns are zero-dimensional of degree 4. Six of them force a negative imaginary part. Patterns \(131,223,300\) give
\[
w_0=i,\quad w_1=x+\tfrac{5+\sqrt{13}}6\,i,\quad w_2=2x+i,\quad v=x+\tfrac{1+\sqrt{13}}6\,i,\qquad x^2=\tfrac{1+\sqrt{13}}2,
\]
  for pattern \(131\).

Pattern \(223\) is pattern \(131\) with rows 1 and 2 exchanged. Pattern \(300\), with \(w_{1,2}=\mp x_2+\tfrac{5-\sqrt{13}}2i\), \(v=\tfrac{\sqrt{13}-2}3i\) and \(x_2^2=\tfrac{7\sqrt{13}-23}2\), maps to it under \(u\mapsto(u+x_2)\cdot\tfrac{5+\sqrt{13}}6\). The reflection \(u\mapsto-u\) takes a grid with configuration \(x\) to one with configuration \(-x\). In every row it inverts the exponents, which replaces each row by its negation. Hence every real squarefree 3-by-2 grid is a real reparametrization of the grid of pattern \(131\) with \(x>0\), with some of its rows negated and its rows permuted, up to a global real scalar.

Some variants take six distinct positive values, for example after a global sign at \(t=-5.335\). So two columns alone cannot exclude twisted cubics.

**Proposition 4 (interval certificate).** [`twisted_cubic_sections_certificate.py`](../evidence/twisted_cubic_sections_certificate.py) ([log](../evidence/twisted_cubic_sections_certificate.log)) writes rows 0 and 1 of that grid exactly over \(K=\mathbb Q(\theta)\), \(\theta=x+\sqrt3\), \(\theta^8-14\theta^6+55\theta^4-198\theta^2+9=0\), and checks \(D_0=k_1D_1\) exactly. For each of the four choices of negating these two rows, it takes \(\Delta=x_0^3-x_1^3\) and certifies with interval arithmetic:

- nine root disks of radius below \(10^{-72}\), each from the bound \(|w-c|\le9|\Delta(c)/\Delta'(c)|\) at an exact centre \(c\). Interval tests show they are pairwise disjoint, with gaps at least \(0.14\). One is centred on the real axis, so its unique root is real, and the other eight lie strictly in the upper or lower half-plane. The root boxes are formed as \(c+[-1,1]R\) in interval arithmetic;
- for 28 of the 32 splittings of the roots into those of \(X-Y\) and \(X-\zeta Y\), a nonzero \(3\times3\) minor of \([F_0;\operatorname{Re}F_1;\operatorname{Im}F_1]\).

The script exits with an error unless every test passes. A real solution of \(X^3-Y^3=\Delta\) in binary cubics determines its splitting, and each splitting determines at most one real solution. The four known solutions are the two columns and their images \((-Y,-X)\). Therefore there are no others.

A third column restricted to rows 0 and 1 would be such a solution. It would repeat a column, contradicting distinctness, or be negative at \(P\). With Lemma 2 and transposition, this proves:

**Corollary 5.** Every pair of rows and every pair of columns contains a base-point rectangle.

## Base-point configurations

At a real point \(z\), the cells vanishing there form the blocks \(R_v\times C_v\) with \(R_v=\{i:a_i(z)=v\}\) and \(C_v=\{j:b_j(z)=-v\}\). A rectangle has its base point at \(z\) exactly when it lies in such a block. At most one block has both sides of size at least 2, and it is not \(3\times3\), since then all nine forms would vanish at \(z\). Distinct base points therefore carry distinct blocks of shape \(2\times2\), \(2\times3\) or \(3\times2\), whose rectangles are disjoint.

A pair of rows carries 0, 1 or 3 base-point rectangles. Suppose two of them sit at \(z\) and \(z'\) and the third rectangle is ordinary. Both points are row-crossings of the pair, so the gcd bound gives \(z=z'\). Then the third rectangle has the same base point. A cell lies in at most three blocks, since a nonzero cubic has at most three roots.

[`twisted_cubic_base_points.py`](../evidence/twisted_cubic_base_points.py) ([log](../evidence/twisted_cubic_base_points.log)) enumerates all block configurations in which each of the six pairs carries 1 or 3 base-point rectangles. Up to permutations of rows and columns and transposition there are five:

- three \(2\times2\) blocks in a permutation pattern;
- three \(2\times3\) blocks;
- two \(2\times2\) blocks and one \(3\times2\) block;
- five \(2\times2\) blocks forming a cross;
- three \(2\times2\) blocks and two \(2\times3\) blocks.

Each block \(R\times C\) at \(z\) gives linear conditions:

- **zeros:** its cells vanish at \(z\);
- **cube differences:** if \(m\notin R\) and \(j,l\in C\), then \(f_{mj}-f_{ml}\in\langle\ell_z^3\rangle\), and symmetrically for columns outside \(C\).

For the second condition, \(a_m(z)\ne v\) gives \(f_{mj}(z)=f_{ml}(z)\ne0\). The nonic \(D_{jl}=f_{ij}^3-f_{il}^3\) with \(i\in R\) vanishes to order at least 3 at \(z\), while the factor \(f_{mj}^2+f_{mj}f_{ml}+f_{ml}^2\) of \(D_{jl}\) does not vanish there.

The first three points are moved to \((1:0)\), \((0:1)\) and \((1:1)\), and any further points are \((1:\tau)\) with \(\tau\ne0,1\) distinct. The script adds the coefficients of the four basic rectangle nonics and computes the minimal associated primes over \(\mathbb Q\). In all five configurations, every one of the 27 primes contains all \(4\times4\) minors of the \(9\times4\) coefficient matrix. The nine forms therefore span at most three dimensions, contradicting the twisted cubic.

Two controls guard the encoding:

- a real 3-by-2 grid with one base-point block, which spans all binary cubics, satisfies the generated equations to \(10^{-47}\);
- without its cube relations, the permutation configuration reports span 4.

This contradicts Corollary 5 and proves the theorem. \(\square\)

The argument concerns twisted cubics through \(P\). It makes no claim about isolated points or curves of degree at least four.
