# Cross-axis reconstruction from reduced endpoint budgets

Let \(g\) be a positive sorted additive grid of distinct integer cubes, written in roots. Assume its nine roots have gcd one. For each axis take the common first and outer cube gaps as \(hL,hK\), with \(0<L<K\) and \(\gcd(K,L)=1\). On line \(i\), take the reduced first-step fraction \(m_i/n_i\). Put

\[
E_i=(K-L)n_i^3-K(n_i-m_i)^3,\qquad
G_i=\gcd(\text{three coefficients of the reversed quadratic}),\qquad A_i=E_i/G_i.
\]

Use \(A\) for the row budgets, \(B\) for the transposed budgets and \(a=\gcd_i A_i,\ b=\gcd_j B_j\).

## Exact height divisibility

The two primitive endpoint triples divide \(A_i,B_j\) respectively, term by term. With \(Z=g_{22}\), the crossed reconstruction therefore gives

\[
Z\mid \gcd\bigl(\operatorname{lcm}(A_2,B_2),\, A_2 b,\, B_2 a\bigr),
\qquad
Z<\min(A_0A_1A_2,B_0B_1B_2).
\]

The first formula retains actual divisors even when the budgets share large factors. For each line the product of matched gcds \(P_i=\gcd(K,n_i)\gcd(L,m_i)\gcd(K-L,n_i-m_i)\) satisfies \(P_i\mid G_i\mid 3P_i\). The coefficients here are the actual reduced parameters on each axis. [Original reduced endpoint and product](../lean/WholeSquareReverseRowHeight.lean) · [Matched coefficient content](../lean/WholeSquareReverseMatchedContent.lean) · [Crossed reconstruction](../lean/WholeSquarePhysicalScale.lean)

## A resultant and the support of the joint gcd

Write \(D=\gcd(a,b)\). For a primitive line \(x<y<z\) with step multiplier \(t\), the checked conjugate factorization gives \(E/G=z\,\operatorname{num}((zn+x(n-m))/(x+y+z))\). In particular \(E/G\) divides \(z(zn+x(n-m))\), hence \(z(z^2-xy)\) by multiplying by \(t\). This divisibility persists in the physical roots after restoring the full line factor. [Conjugate factorization](../lean/WholeSquareReverseRowConjugate.lean)

On each axis let \(U\) be the outer cube gap and \(V\) the last cube gap. For row \(i\) let \(T_i=g_{i2}^3\). Multiplying \(g_{i2}(g_{i2}^2-g_{i0}g_{i1})\) by the complementary factors for the difference of cubes gives
\[
a\mid T_i\big((U+V)T_i-UV\big).
\]
The three \(T_i\) differ by the transverse cube gaps. Integer interpolation eliminates their powers and gives
\[
a\mid R_h
 =(T_1-T_0)(T_2-T_0)(T_2-T_1)\gcd(U+V,UV).
\]
The two Lagrange coefficient identities yield divisibility by the Vandermonde times each of \(U+V,UV\) separately. In the reduced gap parameters, \(\gcd(U+V,UV)=h\gcd(2K-L,h)\), since \(2K-L\) is coprime to \(K(K-L)\). Transposition gives \(b\mid R_v\), so \(D\mid\gcd(R_h,R_v)\) at full prime-power precision. These bounds use every row and column, including the two through the centre.

The prime support is smaller than the support visible in the resultant. **Every prime of \(D\) divides \(h_hh_v\).** Over a residue field write the cube array as \(X+\alpha_i+\beta_j\), with \(\beta=(0,A,B)\), \(\alpha=(0,C,F)\). The endpoint constraints say
\[
(X+\alpha_i+B)\big((X+\alpha_i+B)^2-(X+\alpha_i)(X+\alpha_i+A)\big)=0
\]
on all rows and likewise on the columns. If one axis has three distinct values, the other axis's degree-two endpoint polynomial has three distinct zeros, so the other axis is constant. If neither axis is constant and each has a collision, an outer or last-gap collision forces the other axis to be constant by the same polynomial. Thus only \(A=C=0\) with \(B,F\ne0\) is possible. The four corner constraints then force characteristic 3, \(B=F=X\ne0\), and the far corner cube zero. In that case the four corner cubes reduce to \((X,-X;-X,0)\) modulo 3. Unit cubes lift uniquely as cube residues to \(\pm1\) modulo 9, while a nonunit cube is zero modulo 9. The additive identity would give \(3X=0\) modulo 9 with \(X\) a unit. Therefore one axis is constant modulo the prime even at 3. The reduced cube-gap pair then puts the prime in the corresponding \(h\).

On a primitive grid a prime dividing both axial contents divides no root. If it divided one root, both sets of offsets would propagate it to all nine. Thus prime powers supported on the intersection of the supports of \(h_h,h_v\) can be removed entirely from the displayed height multiple. The possible overlap with \(Z\) is confined to primes dividing exactly one axial content. [Primitive unit lemma](../lean/PrimitiveRootGrid.lean)

For the local controls below, reduce a pair of steps or cube gaps by its common \(p\)-power. The valuation of \(G\) is the minimum of the valuations of the three coefficients. These conventions give the integer budget valuations whenever the data are integral, with no dependence on the choice of a unit in the local normalization.

## The centre is needed for the support restriction

Over \(\mathbb Q_{19}\), prescribe the additive cube values
\[
\begin{pmatrix}
1&7&8\\
11&17&18\\
19^{3s}-7&19^{3s}-1&19^{3s}
\end{pmatrix},\qquad s\ge1.
\]
The eight exterior values have cube roots, lifting the certified root residues by Hensel for the seven units and taking \(19^s\) at the maximum. The centre value 17 is a noncube modulo 19. Both axes have all three cube gaps units, so the four complete lines have unit coefficient contents. In the first row and first column the respective residues \(1,4,2\) and \(1,16,15\) give \(z^2=xy\), and the last row and column have far root zero modulo 19. The identity \(Eh=3n(n-m)m\,z(z^2-xy)\) then puts 19 into all four exterior budgets. The full-grid support restriction therefore uses more than the four completed lines. [Residue certificate](../lean/WholeSquareReverseBudgetCross.lean)

## Arbitrary local depth on just one axis

Fix any prime \(p\ge5\) and depth \(s\ge1\). Take the three base cubes
\[
C_0=1,\quad C_1=(p-1)^3,\quad C_2=p^{3s}
\]
and add the same three vertical shifts \(p^{4s}(0,2,K)\) in each column, with \(K=2p^s+1\). The prescribed cube values are additive integers, strictly ordered in both directions. The horizontal base cubes have distinct reductions \(1,-1,0\), so the horizontal content is a \(p\)-unit. The vertical content is \(p^{4s}\). Hensel at the base roots yields all nine roots in \(\mathbb Z_p\). At the far column, first remove \(p^{3s}\) from the cube values and lift the remaining units near 1. This gives valuation exactly \(s\) on the far roots and zero on the other six.

Horizontally the step and cube-gap coefficients are units at \(p\). The equality
\[
E h=3n(n-m)m\,z(z^2-xy)
\]
for physical roots follows by expanding the common cube-gap ratio and the ordinary step equations. Here \(G\) is a unit. If the leading coefficient vanishes modulo \(p\), the middle coefficient modulo \(p\) becomes \(3K m(n-m)\ne0\). Thus every horizontal budget has valuation \(s\).

Vertically, after removing each column's \(p\)-power content, the roots are units congruent modulo \(p^s\). In the normalized triple, divide the ordinary differences by their common \(p\)-power \(p^\nu\), where \(\nu=4s\) in the two unit columns and \(\nu=s\) in the far column. The difference-of-cubes factors \(Q_{xy},Q_{xz}\) are units congruent modulo \(p^s\), so \(m/n\equiv 2/K\equiv2\pmod{p^s}\). Changing the normalized multiplier by a unit leaves these relations intact. Since \(L=2\equiv2K\pmod{p^s}\), the endpoint coefficient vanishes modulo \(p^s\). The middle coefficient is \(-6Kn^2\) modulo \(p\) and is a unit. All three vertical budgets therefore have valuation at least \(s\). The joint gcd has local valuation \(s\) and the far endpoint has the same valuation. This construction gives the full ninth cube over \(\mathbb Q_p\) at every depth. Its roots are local. [Pinned Hensel input](../lean/RowPrimePatternControl.lean)

Lean checks the crossed divisibility, quotient product, resultant, prime support, and exterior residue table. The \(\mathbb Q_p\) constructions and their valuation analysis are written arguments using the referenced Hensel input and the modular endpoint identity. A global bound for the contribution at primes in exactly one axial content, or a sublinear bound on a reconstructed multiple of \(Z\), remains open. [Lean](../lean/WholeSquareReverseBudgetCross.lean) · [Kernel](../evidence/WholeSquareReverseBudgetCross.kernel.log)
