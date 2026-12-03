# The nine sections of the common-sum cubic

Let the six lines of the square be the rows and columns in its official layout. Write $S$ for their common sum of cubes. Omitting a cell with root $z$ gives two pairs $(a,b),(c,d)$ on the same curve $a^3+b^3=c^3+d^3=D=S-z^3$. All eighteen pairs have distinct unordered supports. The known incidence argument rules out generic rational constructions of a four-cycle at noncube $S$, and also gives an actual four-cycle with independent section points. Here the two points in each of the nine sections can be arbitrary. [Fixed-sum incidence](common_sum_incidence.md) · [Six-line trades](WholeSquareTrades.md) · [Silverman, *The Arithmetic of Elliptic Curves*, Chapter III](https://doi.org/10.1007/978-0-387-09494-6)

## The common sum and the six gaps

Write $Z$ for the largest root of the sorted additive grid, $H$ for its smallest axial cube gap, and $\Delta$ for the product of its six positive gaps. For every full grid,
$$
 Z^{40}<\Delta^3,\qquad S^{40}<3^{40}\Delta^9.
$$
This strengthens the former $Z^{12}<\Delta$. In particular $\Delta\le C Z^{13}$ would give $Z<C^3$. For the six cube-free axial twists the earlier factorization proves $\Delta\le TQ^4$, so the same cutoff follows from $TQ^4\le C Z^{13}$. No uniform $C$ for either upper estimate is known. Also, for any positive $m$ dividing the root determinant with $\Delta=mR$, the existing $\Delta^5<R^6$ gives $Z^{100}<R^9$. [New height inequalities](../lean/WholeSquareTransversalSumHeight.lean) · [Earlier height and residual estimates](WholeSquareUniformGap.md) · [Six-twist factorization](../lean/WholeSquareBiaxialDescentCubic.lean)

Let $M$ be the larger of the outer vertical and horizontal cube spans. On this axis its two adjacent gaps $x,y$ satisfy $x+y=M$ and $H M\le 2xy$. On the perpendicular far line the least root $c$ satisfies $c^3\ge M$. Both adjacent gaps there exceed $3c^2$ by integer spacing. Their product times their sum exceeds $54M^2$. Multiplication gives $\Delta>27 H M^4$. If $2z_{00}\le Z$, then $16M\ge7Z^3$, and the known $H^3>600Z^4$ gives $\Delta^3>Z^{40}$ with room in the constant. When $Z\le2z_{00}$, the integer minor estimate gives $\Delta>1024 z_{00}^{16}$, and $Z\ge9$ suffices. The common-sum conclusion uses $S\le3Z^3$. [Far-line spacing and case split](../lean/WholeSquareTransversalSumHeight.lean) · [Axial height floor](../lean/WholeSquareSharpAxialGap.lean) · [Mixed root minor](WholeSquareMixedMinor.md)

## The joint product bound

Use the equivalent additive layout $V_{ij}=a_i+b_j=z_{ij}^3$. Its six transversals have sum $S=\sum_i a_i+\sum_j b_j$. After omitting row $i$ and column $j$, let $k_w,l_w$ be the two diagonal **products of roots** in the complementary face, $m_w=|l_w-k_w|$. Let $d_i=a_{i+1}-a_{i+2}, f_j=b_{j+1}-b_{j+2}$, with cyclic indices, and $\Delta=(\prod_i d_i)(\prod_j f_j)$. The determinant of the four cube values gives $l_w^3-k_w^3=d_i f_j$. Factoring yields the Eisenstein norm $k_w^2+k_wl_w+l_w^2=3k_wl_w+m_w^2$. Multiplying all nine identities gives

$$
 |\Delta|^3=\prod_w m_w\prod_w(3k_wl_w+m_w^2)
 \;\ge\;3^9\left(\prod_v z_v\right)^4\prod_w m_w.
$$

Each root appears in four factors of $\prod_w k_wl_w$. For a sorted face with roots $a,b,c,d$ in row-major order, $bc-ad=a(b+c-a-d)+(b-a)(c-a)>6a$, since the mixed difference is a positive multiple of six. In particular every $m_w$ is positive, and any residual $u_v\mid z_v$ satisfies $3^9(\prod_v u_v)^4\prod_w m_w\le |\Delta|^3$. The right side still varies with six gaps. In a family of fixed shape scaled by a root factor $h$ the exact product identity is homogeneous of degree 54, including the minors. A bound for the joint residual product in terms of $S$ with a power saving would need an extra estimate for the primitive shapes. [Norm identity and root bound](../lean/WholeSquareTransversalSumNorm.lean) · [Mixed difference](../lean/CubeRectangle.lean)

## Tripling and private factors

Put $q=a^2-ab+b^2$. On $y^2=x^3-432D^2$ take $P=(12q,36(a-b)q)$. For positive distinct $a,b$, the actual elliptic group law gives
$$
 X(a,b)=x(3P)=4\frac{D^2-(ab)^3}{(ab)^2}
       =ab\,K(a^3,b^3),\qquad K(A,B)=4\left(\frac{(A+B)^2}{AB}-1\right).
$$
For two decompositions with disjoint positive endpoints, $X(a,b)\ne X(c,d)$. Write $W_w=K(A,B)-K(C,D)$, taking the two diagonal pairs of cube values in the cyclic order used for $k_w,l_w$. The identity $W_w ABCD=4(S-V_w)^2d_i f_j$ gives
$$
 \left(\prod_v z_v\right)^{12}\prod_w W_w
 =4^9\left(\prod_w(S-z_w^3)\right)^2\Delta^3.
$$
In the official layout the sum of the nine row terms $X(a,b)/(ab)$ equals the sum of the nine column terms. Each sum is $4S\sum_v z_v^{-3}$. Both the weighted sum and the weighted product identities hold for arbitrary nonzero additive values over a field. In the unweighted case an independent change $z_v\mapsto\theta_v z_v$, $\theta_v^3=1$, preserves all six sums and multiplies each $X(a,b)$ by its distinct endpoint character $\theta_a\theta_b$. Over a field containing a nontrivial cube root of unity, an orbit-constant linear combination with coefficients fixed by the cube values has every coefficient times its abscissa zero. This last assertion concerns all phases of an algebraic orbit. A relation specific to positive rational roots would have a different hypothesis. [Tripling in mathlib](../lean/WholeSquareTransversalSum.lean) · [Weighted sum](../lean/WholeSquareTransversalSumIncidence.lean) · [Gap product](../lean/WholeSquareTransversalSumProduct.lean) · [Phase calculation](../lean/WholeSquareTransversalSumCharacters.lean)

For a prime $p$ dividing exactly one root $z_t$, let $E_w=X(a,b)-X(c,d)$ in the official layout. Such a prime is odd, by comparing the row parities if exactly one root is even. Each of the four sections with endpoint $t$ has $v_p(\operatorname{den}E_w)=2v_p(z_t)$. When the four endpoint factors are cleared, the numerator reduces to a product of units modulo $p$. The other five denominators are units. Thus
$$
 v_p\left(\prod_w\operatorname{den} E_w\right)=8v_p(z_t).
$$
In particular the eighth power of the product of all private prime powers divides the joint denominator product. This distinguishes the shared divisibilities $B^3\mid S$ and $(MB^2)^3\mid\prod_w(S-z_w^3)$ from what happens to private support. Comparing the two marked points on their common section retains the entire private power in the four reduced denominators. [Denominator theorem](../lean/WholeSquareTransversalSumPoles.lean) · [Shared-factor divisibility](WholeSquareCornerDescent.md)

## A primitive local model on the fixed surface of sum 3

For any finite prime cutoff $B$, take a prime $p>\max(B,27)$ with $p\equiv2\pmod3$, an arbitrary exponent $e>0$, and $n=p^e, k=27\prod_{q\le B,\ q\ \mathrm{prime}}q, L=n+8k$. Set $C=(L^3-n^3)/8=k(3n^2+24kn+64k^2)$. Use integer values $Y_v=n^3+Ch_v$ with the following offsets in the official layout.
$$
(h_v)=\begin{pmatrix}0&14&10\\4&7&13\\20&3&1\end{pmatrix}.
$$
Every row and column sums to $3L^3$. All nine values are distinct, positive, and have joint gcd one. The marked root $n$ is an actual integer. Since $C\equiv64k^3\not\equiv0\pmod p$ and all nonzero offsets and their complements $24-h_v$ lie strictly between 0 and $p$, the other eight entries, $3L^3$, and all nine $3L^3-Y_v$ are units at $p$. Every cell has an integral cube root at $p$, since cubing permutes the nonzero residues and Hensel lifts them. At each prime $q\le B$, lift the common seed $n$. At 3 the congruence modulo 27 suffices. Choosing one root per cell supplies the same marked root at both of its incidences.

Dividing all entries by $L^3$ puts these six local triples on the fixed surface $x^3+y^3+z^3=3$. At the tested primes $L$ is a unit. The rational marked root $n/L$ retains the full private exponent $e$. Globally the denominator $L$ varies. Indeed if $k\le n$ and $28k^2<n$, the offset-one entry lies strictly between $(n+k)^3$ and $(n+k+1)^3$. Its integral value therefore has no rational cube root, also after scaling by $L^3$. The theorem `escaping_prime` supplies a prime $q>B$, different from $p$, at which this entry has valuation indivisible by three. The model permits arbitrarily large private exponents outside any prescribed finite tests, even with exact incidences and one global root. The remaining requirement is a simultaneous rational lift of all nine cube values. Neither a uniform bound for $S$ on primitive integral squares nor an $S$-independent contradiction follows here. [Local proofs and consecutive cubes](../lean/WholeSquareTransversalSumLocal.lean) · [Pinned kernel transcript](../evidence/WholeSquareTransversalSum.kernel.log)
