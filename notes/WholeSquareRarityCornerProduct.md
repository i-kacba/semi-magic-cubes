# Corner products in the original semi-magic square

Let \(Z\) be the largest of the nine positive distinct integer roots. Let \(S\) be the common row and column sum of their cubes, and \(P\) the product of the four roots in any original \(2\times2\) rectangle. The estimates hold for either sign of the common Heron discriminant and require only the six semi-magic sums. In fact
\[
Z^6<S^2<P^3,\qquad Z^2<P.
\]
This implies the proposed \(Z^5<P^3\). [Lean](../lean/WholeSquareRarityCornerProduct.lean)

## Check of the proposed bound

Permute the rows and columns so the largest corner root \(A\) is at \((0,0)\), and let \(B\) be the second largest corner root. Write the cube table as
\[
\begin{pmatrix}
A^3 & b & e\\ c & d & f\\ g & h & k
\end{pmatrix}.
\]
The sum of the four corners is \(S+k>S\), so \(S<4A^3\). The equal sums give \(f-h=b-c\). For distinct positive integers \(u<v\) one has \(v^2<v^3-u^3\). Thus the larger of the roots of \(f,h\) has square less than \(|b-c|<B^3\), and in particular the root \(F\) of \(f\) satisfies \(F^6<B^9\). The middle row gives \(S\le F^3+2B^3\). Squaring and using \(2xy\le x^2+y^2\) yields
\[
S^2\le 2F^6+8B^6 < 2B^9+8B^6\le 4B^9,
\]
where \(B\ge3\) because three distinct positive corner roots are at most \(B\). The other two roots have product at least two, so \(P^9\ge512A^9B^9\). Therefore \(Z^{15}<S^5<256A^9B^9<P^9\), proving the requested inequality.

## Stronger bound from the crossing differences

In the same chart write \(b=B^3,\ c=C^3,\ d=D^3\) and transpose if necessary so \(B>C\). In this section \(B\) denotes the larger of the two corners adjacent to \(A\). The identity \(f-h=b-c\) now gives \(f>h\) and \(F^2<B^3\). If \(B=2\), the two adjacent roots would be \(1,2\), and \(F\le2\) would repeat one of them. Hence \(B\ge3\).

If \(D\ge B\), use \(2F^2<B^3\). For \(F\ge3\) this follows from the sharper integer gap inequality \(2v^2<v^3-u^3\) for \(v\ge3\) and \(0<u<v\). The smallest such gap is \(3v^2-3v+1\). For \(F\le2\) the inequality follows from \(B^3\ge27\). As \(S\le F^3+2D^3\) and \(8F^6<B^9\le D^6 B^3\), we have
\[
S^2\le2F^6+8D^6<D^6 B^3\le P^3.
\]
The strict middle inequality uses \(32\le 3 B^3\).

If \(D<B\), the crossing sums give \(A^3-h=k-C^3\) and \(0<k<C^3+D^3\). The two entries \(A^3,h\) are distinct. Their difference in absolute value is strictly below \(\max(C,D)^3\), and the integer gap bound makes it strictly above \(A^2\). Put \(T=\max(C,D)\). Thus \(T^3>A^2\). We have \(T<B<A\), so \(A\ge5\), since \(A=4\) would give \(T\le2\). Write \(a=A^3\). As \(S<a+3b\), \(a\le A b\) and \(b\le a\),
\[
S^2 < (a+3b)^2 \le (A+15)ab \le ab T^3 \le P^3.
\]
Here \(A+15\le A^2<T^3\) for \(A\ge5\). Finally \(Z^3<S\) by positivity of the other entries of its row.

## Consequences for the nine marked points

The original integral Mordell model \(Y^2=X^3-16J\) uses \(X_{rc}=4P_{rc}\). Let \(\mu=\min_{r,c}X_{rc}\). The previous inequalities give
\[
4Z^2<\mu,\qquad 64S^2<\mu^3,\qquad 4X_{rc}<\mu^2\quad\text{for every }r,c.
\]
The last bound uses \(X_{rc}\le4Z^4\) from the four individual roots. A bound for a single chosen raw marked abscissa on each primitive grid would bound \(\mu\), giving \(Z<\sqrt{\mu/4}\) and finitely many grids. A uniform estimate \(\mu\le C Z^{2-\epsilon}\) with \(\epsilon>0\) would also yield the explicit cutoff \(Z^\epsilon<C/4\). These are upper estimates. The rectangle bounds, and the balancing of the nine marked abscissae, supply no such estimate as \(J\) varies.

For \(J=ju^6\) the reduced-model abscissa is \(X_{rc}/u^2\). The cutoff uses \(u^2\) times the smallest reduced abscissa. A bound for that reduced abscissa alone leaves the primitive scale \(u\) to control. [Common marked curve](WholeSquareUnitaryCubes.md) · [Reduced-model scale](WholeSquareUnitaryScale.md) · [Pinned audit](../evidence/WholeSquareRarityCornerProduct.kernel.log)
