# The ratio of the root determinant to the mixed minor

Let \(D=\det(g)\) and \(K=\texttt{WholeSquareMixedMinor.minor}(g)>0\) for a sorted positive real grid with \(g_{ij}^3=A_i+B_j\). Write \(a=g_{00}\), \(Z=g_{22}\). There are \(\xi\in(A_0,A_2)\) and \(\eta\in(B_0,B_2)\) at which
\[
5D=9(\xi+\eta)^{1/3}K.
\]
In particular \(9aK<5D<9ZK\). The proof uses the same shift of the root matrix in the two applications of Rolle's theorem.

## A determinant version of Rolle's theorem

Let \(h,u,v\) have two derivatives on an interval and suppose \(u\) and \(T=uv'-u'v\) are everywhere nonzero there. If the determinant of their values vanishes at three distinct nodes, choose coefficients \(\ell,m\) so \(h-\ell u-mv\) vanishes at all three. This is possible because any two nodes give an invertible two-by-two matrix for \(u,v\). Otherwise \(v/u\) would agree at those two nodes and Rolle would force \(T=0\) between them.

Apply Rolle to \((h-\ell u-mv)/u\) on the two consecutive intervals. At the two resulting interior points, \(N/T=m\), where \(N=uh'-u'h\). A further Rolle application gives \(N'T-NT'=0\). Expanding this identity gives \(u\) times the determinant with rows \((h,h',h'')\), \((u,u',u'')\), \((v,v',v'')\) at the same interior point. Thus the original determinant zero gives a zero of this derivative determinant. [Lean confluence lemma](../lean/WholeSquareDetRatioRolle.lean)

## The two axes

Write \(f(s)=s^{1/3}\). The elementary determinant identity \(\det(g+t)=D+tK\), with a common translation in every entry, makes \(\det(g-c)=0\) at \(c=D/K\). For the first axis, replace the second and third rows by adjacent difference rows. As functions of \(y\) the three rows are then
\[
h(y)=f(A_0+y)-c,\qquad
u(y)=f(A_1+y)-f(A_0+y),\qquad
v(y)=f(A_2+y)-f(A_1+y).
\]
To see that the hypotheses of the Rolle lemma hold, write \(x_0<x_1<x_2\) for the corresponding positive cube roots at \(y\). Here \(u=x_1-x_0>0\). Using \(f'(s)=1/(3f(s)^2)\) gives
\[
uv'-u'v
=
\frac{(x_1-x_0)(x_2-x_1)(x_2-x_0)
      [x_0x_2+x_1(x_0+x_2)]}{3x_0^2x_1^2x_2^2}>0 .
\]
This gives a derivative determinant zero at \(\eta\in(B_0,B_2)\).

Undo the row subtractions and transpose the resulting determinant. Its rows now evaluate the three functions \(f(x+\eta)-c,\ f'(x+\eta),\ f''(x+\eta)\) at \(A_0,A_1,A_2\). The first comparison function \(f'\) is positive and the comparison Wronskian is \(f'f'''-(f'')^2=2/(27f^{10})>0\). A second confluence gives \(\xi\in(A_0,A_2)\). With \(s=\xi+\eta\) and \(z=f(s)>0\), the final determinant is
\[
\det\begin{pmatrix}
 f(s)-c & f'(s) & f''(s)\\
 f'(s) & f''(s) & f'''(s)\\
 f''(s) & f'''(s)& f''''(s)
\end{pmatrix}
=\frac{4(9z-5c)}{243z^{16}}=0.
\]
It follows that \(5D=9zK\), with \(a<z<Z\). [Lean derivative calculations](../lean/WholeSquareDetRatioConfluent.lean) · [Lean grid evaluation and endpoint bounds](../lean/WholeSquareDetRatio.lean)

## Applying the interval to a congruence

For every real \(r\), the checked interval is
\[
9(a-r)K<5D-9rK<9(Z-r)K.
\]
For an integral grid, suppose an independent congruence argument gives \(M\mid5D-9rK\) with \(M>0\) and an integer representative \(r\le a\). Then \(5D-9rK\) is a positive multiple of \(M\), so \(M<9(Z-r)K\). If a congruence allows every representative modulo \(q>0\) with the same divisor \(M\), the representative \(a-q<r\le a\) gives \(M<9(Z-a+q)K\). These consequences assume the joint divisibility input and use neither a specific congruence modulus nor a claim of finiteness. [Lean real pencil bound](../lean/WholeSquareDetRatio.lean) [Kernel transcript and source hashes](../evidence/WholeSquareDetRatio_kernel.log)
