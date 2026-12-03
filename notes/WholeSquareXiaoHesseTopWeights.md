# The two largest physical weights in the saturated branch

Write \(Q=b/\gcd(b,B)\) for the Hesse denominator excess. In the branch
\(Q=t^3>Z^3\), write \(d_x^3=q_x\) for the weight in physical cell \(x\).
Here \(L=kt^3\) with \(k=1\) or \(2\). The nine \(d_x\) are pairwise
coprime and have product \(t\). Let \(A_x\) be the product of the
four weight roots in the row or column of \(x\), excluding \(x\).
Let \(C_x\) be the product over the complementary rectangle.
[Definitions and saturation](WholeSquareXiaoHesseFermat.md)

## Two nonattacking weights

The charge gives \(d_x^2C_x\mid g_x\). Write
\(g_x=d_x^2 C_x e_x\), where \(e_x\) is a positive integer. Since
\(t=d_x C_x A_x\), the exact relation is
\[
 t d_x e_x=g_x A_x,\qquad d_x e_x<A_x .
\]
This holds at all nine cells and includes unit weights.

For any two nonattacking positions \(x,y\), let
\(J=\prod_{z\ne x,y}d_z\). Both \(A_x\) and \(A_y\) divide \(J\).
Consequently \(d_x<J\) and \(d_y<J\), which gives \(t<J^3\).
For a more precise comparison, let \(u,v\) be the other two
corners of the rectangle through \(x,y\), and let \(z\) be the
remaining row and column intersection. The two arm sets overlap
at \(u,v\), and their union omits \(z\) from the seven positions.
Thus
\[
 A_xA_y=J\frac{d_ud_v}{d_z},\qquad
 t\,d_z e_x e_y<J^2d_ud_v .
\]
No maximality assumption is needed on \(x,y\).
[Full-grid theorem](../lean/WholeSquareXiaoHesseTopWeights.lean)

## Two weights on one physical line

Suppose \(x,y\) share a row, with weight roots \(a,b\). Let \(c\) be
the weight root at the third cell in that row. Write \(P_i\) for the
product of the two weight roots off that row in column \(i\), where
\(i=1,2,3\) label \(x,y\), and the third cell in that order. Then
\[
 J=cP_1P_2P_3,\quad A_x=bcP_1,\quad A_y=acP_2,\qquad
 e_xe_y<c^2P_1P_2=Jc/P_3.
\]
Indeed the two strict inequalities are
\(a e_x<bcP_1\) and \(b e_y<acP_2\). The exact product identity
also gives \(t^2e_xe_y\le Z(Z-1)c^2P_1P_2\), since the two
physical roots lie on a strictly ordered line. Transposing gives
the same statements for a column. For fixed seven weights these
relations bound both positive integer residues \(e_x,e_y\).
[Aligned cycle in Lean](../lean/WholeSquareXiaoHesseTopWeights.lean)

Let \(u,v\) be the normalized roots in the other two rows in
column 3, and \(w\) the normalized root in the marked row in
column 3. Their common normalization is division by \(t\).
The reduced denominators of \(u,v\) divide \(J\). Put
\(\alpha=e_x/(cP_1)\), \(\beta=e_y/(cP_2)\),
\(\nu=k-u^3-v^3\), and \(\lambda=a/b\). The ninth equation is
\[
 w^3=(\alpha\lambda)^3+(\beta/\lambda)^3-\nu .
\]
Indeed the four arms of the physical cross through \(w\) have cube
sum \(k+w^3\). Clearing the two moving weights gives the binary
sextic
\[
 (ab\,w)^3=\alpha^3 a^6-\nu a^3b^3+\beta^3 b^6 .
\]
The three coefficients have finitely many choices for fixed \(J\)
and a fixed assignment of its factors to the seven positions.

In fact the quadratic in \(a^3/b^3\) has nonzero discriminant.
If \(\nu^2=4(XY)^3\) where \(X=\alpha\lambda\) and
\(Y=\beta/\lambda\), put \(q=\nu/(2XY)\). Then
\(q^2=XY,\ q^3=\nu/2\), and the ninth equation gives
\[
 (wY)^3=(q^3-Y^3)^2 .
\]
Since \(wY>0\), \(h=(q^3-Y^3)/(wY)\) is nonzero and
\(h^3=q^3-Y^3\). This contradicts Fermat's theorem at exponent 3
over \(\mathbb Q\). For fixed coefficients, \(z=\lambda w\) gives
\(z^3=\alpha^3\lambda^6-\nu\lambda^3+\beta^3\). The right-hand side
has six simple roots and the degree-three cover is unramified at
infinity. Its smooth projective model has genus four by
Riemann–Hurwitz. [Physical cross equation and discriminant](../lean/WholeSquareXiaoHesseTopWeights.lean)

## A numerical bound when the largest weight is a prime power

In the aligned case put \(V=t/(abc)=J/c\). Assume \(a\ge b\),
with \(a\) one of the largest two weight roots, and consider the
two opposite-row roots in column 1. Both are divisible by \(bc\)
by their complementary rectangle charges. Write them as \(bc\,H\)
and \(bc\,G\) in increasing order. The opposite row gap pays
\((abc)^3\) and is the same in this column, so
\[
 0<H<G<Va,\qquad
 a^3\mid (G-H)(G^2+GH+H^2).
\]
Primes of \(a\) see both roots as units because the two cells are
physical arms of the pivot. This also follows from the exact
coordinate gcd. In particular these primes are coprime to \(GH\).

For each prime power \(p^e\parallel a\) with \(p\ne3\), at most one
of the two factors contains \(p\), by the identity
\(G^2+GH+H^2=(G-H)^2+3GH\). The entire \(p^{3e}\) then divides one
factor, giving
\[
 p^{3e}<3V^2a^2.
\]
For \(p=3\), first \(3\mid G-H\), since \(G^3-H^3\equiv G-H\bmod3\).
The quadratic factor has exact valuation one from the displayed
identity. Hence \(3^{3e-1}\mid G-H\), and \(3^{3e}<3Va\), which
also satisfies the preceding estimate.

If \(a=p^e>1\), this proves \(a<3V^2\). With \(b\le a\), it follows
that
\[
 t<9J(J/c)^4\le 9J^5.
\]
The same proof uses a column when the two largest weights are
column-aligned. The cutoff applies to either \(k\) and requires
no rational point enumeration. In particular it applies when
\(t\) has four distinct prime factors, because the small-support
theorem then forces four occupied weights, each a prime power.

At any physical pivot \((r,c)\), let \(D_r=\prod_j d_{rj}\) and
\(E_c=\prod_i d_{ic}\). The same argument uses the product
\(D_r/d_{rc}\) to divide the opposite row pair and \(E_c/d_{rc}\)
to divide the opposite column pair. Thus every prime power
\(p^e\parallel d_{rc}\) satisfies
\[
 p^{3e}<3d_{rc}^2\min(t/D_r,t/E_c)^2 .
\]
This bound applies at all occupied positions and uses the tighter
of the two normalization scales at each one.
[Opposite gap and charge theorems](../lean/WholeSquareXiaoHesseWeights.lean)

## Scope of the bounds

The displayed size inequalities allow unbounded \(J\) even
with the two largest weights selected. For instance, for
\(M=8!\) and arbitrarily large multiples \(N\) of \(M\), the nine
integers \(N+1+iM\) for \(0\le i\le8\) are pairwise coprime and
comparable. They can be assigned so that the largest two have
either placement. Their ratios \(d_x/A_x\) tend uniformly to zero.
Both common sums admit strictly ordered additive real cube
profiles with every normalized cube strictly between \(0\) and
\(1\), for example \(k/3+\delta(3r+c-4)\) with small positive
\(\delta\). These satisfy all nine real size constraints and the
physical cross identity. This comparison concerns the real
inequalities. The exact integer residues, divisibilities, and
rationality of the roots impose additional conditions.

For a composite \(a\), let \(a_{\mathrm{lin}}\) contain the prime
powers paid by \(G-H\), with the power of 3 assigned to this side.
Put \(a_{\mathrm{quad}}=a/a_{\mathrm{lin}}\). The same proof gives
\[
 a_{\mathrm{lin}}^3<3Va,\qquad
 a_{\mathrm{quad}}^3<3V^2a^2,\qquad
 \frac{a_{\mathrm{lin}}^2}{3V}<a_{\mathrm{quad}}<
       3V^2a_{\mathrm{lin}}^2 .
\]
Thus a large aligned weight must split into factors at two different
scales. The inequalities allow both factors to grow. The ninth sextic
and the two Fermat pairs remain simultaneous rational constraints
with moving coefficients. An effective bound for unrestricted \(J\)
and the general aligned case remains open here. The numerical cutoff
and the overlap refinement use the written proofs above.
