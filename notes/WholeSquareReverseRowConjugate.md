# The conjugate of the reverse-line quadratic

Take a positive primitive line \(x<y<z\) with
\(y=x+tm,\ z=x+tn\), where \(m/n\) is reduced and
\(\gcd(z,t)=1\). Put \(\ell=n-m\), \(S=x+y+z\),
\(N=zn+x\ell\), \(d=\gcd(S,N)\), \(U=S/d\), and \(V=N/d\).
Use \(K/L\) for the outer-to-first cube gap ratio. The coefficients
of the reverse-line quadratic are
\(A=3(Km-Ln)\), \(B=3((K-L)n^2-K\ell^2)\),
and \(E=(K-L)n^3-K\ell^3\). Let \(G=\gcd(A,B,E)\).

The primitive quadratic factors as

\[
 \frac{A X^2-B X+E}{G}=(tX-z)(UX-V).
\]

In particular \(E/(zG)=V\). The other root is between \(0\) and \(n\),
and the physical root \(z/t\) exceeds \(n\). The primitive
discriminant is the square of \(zU-tV=(xy+xz+yz)/d\).
Taking the product with the coprime coefficients \(t,-z\)
preserves exactly the content of \(U,-V\).
[Factorization](../lean/WholeSquareReverseRowConjugate.lean)

## Uniform gain and its sharp exponent

The denominator reduction satisfies

\[
 3N=(n+\ell)S+t(n^2-n\ell+\ell^2),\qquad
 d\mid 3(n^2-n\ell+\ell^2).
\]

For the divisibility, multiply \(S=3z-t(n+\ell)\) by the quadratic
in parentheses and use \(\gcd(z,t)=1\).
Because \(zn<N\), \(d\le 3n^2\) gives \(z<3nV\).
Also \(nS<3N\) and \(d\le S\) give \(n<3V\).
Consequently

\[
 z<9V^2,\qquad z^3<9(E/G)^2.
\]

Multiplying the latter across the three primitive lines and applying
the existing primitive endpoint product bound gives
\(Z^3<729(\prod_i (E_i/G_i))^2\) on either axis.
This reduces the exponent in the height estimate after full
coefficient cancellation. Its right side still varies with the grid.
[Line bounds](../lean/WholeSquareReverseRowConjugate.lean) · [Product estimate](../lean/WholeSquareReverseRowConjugateControl.lean)

The primitive line \((r^2,r(r+1),(r+1)^2)\) with \(r>0\) attains
\(V=r+1=\sqrt z\) for \(t=1,m=r,n=2r+1\),
\(K=r^3+(r+1)^3,L=r^3\). Here \(N=(r+1)S\).
The square-root exponent cannot be raised by conditions on a
single line. [Sharp line](../lean/WholeSquareReverseRowConjugateControl.lean)

## Comparing parallel lines

In the original root units the three conjugate coordinates are
proportional to
\((x^2-yz,y^2-xz,z^2-xy)\). The proportionality factor giving
primitive coordinates is \(1/(td)\). Every cube gap of the unscaled
triple equals the original gap times
\(J=x^3+y^3+z^3-3xyz\), and repeating the quadratic map multiplies
the original triple by \(J\). For any two parallel lines with a
nonzero common outer gap, restoring common gaps after taking
conjugates by rational line rescalings is equivalent to equality
of their \(J\) cube classes. Dividing by \(td\) only introduces a
cube factor in the new gaps. The first coordinate of the conjugate
is negative on a positive ordered line.
[Gap identities and gluing criterion](../lean/WholeSquareReverseRowConjugateControl.lean)

## Two axes with a missing center

For fixed positive integer endpoints \(a<b\), place a middle
root \(y/d\) strictly between them in lowest terms.
Clear denominators to get \((ad,y,bd)\), and let \(t\) be
its ordinary step gcd. Then \(t\mid b-a\).
The new conjugate numerator is unchanged by clearing or removing
common root content with the ordinary slope fixed. Write
\(C=a^2+ab+b^2\). The identity
\(tN+adS=C d^2\) and \(\gcd(S,d)=1\) give
\(\gcd(S,N)\mid C\). Thus

\[
 \frac{b}{C}\,d^2<V\le b^2d^2 .
\]

Apply this to the existing center-missing family on the fixed
rectangle \((1,10;9,12)\). The two outer rows have middle
denominator \(v\) and the two outer columns have middle denominator
\(u\), using the notation of the construction. All four quotient
numerators grow quadratically in their corresponding denominator.
With the existing choice \(\log u/\log v\to1\), this gives growth
at least \(Z^{1-\epsilon}\) up to a constant for every \(\epsilon>0\)
on all four lines at once. The construction uses the written
elliptic return and height argument to make \(u,v\) unbounded.
The arithmetic implication is checked in Lean. The middle two
lines still require the center cube.
[Fixed endpoints](../lean/WholeSquareReverseRowConjugateControl.lean) · [Existing eight-cube construction](WholeSquareRungeTerminal.md)
