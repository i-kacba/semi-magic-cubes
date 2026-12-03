# Exact gap content removed from a polar coordinate

Write \(y=x+tm,\ z=x+tn\) with \(t>0\), \(0<m<n\), and
\(\gcd(m,n)=1\). The root triple is primitive exactly when
\(\gcd(x,t)=1\). Put
\[
  Q=m^2-mn+n^2,\quad S=x+y+z,\quad N=zn+x(n-m),\quad
  h=\gcd(y^3-x^3,z^3-x^3),\quad d=\gcd(S,N).
\]
Then
\[
                       d=\gcd(Q,h/t).
\]

The coprimalities of \(Q\) with \(m,n,n-m\) follow from reducing
\(Q\) to \(n^2,m^2,m^2\) modulo those steps. The linear forms
\(S=3x+t(m+n)\), \(N=(2n-m)x+tn^2\) have determinant \(Q\)
in \((x,t)\), so their gcd divides \(Q\) by primitivity.
Write \(A=y^2+xy+x^2,\ B=z^2+xz+x^2\). The identities
\[
 h/t=\gcd(mA,nB),\qquad B=xS+tN,\qquad B-A=t(n-m)S
\]
give \(d\mid A,B\), hence \(d\mid\gcd(Q,h/t)\).
Conversely, any divisor \(f\mid Q,h/t\) divides \(A,B,tS\).
The adjugate identity \(3N-(2n-m)S=Qt\) gives \(f\mid3tN\).
Using \(B=xS+tN\) yields \(f\mid3xS\); Bézout for \(x,t\) gives
\(f\mid3S\). Away from 3 this proves divisibility into both \(S,N\).
At 3, \(9\nmid Q\) by coprimality of \(m,n\). If \(3\mid f\),
the two conditions \(3\mid Q,B\) force \(3\mid m+n,t\),
which in turn give \(3\mid S,N\). In fact
\[
             3\mid d\quad\Longleftrightarrow\quad
             3\mid t\ \text{and}\ 3\mid m+n .
\]
Thus 3 occurs to exponent exactly one in this case.
The adjugate and the endpoint formula also give \(\gcd(d,z)=1\).
A common divisor of \(d,z\) divides \(x(n-m)\), hence \(x\),
then \(t\), and thus is 1.
[Integral identities and ramification](../lean/WholeSquarePolarGapGcd.lean)

Both coprimality assumptions matter. With \((x,t,m,n)=(1,1,2,4)\),
the two proposed gcds are 1 and 2. With \((2,2,1,2)\) they are
2 and 1, respectively.

## The shared raw gap content

Let \(H_h\) be the gcd of the first and outer horizontal cube gaps
in the sorted additive grid. It is the same in all three actual rows.
If row \(i\) has content \(c_i\), primitive ordinary-step gcd \(t_i\)
and slope numerator and denominator \(m_i,n_i\), then
\[
 d_i=\gcd\!\left(Q_i,\frac{H_h}{c_i^3t_i}\right).
\]
The three columns satisfy the transposed formula with \(H_v\).
In particular, cancellation on a row requires a factor in the
shared \(H_h\) remaining after both exact divisions.
[Full-parameter row formula](../lean/WholeSquarePolarGapGrid.lean)

At the maximum root let \(z_h,z_v\) be the two primitive endpoints
and \(\gamma=\gcd(z_h,z_v)\). For a primitive grid \(z_h z_v=Z\gamma\).
The reduction factors \(d_h,d_v\) are coprime to \(\gamma\), including
at 3. With \(V_h=N_h/d_h\), \(V_v=N_v/d_v\), the strict estimate
\(N_i<2z_i n_i\) gives
\[
 \frac{V_hV_v}{\sqrt{\gamma}}
 <\frac{4 Z\sqrt{\gamma}\, n_h n_v}{d_h d_v}.
\]
This is an upper envelope in the actual gcd parameters. The exact
polar identity \(t_i d_i V_i=z_i^2-x_i y_i\) also gives
\[
 \frac{V_hV_v}{\sqrt{\gamma}}
 <\frac{Z^2\gamma^{3/2}}{t_h t_v d_h d_v}\le Z^{7/2}.
\]
The last comparison uses positive integral step and reduction
factors and \(\gamma\le Z\). The bound of the required smaller order
would need joint control of the reduced slopes or a lower bound for
the extracted contents on these two lines.
[Intersection and product estimate](../lean/WholeSquarePolarGapGrid.lean) · [Polar identity](../lean/WholeSquareReverseRowConjugateControl.lean)

## Both far lines of the eight-cube family

Use the existing fixed-corner family \((1,10;9,12)\) with missing
center. Write \(v\) for the reduced denominator of the two new
horizontal marks and \(u\) for that of the two vertical marks.
Set \(L=\operatorname{lcm}(u,v)\), \(k=\gcd(u,v)\), \(Z=12L\).
The shared raw gap content is explicit in this family. If the
top horizontal mark is \(b/v\) in lowest terms, the first and outer
cube gaps give
\[
  H_h=(L/v)^3\gcd(b^3-v^3,999),
\]
since \(\gcd(b^3-v^3,v^3)=1\). Similarly
\(H_v=(L/u)^3\gcd(a^3-u^3,728)\) for the left vertical mark \(a/u\).
The completed exterior row contents are multiples of \(L/v\) and
the exterior column contents are multiples of \(L/u\). Their
normalized \(h\) are therefore at most \(999\) and \(728\),
respectively. Large clearing denominators do not force large
polar cancellations in these four lines.

The far lines have fixed endpoints \((9,12)\) and \((10,12)\).
The earlier fixed-endpoint estimates give \(333V_h>12v^2\) and
\(364V_v>12u^2\). The primitive endpoints divide \(12v,12u\),
respectively, so \(\gamma\le 12k\). The arithmetic implication is
\[
              \frac{V_h V_v}{\sqrt{\gamma}}
              >\frac{Z^2}{\sqrt{12}\,(333\cdot364)} .
\]
The same constants cover the other complete exterior row-column
pairs. The fixed-endpoint lower coefficients for \((1,10)\) and
\((1,9)\) are larger than the far coefficients, and each intersection
root is at most \(12\) before clearing. Its two primitive versions
divide \(12v,12u\) at the far corner, or the corresponding multiples
of \(v,u\) at the other corners. Thus their gcd is always at most
\(12k\).

The two denominator parameters can grow along the previously
constructed family. The lower bound therefore rules out a
subquadratic estimate that uses only the completed outer lines
and the additive values of the center-missing grid. The two lines
through the missing center are not complete cube lines in this
control. A bound for the full nine-cube grid remains open.
[Checked arithmetic](../lean/WholeSquarePolarGapGrid.lean) · [Fixed-endpoint estimates](../lean/WholeSquareReverseRowConjugateControl.lean) · [Existing elliptic family](WholeSquareRungeTerminal.md)
