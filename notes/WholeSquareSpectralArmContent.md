# Arm content in the two spectral denominators

Let the sorted primitive root grid be \((a,b,e;\ c,d,f;\ h,i,Z)\). In this
note \(x=bcZ,\ y=afi,\ z=edh\) are the **physical transversal products**,
and \(\Delta\) is the product of the six physical axial cube gaps. Write
\(\rho_j=4\Delta/m_j^2,\ m_j=z^3-j^3,\ B_j=\operatorname{den}(\rho_j)\)
for \(j=x,y\). The signed spectral parameters are \(-\rho_y,-\rho_x\),
which have the same reduced denominators. The earlier finite-menu theorem
then applies to the slice \(\min(B_x,B_y)\le C\) for any fixed \(C\).
Its spectral, rectangle and shift finiteness hypotheses are geometric
inputs. Both fractions lie in \((0,1)\), including on both transversal
ties. [Spectral charts and finiteness inputs](WholeSquareSpectralDenominator.md)

## Two positive expansions and simultaneous cancellation

Put
\[
 p=b^3-a^3,\quad r=c^3-a^3,\quad
 u=Z^3-i^3,\quad v=Z^3-f^3,\quad
 J=uv(u+p)(v+r).
\]
The complete grid gives
\[
 \Delta=prJ,\qquad
 m_x=d^3uv+b^3pv+c^3ru,\qquad
 m_y=(p+r)uv+d^3(ru+pv+pr).
\]
For \(A_x=p(u+p)v,\ A_y=r(v+r)u\), both \(m_x,m_y>A_x+A_y\)
and \(A_x A_y=\Delta\). The strict surplus in \(m_x\) is
\(a^3(uv+pv+ru)\). The strict surplus in \(m_y\) is
\((d^3-p)pv+(d^3-r)ru+d^3pr\). Squaring gives the real window directly.

Let \(P=\gcd(f,i),\ Q=\gcd(e,h)\) and let \(W\) be any positive common
divisor of \(P,Q\). Primitivity makes \(W\) coprime to \(Z\). This
uses all nine roots: if a prime divides \(W,Z\), the two cube norm
identities at \(Z\) force it into \(a,d\), and the two near differences
then force it into \(b,c\). The norm identities and differences also
show \(\gcd(W,a)=\gcd(W,b)=\gcd(W,c)=1\). Consequently
\(\gcd(W,J)=\gcd(W,m_x)=1\).

Write \(p=W^3p',\ r=W^3r'\). Clearing the two reduced fractions gives
\[
 W^6\mid\operatorname{num}(\rho_x),\qquad
 W^6\mid4p'r' B_y.
\]
For the second divisibility \(W^6\mid m_y\), since \(W^2\) divides
both \(y,z\). Remove \(W^6\) from \(\Delta\), then use
\(\gcd(W,J)=1\). For the first use \(W^6\mid\Delta\) and
\(\gcd(W,m_x)=1\). The positive numerator of \(\rho_x\) is strictly
smaller than its denominator, so \(B_x>W^6\).
Together with \(W<d\) and \(4pr\le(p+r)^2<d^6\), this gives the
simultaneous height floor
\[
 \boxed{\quad W^{12}<d^6\min(B_x,B_y).\quad}                  \tag{1}
\]
In particular a bounded smaller denominator requires
\(W=O(d^{1/2})\). When \(W^6\ge C\) and the minimum denominator is
at most \(C\), only \(B_y\) can be the smaller one. Then the scaled
near gaps must carry the missing factor \(W^6/\gcd(W^6,4B_y)\).

## The parallel arm determinant

Take \(F=f/P,\ I=i/P\). If the normalized arm determinant vanishes,
the equal reduced directions give \(e=QF,\ h=QI\) with \(P>Q>0\).
Now put
\[
 R=P^3-Q^3,\qquad M=(ZQ)^3-(aP)^3 .
\]
The additive equations give \(p=I^3R,\ r=F^3R\). Subtracting the
two cube norm identities at \(Z\) gives the exact factorization
\[
 m_y=(FI)^3 R M,\qquad
 \rho_y=\frac{4J}{(FI)^3 M^2}.
\]
Thus all of \(R^2\) cancels from the physical squared difference.
Since \(W^3\mid M\), the remaining reduced denominator satisfies
\[
    W^6\mid4B_y,\qquad W^6\le4\min(B_x,B_y).                  \tag{2}
\]
This covers all primes together and does not assume a distribution
of cube classes. Cancellation of \(R^2\) still leaves the moving
cube chord \(M\).

There is an additional integral restriction in the fast region. Let
\(k=adZ/G_T\), \(S\) be the smaller adjacent-transposition score,
\(U=\min(f,i)\), \(L=\min(b,c)\), and \(H=\max(F,I)\). The separations
are \(aS\le kL,\ dS\le kU\). Set
\[
 j=P-Q,\qquad m=|Ic-Fb|.
\]
Both are positive integers. For \(m\), use
\((Ic)^3-(Fb)^3=(I^3-F^3)a^3\) and \(f\ne i\).
The positive difference of two integral cubes is larger than their
root step times the square of the larger root, so
\(mL^2<Ha^3\). Using \(L<d\) and the two separations then gives
\(m S^4< Hk^4U\). The larger of \(f,i\) has corresponding outer
ordinary step \(jH\), so \(jH\,U^2<d^3\) and \(jH S^3<k^3 U\).
Multiplying cancels \(H\):
\[
 j\,m S^7<k^7 U^2.
\]
In the fast slice \(Z^2\le B S^7\), this gives the strict integer
budget \(jm<Bk^7\) and \(Bk^7 U^2>Z^2\). For \(B=k=1\) parallel
arms are excluded. For \(B=2,k=1\) parallel arms require \(j=m=W=1\).
For fixed caps on \(B,k\), each of the two integer
steps has a finite menu, and \(W\mid j\) makes that menu also bound
\(W\). The bound on \(W\) here controls the forced divisor in (2),
while the remaining factors of \(M\) can vary.

## Remaining height regimes

For *either* determinant branch a positive common divisor \(W\)
divides the ordinary step on the short upper arm. Its integral step
and cube gap give \(W U^2<d^3\). Therefore
\[
 W S^3<k^3U,\qquad
 Z^2\le B S^7\ \Longrightarrow\ W^7<B^3 k^{21} Z .
\]
On a primitive sequence of unbounded height, the finite-menu theorem
forces \(\min(B_x,B_y)\to\infty\), and bounded-score finiteness forces
\(S\to\infty\). At bounded \(k\) this also forces \(W/d\to 0\),
since \(W U^2<d^3\) and \(dS\le kU\).
For \(T\ne0\), the determinant budget forces \(H_+H_-\to\infty\) at
bounded \(k\), whether fast or slow. In the fast region it gives
\(Z^6<B^3k^{21}(1+H_+H_-)^7\). For \(T=0\) in the fast region
with \(B,k\) bounded, the two positive step estimates give
\(H\asymp Z^{1/7}\), \(P,Q\asymp Z^{6/7}\), \(U\asymp Z\).
Indeed \(S^4<k^4HZ\) and \(H S^3<k^3Z\) respectively bound \(H\)
above and below after eliminating \(S\), and the fact \(Q=P-j\)
transfers the bounds from \(P\) to \(Q\). The inequality
\(jH U^2<d^3\) and the upper separation give \(d\asymp Z^{5/7}\).
The lower bounds \(m S^3<Hk^3L\) and \(mL^2<Ha^3\) then force
\(L\asymp Z^{5/7}\) and \(a\asymp Z^{3/7}\), using \(L<d\)
and \(aS\le kL\) for the corresponding upper bounds.
The slow region still allows the difference \(P-Q\) to grow
under these estimates.

For parallel arms of bounded primitive height, there is a separate
qualitative finiteness argument, independent of \(k\) and of the
score threshold. Fix \(F,I>0\) with \(F\ne I\) in the finite menu.
Normalize by \(a\) and put \(\lambda=(P^3-Q^3)/a^3>0\). The three
cubical values \(1+I^3\lambda,\ 1+F^3\lambda,\
1+(F^3+I^3)\lambda\) have different simple zeros. The three
radicals form a connected degree-27 cover, with the three stated
zeros and infinity of index three, so the genus is ten.
Faltings gives a finite list of \(\lambda\).
For each such \(\lambda\), \(t=Q^3/a^3\) supplies three further
cubical values \(t,\ t+\lambda,\ (F^3+I^3)t-1\).
Their zeros \(0,-\lambda,1/(F^3+I^3)\) are again distinct.
The same genus calculation gives a finite list of \(t\).
These two parameters and the direction determine the nine
normalized cubes; positivity gives unique rational roots and
primitivity recovers their original integral scale. The genus
calculations and Faltings are written arguments.

There is also a qualitative finiteness criterion with no bound on
\(k\) and either determinant sign. If \(W\ge c d\) for a fixed \(c>0\),
then \(p',r'<c^{-3}\); they are distinct positive integers.
For fixed \(p',r'\), the three cubical values \(t,t+p',t+r'\), where
\(t=(a/W)^3\), again give the genus-ten cover just described. The
positive integral normalized pairs \((e/W,f/W),(h/W,i/W)\) realize
gaps \(r',p'\), so their larger roots have squares below \(r',p'\)
respectively. This leaves finitely many normalized arm roots and
finitely many \(t\). The nine cube identities determine the full
normalized grid, and its primitive representative is unique.
Thus any escaping primitive sequence has \(W/d\to0\), independently
of the value of \(k\). The curve argument is external to Lean.

The unrestricted case still requires upper control of a reduced
spectral denominator or an independent bound on the height.
The earlier real scaled grid with prescribed transversal products
lies in the slow score region. The quantity \(\Delta/G_T^6\) and
the six scores are fixed there, so both signed spectral fractions
are fixed rational numbers while \(Z\) grows. The real grid admits
no common rational root scaling, as witnessed by the valuation of
its cube ratio \(1000/3\). Attainability of the remaining regimes
by any sequence of primitive integral grids is open.
[Earlier real control](WholeSquarePivotWeight.md#real-compatibility-with-exact-integral-transversal-products)

[Lean declarations](../lean/WholeSquareSpectralArmContent.lean) · [Pinned kernel audit](../evidence/WholeSquareSpectralArmContent.kernel.log) · [Determinant budget](WholeSquareArmDeterminant.md)
