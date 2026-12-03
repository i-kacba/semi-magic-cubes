# Exact determinant credit in the ordinary-step budget

Let \(D=\det(g)\), \(K\) be the adjacent mixed minor, \(\Delta\) be the product of the two cubic Vandermondes, and \(J\) be the product of the eighteen ordinary axial steps. Write \(a=g_{00}\), \(Z=g_{22}\), \(W=Z-a\), \(E=\mathrm{afterInert}(g,S)\), and \(T=DK\). All statements below use the sorted positive root grid. The step and width bounds use primitive integral roots and any eligible set \(S\).

## The joint denominator

The least common denominator of \(D/\Delta\) and \(K/\Delta\) is \(q=\Delta/h\), where \(h=\gcd(\Delta,D,K)\). Write \(D=hd,\ K=hk\). The unprojected numerator of \(\Delta/T\) is
\[
  \rho(\Delta,T)=\rho(q,hdk),\qquad \rho(u,v)=u/\gcd(u,v).
\]
The two normalized ratios give \(q,d,k\); computing the product credit also uses \(h\) modulo the remaining factors of \(q\). In arbitrary integer data with \(q,d,k\) fixed, \(h=1\) leaves \(\rho(q,dk)\) and \(h=q\) makes the numerator one. The physical grid fixes \(h\) through its cube spacings. The denominator identity by itself supplies no estimate of that arithmetic overlap. On a positive sorted integer grid the two far-arm weights of \(D-ZK\) give \(128Z^6<5q\). In fact \(h\mid D-ZK\) and the latter is positive. Both weighted interpolation estimates remain valid after replacing \(D-ZK\) by \(h\). The larger of \(g_{20},g_{02}\) has cube greater than \(Z^3/2\), and both middle arms are at least \(2\). The retained \(E\) divides \(\rho(\Delta,T)\), which divides \(q\). A bound on \(q\) therefore bounds \(Z\), and even \(q\le C Z^3\) gives the finite box \(128Z^3<5C\). In the complementary range \(q> C Z^3\), the actual product numerator still depends on the overlap with \(hdk\).

Put \(G=\gcd(\Delta,T)\), \(N=T/G\), and \(R=\Delta/(EG)\). Here \(N\) is the numerator of \(T/\Delta\) in lowest terms, and \(R\) counts the unpaid exponents on the primes removed by the projection. Precisely, \(v_p(R)=0\) at retained primes and \(v_p(R)=(v_p(\Delta)-v_p(T))_+\) at every inert or selected prime. We have
\[
 \Delta=EGR,\qquad ERT=\Delta N.
\]

## Actual credit in the step bound

The existing incidence and inert-step theorem gives \(\Delta\mid ETX\) and \(X^4\mid J^2\) for the corresponding product \(X\) of incidence, rectangle, eligible and inert factors. Bézout cancellation by \(T\) gives \(\Delta/G\mid EX\). The exact equality \(\Delta/G=ER\) then yields \(R\mid X\), so
\[
  R^4\mid J^2,\qquad R^2\le J,\qquad 4096 R\le W^9.
\]
In particular the ordinary-step bound sharpens to \(\Delta^2\le E^2G^2J\). Combining \(R^2\le J\) with the weighted gap and determinant estimates gives
\[
  \mathrm{armProduct}(g)\,Z^4<EG,\qquad 4Z^4N<E .
\]
When all nine cells are units at an inert prime, both determinant credits contain the full depth \(v_p(\Delta)\). The full gap part of any finite set of such primes therefore divides \(N\). This is an explicit contribution to the strengthened lower bound. Even a quartic cap \(E\le MZ^4\) forces \(4N<M\).

For the opposite carrier \(X_0=U^3\Lambda=(S_rS_c)^3N_{22}\) from the opposite-core calculation, the stronger floor reads
\[
  4Z\,N\,c_{22}^{\,3}\rho(X_0,E)<\Lambda\,\rho(E,X_0).
\]
The exact cubic-cap condition still compares \(\Lambda\rho(E,X_0)\) with \(M c_{22}^3\rho(X_0,E)\).

## The real constraints on the same quotient

The exact divided-difference evaluation for \(K/\Delta\) and the interpolation bounds \(Z<D/K<9Z/5\) give the two-sided inequality
\[
 \frac{6561}{5}\frac{a^{32}}{Z\Delta}
 <\frac{ER}{N}=\frac{\Delta}{T}
 <\frac{59049}{25}\frac{Z^{31}}{\Delta}.
\]
Thus, in a region with \(a\ge Z/L\) and \(\Delta\ge bZ^{18}\) for fixed \(L,b>0\), \(ER/N\) is of order \(Z^{13}\). In this region a cubic cap \(E\le MZ^3\) requires \(R/N\) to be at least a constant times \(Z^{10}/M\), while \(R/N\le R\le W^9/4096\). The required saving cannot come from an additional copy of the same two determinant credits.

The width-sensitive determinant bound \(27a^{16}Z^3 T <\Delta W^6\) gives an estimate without a lower bound on \(\Delta\):
\[
        110592\,a^{16}Z^3 N<EW^{15}.
\]
The previous width estimate is the case obtained by dropping \(N\ge1\). If \(Z\le La\), \(E\le MZ^4\), and \(W^{15}\le BZ^{14}\), then \(110592\,ZN<MBL^{16}\). Under the first two bounds the complementary width is quantified by \(M L^{16} W^{15}>110592\, N Z^{15}\). These restrictions hold on the actual integral nine-root grids. The remaining estimate for a global upper cap is an upper bound on the retained numerator, or equivalent arithmetic control on the joint overlap at the primes surviving the projection. The common denominator and the analytic evaluations determine the scale of that overlap problem.
