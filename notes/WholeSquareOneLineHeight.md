# One marked line with arbitrary split support

Let \(d\) be the content of any selected row of a sorted primitive grid, \(X\) its largest root after division by \(d\), and \(Z\) the largest original root. In units of \(d\), the two other rows have common reduced denominators \(w_1,w_2\). The exact reconstruction is \(d=\operatorname{lcm}(w_1,w_2)\). The checked argument also works with any positive common divisor of the marked row in place of its full content. The column version follows by transposition. [Line reconstruction](../lean/WholeSquareSingleLineHeight.lean)

Write \(w_i=I_iJ_i\) with all primes in \(J_i\) congruent to \(1\bmod3\) and all primes in \(I_i\) outside that class. Put \(J=\operatorname{lcm}(J_1,J_2)\), \(I=\operatorname{lcm}(I_1,I_2)\), \(R=\gcd(I_1,I_2)\), and \(S=\gcd(J_1,J_2)\). Then \(J\) and \(I\) are the exact split and nonsplit parts of \(d\), including the full exponents of every prime.

## Numerators and cancellation

Let \(H\) be the full cube gap in the primitive marked row, so \(H\le X^3\). If a shifted row has endpoint numerators \(u<z\) and reduced denominator \(w=IJ_i\), then
\[
(z-u)(z^2+zu+u^2)=H w^3.
\]
Both numerators are units at all primes dividing \(w\). The nonsplit congruence gives \(I^3/c\mid z-u\), with \(c=3\) if \(3\mid I\) and \(c=1\) otherwise. Meanwhile \((z-u)^3<Hw^3\) and \(z^2<z^2+zu+u^2\). Consequently
\[
  w^2<3X J_i^3,\qquad z^2<3H J_i^3.
\]
The rational-pair theorem uses only positivity, an integral gap, and the split factorization of \(w\). [Pair inequalities](../lean/WholeSquareOneLineHeight.lean)

The \(i\)-th shifted row contributes largest root \(z_i d/w_i\). Exactly
\[
 \gcd(w_1,w_2)\frac{d}{w_i}=w_{3-i}.
\]
Thus multiplying a shifted height by this gcd gives \(z_iw_{3-i}\), and multiplying the marked height by it gives \(Xw_1w_2\). Apply both pair bounds, then cancel \(\gcd(w_1,w_2)=RS\) against \(J_1J_2=JS\). This gives
\[
 (RZ)^2<9 X^4 J^3 S,\qquad Z<3 X^2 J^2.
\]
In particular pair-specific split primes enter \(J^3\) in the squared estimate. Only split powers common to both denominators enter \(S\). The same result applies for arbitrarily many split primes and arbitrary phase patterns. [Canonical factors and full-grid bridge](../lean/WholeSquareOneLineGridHeight.lean)

For a split prime, the exponent in \(S\) has an equivalent description directly from the integer grid. If the two unmarked first-column roots are \(b,c\), it is
\[
 v_p(S)=\max\{v_p(d)-\max(v_p(b),v_p(c)),0\}.
\]
Indeed their two denominators are \(d/\gcd(d,b)\) and \(d/\gcd(d,c)\). Equality of denominators along either row makes the truncated formula the same for any common choice of column. Thus only an excess of the marked content depth above both other rows can contribute. [Width and overlap exponent](../lean/WholeSquareOneLineGridHeight.lean)

## The two shifted primitive gap contents

Write the other two rows in their own primitive scales \(d_1,d_2\), with largest normalized roots \(X_1,X_2\). For each row let \(B_i\) be the gcd of its two positive normalized cube gaps from the first root. This gives another estimate for the entire split part without using any residue phases.

For the \(i\)-th shifted row, put \(q=d_i/d\) in lowest terms. Either normalized gap on that row becomes an integer after multiplying by \(q^3\), since it becomes the corresponding gap on the marked row in units of \(d\). Coprimality gives \(\operatorname{den}(q)^3\mid B_i\). Also \(w_i\mid\operatorname{den}(q)\) because every entry in units of \(d\) is \(q\) times an integer. It follows that
\[
  w_i^3\mid B_i,\qquad d^3\mid B=\operatorname{lcm}(B_1,B_2),\qquad J^3\mid B .
\]
In particular \(w_i<X_i\) and \(J\le d<X_1X_2\). If the marked line is the last row, then \(Z<XX_1X_2\).

For any position of the marked row, the full height also satisfies \(Z^2<X^3B\). The far endpoint estimate gives \(Z^2<Hd^2 w_{\rm far}\) and \(w_{\rm far}\le d\), so use \(Hd^3\le X^3B\). Thus a second sufficient uniform condition is \(X^3B\le C\) on some row or column of each primitive grid. This condition refers to the joint gcds of the two shifted primitive triples, rather than a bound on either prime support. The required uniform magnitude bound is open. [Shifted primitive gap contents](../lean/WholeSquareOneLineGlobalHeight.lean)

## Two transverse lines

Choose one row and one column, with normalized heights \(X,Y\), and attach subscripts \(r,c\) to their factors. The two line contents are coprime. A common prime would divide the crossed pair of lines, then every cube by additivity, violating primitivity. Their product therefore divides the intersection root, so
\[
  (J_rJ_c)(I_rI_c)\le Z.
\]
Multiplying the two one-line inequalities and charging the cubed split product to the intersection now gives
\[
  (R_rR_c)^2 (I_rI_c)^3 Z
  <81 (XY)^4 S_rS_c .
\]
This eliminates the need for a separate bound on the full \(J_rJ_c\). [Transverse height](../lean/WholeSquareOneLineGridHeight.lean)

An effective uniform cutoff would follow from the following remaining quantitative condition. Every primitive grid must admit a transverse row and column, possibly varying with the grid, for which
\[
 (XY)^4 S_rS_c\le C (R_rR_c)^2 (I_rI_c)^3
\]
for a fixed explicit \(C\). It would imply \(Z<81C\). Bounds on individual split prime powers give no bound here for the products of their excesses. The two shifted rows have now both been used in the exact height comparison. A uniform control of the remaining joint quantity is open.
