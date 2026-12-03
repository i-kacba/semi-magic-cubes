# Common gap content on primitive eight-cube grids

The proposed bound \(H\le Kq^4\) fails on positive, distinct primitive additive grids with eight marked integral cube roots. Here \(H\) is the smallest of the six positive axial cube gaps and \(q\) is any positive common gap divisor supported on primes \(2\bmod 3\). A constructive Pell family makes every axial gap arbitrarily large, with even the full gap gcd \(G=1\) on a periodic subsequence.

## Fixed rectangle

The marked roots \((a,b,c,d,h,k,l,m)\) are arranged as
\[
\begin{pmatrix}
a^3 & b^3 & l^3\\
c^3 & d^3 & m^3\\
h^3 & k^3 & h^3+l^3-a^3
\end{pmatrix}.
\]
Compatibility means \(a^3+d^3=b^3+c^3\), \(k^3-h^3=b^3-a^3\), and \(m^3-l^3=c^3-a^3\). The six gaps are the absolute differences in the first row and first column, whose sets of values are respectively \(\{a^3,b^3,l^3\}\) and \(\{a^3,c^3,h^3\}\).

For the lattice-normalized extension of \(1,10,9,12\) by an integer factor \(L>0\), two gaps are \(999L^3\) and \(728L^3\). Their gcd is \(L^3\), since \(188\cdot728-137\cdot999=1\). If a prime divides all six gaps, it divides \(L\) and hence \(a\). The gap conditions make the cubes in the first row and first column congruent to \(a^3\) modulo that prime. Compatibility gives the same congruence for the other three marked cubes. All eight roots would be divisible by the prime, contradicting primitivity. This proves \(G=1\) for every such extension, with no density hypothesis. [Lean transfer, \(\texttt{fixed\_content\_one}\)](../lean/WholeSquareEightGapContent.lean)

A concrete check has \(L=798\) and marked roots
\[
\begin{pmatrix}
798 & 7980 & 4424\\
7182 & 9576 & 7700\\
10431 & 11799 & *
\end{pmatrix}.
\]
The missing value is \(1221030260423\), a noncube modulo \(73\). The nine values are positive and distinct, the eight roots are primitive, and the full gcd is one. This is the transposed first normalized rectangle certificate. [Lean control](../lean/WholeSquareEightGapContent.lean) · [Earlier rational certificate](../lean/WitnessSearch.lean)

The written fixed-rectangle construction would therefore have \(G=1\) throughout after primitive scaling. The unformalized input for that route is the existence of an infinite set \(T\) of distinct rational compatible eight-root extensions of the four fixed roots \(1,10,9,12\), with all nine values positive and distinct, all eight roots bounded above by one constant, and all six absolute axial gaps bounded below by a uniform \(\delta>0\). Least clearing denominators must then be unbounded by bounded-box finiteness. The eight-root vector after least clearing is primitive because the fixed entry \(1\) forces any divisor of all numerators to divide the clearing denominator. The two-axes elliptic-density construction in the earlier notes supplies the proposed input on paper. This module does not formalize that density argument. [Fixed-rectangle construction](multiplicative_normalization.md) · [Compact interval argument](one_magic_transversal.md) · [Lean primitive denominator proof](../lean/WholeSquareEightGapContentScale.lean)

## Constructive Pell extension

Take the Pell rectangle with roots \(a,b=a+9,c,d=c+3\). Its invariant is \((2c+3)^2-3(2a+9)^2=78\), and the original two gaps are \((a+9)^3-a^3\) and \(c^3-a^3\). The existing reflected secant gives the third row pair \(0<h<k\le 3a/4+42\) at the first gap. For sufficiently large indices \(k\le 7a/8\) and \(17/10\le c/a\le9/5\). [Pell rectangle](../lean/WholeSquarePellRectangle.lean) · [Checked horizontal secant](../lean/WholeSquarePellStripChord.lean) · [Checked ratio interval](../lean/WholeSquareEightGapContentTangent.lean)

For the third column, normalize \(s=c/a\) and write
\[
T(x,y)=\left(\frac{x(x^3-2y^3)}{x^3+y^3},
              \frac{y(y^3-2x^3)}{x^3+y^3}\right).
\]
The cubic difference is preserved. Put \(T(1,s)=(-u,v)\). In the ratio interval,
\[
7/5<u\le8/5,\qquad 5/6\le v\le11/10.
\]
Apply \(T\) again and negate and swap the coordinates. The new lower entry is \(z=2v+3v^4/(u^3-v^3)>2\), since \(9v^4>(8/5)^3\ge u^3-v^3\). The upper entry \(w\) satisfies \(z<w\le8\). The resulting column pair \((l,m)=(az,aw)\) has \(m^3-l^3=c^3-a^3\). [Exact tangent calculation and interval bounds](../lean/WholeSquareEightGapContentTangent.lean)

The nine values are ordered by the eight marked roots and the missing value \(N=h^3+l^3-a^3\) as
\[
0<h^3<k^3<a^3<b^3<c^3<d^3<N<l^3<m^3.
\]
For \(d^3<N\), use \(d\le 19a/10\), \(l>2a\), and \(7>(19/10)^3\). The original horizontal gap is the least of the six. The other adjacent gaps exceed it by \(c>b\), \(a^3-h^3>a^3/4\), \(l^3-b^3>a^3/4\), and \((a+9)^3-a^3<a^3/4\). The two outer gaps are sums of adjacent gaps. All six tend to infinity as \(a\) does. [Checked ordering and gap argument](../lean/WholeSquareEightGapContentPell.lean)

The first two Pell roots are coprime. A common prime of the eight cleared roots would therefore divide the scale \(L\), and dividing the whole vector and scale by that prime would contradict minimality of \(L\). The primitive cleared grid has \(Z=Lm\le8La\) as its largest known root and \(H=L^3((a+9)^3-a^3)\ge27L^3a^2\). Consequently \(64H\ge 27 Z^2\) on the family. [Lean primitive clearing](../lean/WholeSquareEightGapContentScale.lean) · [Lean family and quadratic growth](../lean/WholeSquareEightGapContentPell.lean)

## Full gap gcd on the Pell subsequence

Consider a prime \(p\) dividing the two original gaps. The prime \(3\) is excluded by \(3\mid c\) and \(3\nmid a\). Modulo any other common prime, the four cubes are equal. When \(x^3=y^3\) and \(x-y\ne0\) in \(\mathbf F_p\), factorization gives \(x^2+xy+y^2=0\) and hence \((x-y)^6=-27x^3y^3\). Apply this to both horizontal pairs to get \(9^6=3^6\) in \(\mathbf F_p\), so \(p\mid728\). The recurrence returns to \((1,9)\) modulo \(728\) in 24 steps. For \(24\mid n\) its horizontal gap is therefore congruent to \(999\) modulo \(728\). Since those two integers are coprime, the two original gaps have no common prime on that subsequence. [Checked prime support and period](../lean/WholeSquareEightGapContentFull.lean)

After clearing, a common gap prime cannot divide \(L\) since it would divide the corner root \(La\) and thus all eight roots. If it does not divide \(L\), it cancels from the \(L^3\) factors in the original two gaps. This gives \(G=1\) after primitive clearing, including split primes. The family disproves any gap bound depending on \(G\) alone or on the inert part \(q\) alone in the class with eight prescribed cubes. The missing arithmetic condition for the full-grid problem is that the positive integer \(N\) be an integral cube. The construction imposes no cube condition on \(N\). [Lean periodic family and falsification](../lean/WholeSquareEightGapContentPell.lean) [Kernel transcript](../evidence/WholeSquareEightGapContent_kernel.log)
