# Integral normalized Hesse sums and both physical chords

Write \(P_{+i}\) and \(P_{-i}\) for the two triples of root transversal products in cyclic order. Their common product \(M\) is the product of all nine roots. Let \(S=\sum P_{+i}^3=\sum P_{-i}^3\) and \(s=S/M>3\). All statements below use the primitive integer grid or its projectively equivalent normalized rational grid.

## Complete exclusion at \(s=5\)

On either tie the repeated scores give a positive projective triple \((1:t:t)\) up to permutation, so
\[
  2t^3-st^2+1=0.
\]
If \(s\) is integral the rational-root divisibilities give \(t=1\) or \(t=1/2\), and \(s>3\) leaves \(s=5\). The earlier note proves that \(s=5\) has rank zero using the usual 2-isogeny formula and torsion reduction. The certificate here instead obtains all rational affine abscissae directly. It avoids Mordell–Weil finite generation, a rank oracle, and a torsion classification. [Previous model and rank argument](WholeSquareDiscriminantPair.md#the-denominator-criterion-on-ties)

The elementary equation is
\[
 E(x,t):\quad x^2-26x-343=xt^2,
 \qquad
 E'(u,t):\quad u^2+52u+2048=ut^2 .
\]
Both are used off the rational 2-torsion abscissa \(0\). For any integer model \(x^2+Ax+B=xt^2\), at a prime outside \(B\) the unique lowest term for negative \(v_p(x)\) is \(x^2\). For positive \(v_p(x)\) it is \(B\). Thus \(v_p(x)\) is even outside the support of \(B\). Translation by \((0,0)\) replaces \(x\) by \(B/x\) and preserves the equation. When \(B=-7^3\) or \(B=2^{11}\) exactly one prime can have odd valuation, and choosing \(x\) or \(B/x\) changes that parity. Unique factorization makes the chosen abscissa a signed square. The negative-square class for \(E\) is impossible by the coprime modulo-16 quartic check. For \(E'\), the quadratic is everywhere positive and forces the sign. Thus the original abscissa on \(E\) is a square or \(-7\) times a square.

Choose a square \(X=r^2\) from \(x,-343/x\). The two numbers \(u=2X-26+2rt\) and \(u'=2X-26-2rt\) have product \(2048\) and both lie on \(E'\) with ordinate parameter \(2r\). One is \(z^2\). Then
\[
 w=(z^2+26+2rz)/2,\qquad
 E(w,z),\qquad
 d(w)=X,\qquad
 d(w)=\frac{(w^2+343)^2}{4w(w^2-26w-343)} .
\]
The denominator is nonzero for \(w\ne0\) because the quadratic would otherwise make \(512\) a rational square. This provides a rational half up to translation.

On \(x\ne0,49,-7\), define a nonnegative integer measure
\[
 \mu(x)=
 \begin{cases}
 |v_2(x)|,&v_2(x)\ne0,\\
 v_2(x-49)+v_2(x+7),&v_2(x)=0 .
 \end{cases}
\]
Translation preserves it, since
\[
 (-343/x-49)(-343/x+7)=-343(x-49)(x+7)/x^2.
\]
For \(v_2(x)\ne0\), \(v_2(d(x))=-|v_2(x)|-2\). For a unit solution of \(E\) the two possible square classes give \(x\equiv1\bmod8\). The quadratic \(x^2-26x-343=(x-13)^2-512\) has depth four, and \(x^2+343\) has depth three. Thus \(d(x)\) is a unit. The identity
\[
 d(x)-49=\frac{(x-49)(x+7)(x^2-154x-343)}
                 {4x(x^2-26x-343)}
\]
shows that \(v_2(d(x)-49)=\mu(x)-2\), because the extra numerator factor is \((x-77)^2-6272\) of depth four. This gives \(v_2(d(x)+7)=3\), and \(\mu(d(x))=\mu(x)+1\). Every rational half of an abscissa outside the exceptional set is again outside it. Arbitrarily many halves would force its fixed \(\mu\) to exceed every integer. The rational abscissae are therefore precisely \(0,49,-7\).

For a positive cubed triple normalized to product one, \(U<0\), and \(x=4U+17\). This removes \(x=49\). The case \(x=-7\) would make each normalized cube a rational root of \(T^3-5T^2+6T-1\), impossible by rational-root divisibility. So both parities would have \(U=-17/4\). Their abscissa difference is the strictly positive axial gap product divided by \(M^2\), which excludes every full grid at \(s=5\), including either tie.

## Primewise balance with all nine roots

At a prime \(\ell\) put \(w_{ij}=v_\ell(g_{ij})\) and \(m=\sum w_{ij}=v_\ell(M)\). The valuations of the three transversal scores on a parity are exactly its three matching sums in this nine-entry array. For every \(h\ge1\) the mask \(w_{ij}\ge h\) is a union of disjoint complete rectangles. Indeed \(g_{ij}^3=X_i+Y_j\) and each rectangle is a matched opposite residue class of \(X_i\) and \(Y_j\bmod\ell^{3h}\). This controls every depth of the zero masks, including at the ninth cell.

Use the same notation on the two physical chord triples \(A_j=H_j\prod_i g_{ij}\) and \(B_j=V_{2-j}\prod_i g_{2-j,i}\), with products of absolute values \(M|\Pi_H|,M|\Pi_V|\). Their projective parameter is again \(s\). For each of the four triples let \(m_i\) be the valuation of its product and \(b_i\) the least of its three valuations. Then, prime by prime,
\[
 d_\ell=v_\ell(\operatorname{den}(s))
       \ \le\ \min_{i\in\{+,-,A,B\}}(m_i-3b_i).
\]
This follows by dividing the three scores by their common \(\ell^{b_i}\). The exact deficit from any entry of the minimum is the valuation of the sum of those three primitive cubes, truncated when the deficit exceeds \(m_i-3b_i\). When the minimum score valuation in a triple is unique, its primitive cubed sum is a unit and that entry gives \(d_\ell\) exactly. Equivalently, if \(G_i\) is the positive content of the \(i\)-th triple,
\[
 \operatorname{den}(s)\ \mid\
 \gcd\!\left(M/G_+^3,\ M/G_-^3,\
             M|\Pi_H|/G_A^3,\ M|\Pi_V|/G_B^3\right).
\]
In particular, exactly two nonunit cells force a unique unit transversal in at least one parity, so \(d_\ell=m\) at such a prime. This two-cell check needs no rectangular closure. With a single nonunit cell, integrality generally needs cancellation. If that cell is used as the pivot and its four axis offsets at the prime are \(a,b,c,d\), then the constant residue of \(S\) is \(ab(c+d)+cd(a+b)\); because all four offsets are units, its vanishing is the reciprocal-sum congruence. At higher depth \(h=w_{ij}\), the same polynomial is congruent to \(S\) modulo \(\ell^{3h}\), so all \(h\) digits required for integrality at this prime are visible.

This balance bounds the denominator by data of the same grid. It does not bound the number of primes, their depths, or all matching contents. The earlier finite-place constructions allow denominator primes of \(s\) in full local nine-root grids for infinitely many primes. A global bound requires arithmetic beyond applying that local condition separately. [Physical chords and local parameter poles](WholeSquareHesseCusp.md)

At \(\ell=3\), if all nine roots are units, then \(v_3(s)=1\) exactly. Their cube residues modulo nine are \(\pm1\). On any rectangle the equality of the two opposite sums forces equality of the unordered sign pairs, since the sums \(-2,0,2\) are distinct modulo nine. The opposite products are therefore equal modulo nine. Hence all six cubed transversal products are the same sign modulo nine, \(S\equiv\pm3\bmod9\), and \(M\) is a unit. Thus a primitive integral-\(s\) grid with \(3\nmid s\) must have a nonunit cell, while the two-cell obstruction excludes exactly two of them.

## Two inequalities for the physical sum and difference

Write \((U_\pm,V_\pm)\) for the normalized affine coordinates of \(D_A+D_B\) and \(D_A-D_B\). The signs of the ordinates can depend on the cyclic convention. They have no effect below. The group points are affine because the two original abscissae are different. The identities for the two physical chord triples and the tripling quotient give their normalized coordinates.

For any affine \((U,V)\) on \(D_s\), put \(L=\operatorname{lcm}(\operatorname{den}(U)^2,\operatorname{den}(V))\). In the equation \(V^2=\operatorname{disc}_s(U)\), substituting \(W=4Ls\) and multiplying by \(16L^3\) gives the monic cubic
\[
 W^3-LU^2W^2+72L^2UW+16L^3(V^2-4U^3+27)=0
\]
with integral coefficients. Thus \(W\) is an integer. In particular with \(L_\pm\) from both physical chords,
\[
 \operatorname{den}(s)\mid 4\gcd(L_+,L_-).
\]

The split cubic gives a separate bound involving just the two abscissae. At any denominator prime write \(d=v_\ell(\operatorname{den}(s))>0\). Order the valuations of the three normalized cubed scores of one chord as \(\alpha\le\beta\le\gamma\). Their sum is zero and \(\alpha\le-d\). If \(\beta<\gamma\), the second elementary coefficient has a unique lowest product term of valuation \(\alpha+\beta=-\gamma\). Therefore \(v_\ell(\operatorname{den}(U))=\gamma\ge d/2\). The other case is \(\beta=\gamma\), in which the sum has the unique lowest term of valuation \(\alpha=-2\gamma\), so \(d\) is even and the root valuations are exactly \((-d,d/2,d/2)\). Thus every prime with odd denominator depth of \(s\) contributes its full \(d\)-th power to \(\gcd(\operatorname{den}(U_+),\operatorname{den}(U_-))^2\). Even depths can escape this particular abscissa bound only through the specified repeated valuation pattern.

The normalized cubes of either chord have signs \((-,+,-)\). In some order write them \((-a,-b,c)\), with \(a,b,c>0\). Then \(abc=1\), \(c=s+a+b\), and \(U=c(a+b)-ab\). Putting \(W_0=c(a+b)\) gives \(W_0^2\ge4c\). Since \(c>s>3\), we have \(W_0>2\) and \(ab<1\). Therefore \(U>W_0/2>0\) and
\[
                         s < \min(U_+^2,U_-^2).
\]
A bound on the common denominator budget and on the smaller real abscissa gives an effective parameter menu. If the denominator of the selected smaller abscissa is also bounded, there is an effective menu of whole marked points from the curve equation. The genus-19 and genus-82 reductions then give qualitative finiteness. Outside ties no unconditional bound for these quantities or exclusion of integral \(s\) follows. [Marked point finiteness](WholeSquareDiscriminantPair.md#finiteness-for-either-tie-and-for-a-marked-group-relation)

## The gcd of the chord denominators at fixed parameter

For a fixed \(s\), finite prime support for the gcd of \(\operatorname{den}(U_+)\) and \(\operatorname{den}(U_-)\) already suffices. At good primes \(\ell>3\) with \(s\) integral, the common product class is nontrivial at \(\ell\) only if both \(D_A,D_B\) have positive formal group depth. Both then reduce to the identity, so their sum and difference do as well. These two global marks are affine, and reduction to the identity gives a pole in each marked abscissa. Thus the primes of the product class are contained in the support of the gcd, together with the bad primes and the denominator primes of \(s\). The latter form a fixed finite set at fixed \(s\). The finite menu of product classes gives genus-ten finiteness on both parities, then genus-82 finiteness of the full grids.

This also works for a finite menu of \(s\). For example, a bound on the smaller real chord abscissa and a bound on \(\gcd(L_+,L_-)\) give an effective menu of \(s\) by the two inequalities above. The same gcd bound gives finite support for the shared abscissa poles. Thus in this criterion the private denominator primes of each chord may be unrestricted even as \(s\) varies.

## A finite prime support criterion when \(s\) can vary

Let \(\mathcal S\) be a fixed finite set of rational primes. Off both ties, it suffices that the reduced denominators of \(s,U_+,U_-\) be supported on \(\mathcal S\). The exponents in those denominators can vary without a bound. In particular a finite prime support for the single common multiple \(\operatorname{lcm}(L_+,L_-)\) suffices, by enlarging \(\mathcal S\) to include 2. For integral \(s\), the criterion only needs the primes in the denominators of the two abscissae, and the integral-tie exclusion covers the family.

Indeed, the normalized cubed triple of either chord consists of the three rational roots of the monic polynomial \(T^3-sT^2-U_\pm T-1\). Away from \(\mathcal S\) these roots are integral and have product one, hence all six normalized cubed scores are \(\mathcal S\)-units. No value can occur in both triples off the ties. A shared root would give the same other pair sum and product, hence the same abscissa. Then \(D_A+D_B=\pm(D_A-D_B)\) would force one original discriminant point to have order two, which is exactly a tie.

Subtract the two triple sums and partition the six nonzero terms into minimal vanishing blocks. By the \(S\)-unit theorem each block has finitely many ratio tuples after division by one of its terms. The two prescribed products fix the remaining block scales as follows.

- One block leaves a single common scale, determined by the product of either triple.
- For two blocks, take one with size \(k=2\) or \(3\). If it contains \(r\) terms from the first triple, the determinant of their two product equations in the block scales is \(3(2r-k)\). It is nonzero for \(k=3\). For \(k=2\), the vanishing case \(r=1\) pairs equal values across the two triples and is excluded.
- Three blocks would each have size two. Since each triple has odd size, a cross-parity block would occur, again pairing equal values.

Thus there are finitely many chord profiles and hence finitely many possible normalized affine marks. The genus-19 and genus-82 reductions give finitely many primitive grids. This is a qualitative application of the \(S\)-unit theorem. A support bound on \(\gcd(L_+,L_-)\) alone only supplies the condition on \(s\). The private primes of the two abscissa denominators remain to be controlled. [The \(S\)-unit theorem](https://doi.org/10.4007/annals.2002.155.807) · [Marked-point reduction](WholeSquareDiscriminantPair.md#finiteness-for-either-tie-and-for-a-marked-group-relation)

Lean checks the full exclusion of either integral tie, the elementary rational-point descent, the two-nonunit prime case, both physical chord inequalities, and the rational-root support calculation. The geometric comparison of chord marks and the applications of reduction, the \(S\)-unit theorem and Faltings are written arguments. [Lean exclusion](../lean/WholeSquareIntegralSum.lean) · [Lean prime and chord bounds](../lean/WholeSquareIntegralSumBalance.lean) · [Pinned kernel audit](../evidence/WholeSquareIntegralSum.kernel.log)
