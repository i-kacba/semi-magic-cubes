# Cross sums of the six Heron pencil ordinates

Permuting the existing nine cofactor cards preserves their joint remainder. In the notation of the card calculation, \(R_{ij}=E_{\rm card} U_{ij}\), with \(\gcd_{ij}U_{ij}=1\), and the complementary lcm gives \(M=\Delta\gcd(\Delta,DKIBP)\). In the after-inert ledger the retained projection of \(\Delta\) uses the same six gaps, the same eligible sets and \(|DK|\). Thus a second choice of card supplies the same cancellation. Here \(D=\det g\) and \(K\) is the ordinary mixed-difference determinant. [Nine cards and their lcm](WholeSquareFaceNormChartMinimum.md) · [Literal after-inert quotient](../lean/WholeSquareUncreditedGap.lean) · [Paid determinant floor](WholeSquareDeterminantPaid.md)

Write \(g_{ij}^3=P_i-Q_j\). As in the pencil, let \(S=\sum P_i-\sum Q_j\) and \(e_2=\sigma_2(P)-\sigma_2(Q)\). The full grid has \(S=g_{00}^3+g_{11}^3+g_{22}^3>0\). The six points on the short Mordell model have abscissae \(4S r_i,4S c_j\), where \(r_i=\prod_j g_{ij}\), \(c_j=\prod_i g_{ij}\), and ordinates \(Y(t)=4S(2St-e_2)\). The nine cross differences have primitive gcd \(8S^2\). The cross sums can also be expressed using products of actual roots. [Pencil model and primitive gcd](WholeSquareHeronPencil.md)

## Eliminating the shared root

At a center \((i,j)\), set \(u_{ij}=\prod_{\ell\ne j}g_{i\ell}\) and \(v_{ij}=\prod_{k\ne i}g_{kj}\). Subtract the curve equations at \(P_i,Q_j\). The left side is \((Y(P_i)-Y(Q_j))(Y(P_i)+Y(Q_j))\) and the right side is \((4S)^3(g_{ij}^3u_{ij}^3-g_{ij}^3v_{ij}^3)\). After cancellation,
\[
H_{ij}=u_{ij}^3-v_{ij}^3
=(u_{ij}-v_{ij})(u_{ij}^2+u_{ij}v_{ij}+v_{ij}^2)
=\frac{Y(P_i)+Y(Q_j)}{8S}
=S(P_i+Q_j)-e_2.
\]
There is a polynomial proof without any nonvanishing hypothesis. Expand the two products of the cube values outside the shared cell. This proof works in every commutative ring, including residue rings at primes dividing \(6S\) or any root. [Polynomial proofs](../lean/WholeSquareRarityHeronCofactor.lean)

Form \(H\) from the nine **actual roots**. Its crossed differences and determinant obey
\[
H_{ij}-H_{i\ell}-H_{kj}+H_{k\ell}=0,\qquad \det H=0.
\]
The crossed differences compare centers on both axes. The two line products used at each center omit that center. Computing only the affine ordinate formulas from a prescribed additive value array enforces these equations automatically. Their use here is the equality of those formulas with the complementary products of the given roots.

For a signed minor with endpoints \(i<k,\ j<\ell\), put \(M_{ik,j\ell}=H_{ij}H_{k\ell}-H_{i\ell}H_{kj}\). The exact formula is
\[
M_{ik,j\ell}=S^2(P_k-P_i)(Q_j-Q_\ell).
\]
In particular every such minor is positive on a sorted grid, so \(H\) has rank two over \(\mathbb Q\). Pairing the three row gaps bijectively with the three column gaps and multiplying the corresponding minors always gives \(S^6\Delta\). Let \(B_H=M_{01,01} M_{02,02} M_{12,12}/S^6\). For any eligible set \(F\) the literal after-inert cofactor therefore satisfies
\[
v_p(E)=
\begin{cases}
[v_p(B_H)-v_p(DK)]_+,& p\notin F,\quad p\not\equiv2\pmod3,\\
0,&\text{otherwise.}
\end{cases}
\]
The division in \(B_H\) is exact before taking valuations, including at \(p=3\). Since \(B_H=\Delta\), the transferred ledger spends the same determinant overlap. Its magnitude alone gives the old gap budget. [Normalized product and cofactor depths](../lean/WholeSquareRarityHeronCofactor.lean)

## Exact comparison across centers at a defective corner

For an arbitrary value table \(x\), compute \(H\) by subtracting the product of the other two column values from the product of the other two row values. Consider the one-hole comparison on the array
\[
x=\begin{pmatrix}
a&a+b&a+c\\
a+d&a+d+b&a+d+c\\
a+e&a+e+b&a+e+c+t
\end{pmatrix}.
\]
Putting \(R_{ij}=H_{ij}-H_{i2}-H_{2j}+H_{22}\) for \(i,j<2\), direct expansion gives
\[
(R_{ij})=
t\begin{pmatrix}
d+c-e-b & d+c-e\\
c-e-b & c-e
\end{pmatrix}.
\]
The four entries have precisely the common divisors of \(t(c-e),tb,td\). Their gcd is \(|t|\gcd(b,d,c-e)\), so divisibility by any prime power is determined by this product. In particular the crossed equations recover the genuine ninth closure \(t=0\) whenever \(b\ne 0\) over the integers.

There is also a single degree-18 equation in the roots. With \(s=3a+b+c+d+e\), \(h=(a+b)(a+c)-(a+d)(a+e)\) and \(w=d+c-e-b\), its exact defect is
\[
\det H=bdt\left(s^2(w+c-e)+(h+sw)t\right).
\]
The quadratic factorization describes the possible extra cancellation in this single determinant test. The four crossed equations remove that ambiguity. [Corner divisors and determinant defect](../lean/WholeSquareRarityHeronCofactor.lean)

## The existing cofactor control fails the simultaneous equation

Use the eight root polynomials of the existing ellipse and the same ninth filler \(200000n^2\) used to measure \(D,K\) in the \(E\gg Z^{12}\) comparison. Lean checks the eight entries against the existing additive value chart. On its progression \(n\equiv-1\pmod{31}\), the matrix evaluated on the cubes of the actual integer entries is
\[
H\equiv
\begin{pmatrix}
29&4&1\\
25&0&6\\
15&23&29
\end{pmatrix}
\pmod{31},\qquad \det H\equiv16\pmod{31}.
\]
This is a fixed polynomial congruence for the entire progression. It applies to every further progression refinement used in the cofactor control. The determinant gives a simultaneous equation on full grids that the relaxed control fails. The crossed equations show exactly how it uses ninth-cell closure. A saving in the normalized minors or their overlap with \(DK\), and hence a uniform bound \(E\le CZ^3\), remains open. [Earlier cofactor control](WholeSquareRarityCofactorBudget.md) · [Exact congruence and full-grid equations](../lean/WholeSquareRarityHeronCofactor.lean) · [Pinned audit](../evidence/WholeSquareRarityHeronCofactor.kernel.log)
