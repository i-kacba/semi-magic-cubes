# The sixth-power scale on the common Heron Mordell model

Work in the original row and column order of a positive primitive integral cube grid. Let \(P_{rc}\) be the four-root products, \(t_{rc}\) the signed trace terms, and \(J\ne0\) the common Heron discriminant. For \(J=j u^6\) with \(u\in\mathbf Z_{>0}\), the nine reduced marks on the fixed model \(E_j:y^2=x^3-16j\) are
\[
    x_{rc}=\frac{4P_{rc}}{u^2},\qquad y_{rc}=\frac{4t_{rc}}{u^3}.
\]
The assertions below are valid for either sign of nonzero \(j\). To select a sextic twist class uniquely one takes \(j\) free of sixth powers. The formulas also work for any displayed integral factorization. [Original Heron identity](../lean/WholeSquareUnitaryCubes.lean) · [Mordell descent and exact-\(J\) fibres](WholeSquareUnitaryMordellLedger.md)

## The nine reduced denominators and their contents

For each rectangle there is an integer \(b_{rc}\mid u\) such that
\[
 \operatorname{den}(x_{rc})=b_{rc}^2
       =\frac{u^2}{\gcd(u^2,4P_{rc})},\qquad
 \operatorname{den}(y_{rc})=b_{rc}^3
       =\frac{u^3}{\gcd(u^3,4t_{rc})}.
\]
Use positive gcd, also when the ordinate is zero. The powers match because the integral constant in \(y^2=x^3-16j\) does not affect the denominator of \(x^3\), giving \(\operatorname{den}(y)^2=\operatorname{den}(x)^3\). This handles primes of bad reduction and the factor four without an exception in the formula. For a prime \(p\) write \(k=\nu_p(u)\). Then
\[
 \nu_p(b_{rc})=\tfrac12\bigl(2k-\nu_p(4P_{rc})\bigr)_+
              =\tfrac13\bigl(3k-\nu_p(4t_{rc})\bigr)_+.
\]
Write \(D=\operatorname{lcm}_{r,c}b_{rc}\). The joint abscissa and ordinate denominators are \(D^2,D^3\), and the corresponding gcds are \((\gcd b_{rc})^2,(\gcd b_{rc})^3\). The exponent of \(D\) uses the **minimum** of the nine corner-product valuations in the displayed formula, and that of \(\gcd b_{rc}\) uses their maximum. Equivalently, with \(C_P=\gcd_{r,c}P_{rc}\), \(C_t=\gcd_{r,c}|t_{rc}|\), the invisible common scale \(g=u/D\) is the largest divisor \(m\mid u\) with \(m^2\mid 4C_P\), or equivalently with \(m^3\mid 4C_t\). Indeed \(m^2\mid 4C_P\) is equivalent to clearing all \(x\) by \((u/m)^2\), and the analogous assertion for \(y\) has the same condition \(D\mid u/m\). [Lean denominator and lcm formulas](../lean/WholeSquareUnitaryScale.lean)

There is an exact restriction on where cancellation can occur. For an odd prime dividing \(u\), if any rectangle has four unit roots then \(D\) retains the full \(p^k\). At two it retains at least \(2^{k-1}\) in this case. Suppose \(p\mid J\) and there is no all-unit rectangle. In the cube-value table modulo \(p\), any two rows share at most one nonzero column. Exactly one shared column makes their Heron expression the negative square of a nonzero product, contradicting \(J=0\) in the residue field. Thus the three row supports are disjoint. Primitivity gives a nonzero entry. Its column then gives \(S\ne0\) in the residue field, since that column has exactly one nonzero entry. Each row has a nonzero entry by the row sum condition. The three disjoint supports must consequently be singletons in different columns, all with the common value \(S\). In particular all \(p\mid\gcd(u,S)\) are detected, with at most the indicated loss at two. Any other cancellation at an odd prime requires reduction to a scalar multiple of a permutation matrix. This criterion applies simultaneously to every prime of \(u\).

For each permutation \(\sigma\), let \(G_\sigma=\gcd_{c\ne\sigma(r)} a_{rc}\) be the gcd of its six complementary roots and put \(G=\prod_\sigma G_\sigma\). A prime dividing \(G_\sigma\) gives precisely that permutation in reduction, by the common sums and primitivity. Thus the six \(G_\sigma\) have disjoint prime supports. The cancellation formula is
\[
                  \frac{u}{D}=\gcd(u,2G).
\]
At a prime of \(G_\sigma\), permute to the diagonal and let \(\delta\) be the minimum valuation of the six off-diagonal roots. Every relevant two-row column cube product has valuation at least \(3\delta\), so \(\nu_p(J)\ge6\delta\). For sixth-power-free \(j\) this gives \(\delta\le k\) and hence \(G\mid u\). Set \(m=\nu_p(u/D)\) and \(c=\nu_p(2)\). Each rectangle contains at least two off-diagonal roots, hence \(m\ge\min(k,\delta+c)\). If \(m>\delta+c\), select a root of valuation \(\delta\) and its opposite off-diagonal root. Their rectangle has two unit diagonal roots. Its product valuation is at least \(2(m-c)>2\delta\), so the opposite root has valuation strictly greater than \(\delta\). In the triangle of the two chosen rows, the third column product contains two off-diagonal roots and has valuation at least \(6\delta>3\delta\). Thus exactly one column product has valuation \(3\delta\), and the Heron expression has valuation exactly \(6\delta\). This contradicts \(\nu_p(J)\ge6k\). Hence \(m=\min(k,\delta+c)\). At a prime outside \(G\) dividing \(u\) there is an all-unit rectangle by the residue-field criterion, giving \(m=\min(k,c)\) as required. [Residue-field and Heron valuation transfer](../lean/WholeSquareUnitaryScaleLocal.lean)

Since each prime of \(G\) occurs with its full exponent in at least six roots, \(G^6\mid\prod_{r,c}a_{rc}\) and \(u\le 2D\,Z^{3/2}\), where \(Z\) is the largest root. This controls the portion lost in the ordinary marked denominators in terms of actual root contents. An absolute bound on the visible \(D\) is still missing.

## The inverse of the full abscissa matrix

Index \(x\) and \(P\) now by **omitted** row and column. Define
\[
 B_{rc}=\frac{x_{rc}^4\prod_{i,j}x_{ij}}
              {4(\prod_jx_{rj})^2(\prod_ix_{ic})^2}
       =\frac{x_{rc}\prod_{i\ne r,\,j\ne c}x_{ij}}
              {4(\prod_{j\ne c}x_{rj})(\prod_{i\ne r}x_{ic})}.
\]
The product incidence identity gives \(B_{rc}=a_{rc}^4/u^2\) for the actual root \(a_{rc}\). Primitivity gives \(\min_{r,c}\nu_p(a_{rc})=0\) at each prime, so
\[
         \operatorname{lcm}_{r,c}\operatorname{den}(B_{rc})=u^2 .
\]
This measures the denominator of the inverse matrix with its divisions by the original abscissae, including their reduced numerators. More explicitly, \(4\nu_p(a_{rc})=2k+\nu_p(B_{rc})\), so the most negative signed valuation in the inverse table recovers the full scale. If \(x_i=n_i/b_i^2\) in lowest terms, \(u^2\mid4\prod_i n_i b_i^2\), by taking a common denominator of all nine inverse monomials. This bound depends on the numerators as well as the ordinary denominators. [Lean inverse and primitive lcm](../lean/WholeSquareUnitaryScale.lean)

For a candidate positive abscissa matrix compute the \(B\)'s and their joint denominator \(L\). The integer test requires \(L=u^2\) a square and every \(L B_{rc}\) a positive fourth power. Multiplying \(B_{rc}\) over the four cells of any rectangle gives the fourth power of \(x/4\) for that rectangle, by the incidence exponents. Thus the recovered roots give exactly the input reduced abscissae. Check primitivity, distinctness, the original sums, and \(4t_{rc}=u^3y_{rc}\) on the proposed marks. These checks enforce \(J=ju^6\) and give a full inverse on the physical locus. Minimality of \(L\) excludes a common prime of the roots that divides \(L\). If \(j\) is sixth-power-free, \(J=ju^6\) excludes a common prime outside \(L\) because such a prime would divide \(J\) to order at least twelve. The Lean injectivity statement on primitive positive grids follows from the forward inverse and its lcm identity.

## Local obstructions at fixed twist

**All scale can disappear from the ordinary denominators.** For any \(k\ge1\) take \(u=11^k\), \(e=u^3\), and work in \(\mathbf Z_{11}\). The following table has every sum equal to one:
\[
 M(e,c)=
 \begin{pmatrix}
 1-5e&e&4e\\
 ec&1-e(c+7)&7e\\
 e(5-c)&e(c+6)&1-11e
 \end{pmatrix}.
\]
The Heron expression divided by \(e^2\) reduces to \(-(c-1)^2\) modulo eleven. For any prescribed \(j\equiv-1\bmod11\), Hensel at \(c=2\) sets this quotient equal to \(j\), with derivative \(-2\bmod11\). In particular \(j=-1\) and \(j=10\) are fixed sixth-power-free twists of opposite signs. The diagonal roots are units and the six other cube values are \(u^3\) times units, each a cube in \(\mathbf Z_{11}\). All nine values are distinct. Off-diagonal coefficients have six distinct nonzero residues, and the three diagonal corrections divided by \(e\) have distinct residues \(5,9,0\). Every rectangle has at least two off-diagonal factors among its roots, so \(u^2\mid P_{rc}\) in \(\mathbf Z_{11}\). Each two-row column product contains an off-diagonal cell, so \(u^3\mid t_{rc}\). Thus the nine reduced marks are integral at eleven for all \(k\), and the root table has a unit entry. This family is local. [Exact local cubic lifts, distinctness and divisibility in Lean](../lean/WholeSquareUnitaryScaleLocal.lean)

**No finite support for \(D\) follows from separate local consistency.** Start at
\[
 \begin{pmatrix}10201&4&2116\\1444&3481&7396\\676&8836&2809\end{pmatrix}.
\]
These are the squares of the entries of the orthogonal-row matrix with rows \((-101,2,46)\), \((38,-59,86)\), \((26,94,53)\) and squared row norms \(12321\). Vary \(m_{11}=d\) with the other three free chart entries fixed. The first Heron expression becomes
\[
 F(d)=16(10201\cdot1444)d-
       \bigl(10201\cdot1444-2116\cdot10877+2120d\bigr)^2 .
\]
It has a simple zero at \(3481\). Take any prime \(p\equiv2\bmod3\) outside the fixed finite set dividing a seed entry, a seed-entry difference, \(2\), or \(F'(3481)\). For any fixed nonzero integer \(j\) and every \(k\ge1\), Hensel solves \(F(d)=j p^{6k}\) with \(d\equiv3481\bmod p\). The nine values are distinct units modulo \(p\). Cubing is an automorphism on residue units and Hensel lifts all nine roots to units. Every \(P_{rc}\) is therefore a unit, and every reduced abscissa has valuation \(-2k\) at \(u=p^k\). The ordinary scale \(D\) has local exponent \(k\) at any such prime. The seed properties and the exact polynomial and derivative are in Lean. The local argument for all these primes uses the written Hensel step. These independent local tables give no simultaneous rational specialization. [Seed and discriminant polynomial](../lean/WholeSquareUnitaryScaleLocal.lean)

## Effective scope at fixed \(j\)

At fixed \(j\), an **effective finite prime support for \(D\)** would suffice, even with no a priori bound on the exponents. The nine marks would then be \(S\)-integral points on the single separable Mordell equation \(E_j\). Effective \(S\)-integral point bounds give a finite list for each mark, and the inverse recovers \(u\) and the original grid from each compatible tuple.

For a numerical cutoff from a bound on \(D\), write \(T_i=D^2x_i\) and let \(A\ge1\) be a bound on the positive integral abscissae of \(Y^2=X^3-16jD^6\). Homogeneity of the inverse gives \(B(x)=B(T)/D^2\). The denominator of each \(B(T)\) divides \(4\prod_iT_i\), so \(u^2\le4D^2 A^9\). Since \(Z\le\max P_i=u^2\max T_i/(4D^2)\), this gives \(Z\le A^{10}\). Take the maximum of the finitely many bounds for \(1\le D\) up to the supplied cutoff. A bound on \(u\) in turn bounds \(D\).

The local integral family explains why \(D\) alone cannot recover \(u\) by a divisibility identity. The local family with poles shows why a fixed twist and per-place primitivity do not imply an \(S\)-integral support bound. An arithmetic input connecting **different places of one simultaneous rational nine-root lift** is still needed. Effective control of the joint denominator support or effective height bounds for compatible tuples on \(E_j^9\) would cover all scales at that twist. [Effective superelliptic bounds, Theorem 2.1](https://arxiv.org/abs/1301.7168)

The original ledger's audit reruns the exact local source in the pinned verification machine slot and records matching checksums before and after the forced build. The new audits cover reduced coordinates, all ordinary denominator powers, inverse scale recovery, and the stated local certificates. The effective \(S\)-integral theorem and its application are written inputs. [Forced ledger audit](../evidence/WholeSquareUnitaryMordellLedger.kernel.log) · [Scale audit](../evidence/WholeSquareUnitaryScale.kernel.log) · [Local audit](../evidence/WholeSquareUnitaryScaleLocal.kernel.log)
