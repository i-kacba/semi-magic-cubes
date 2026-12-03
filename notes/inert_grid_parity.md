# Inert-prime parity on unrestricted cube grids

Let \(g\) be a sorted grid of nine distinct positive integer roots whose cubes are additive. Write \(V_r\) for a vertical cube gap, \(H_q\) for a horizontal cube gap, and \(P_{rq}\) for the product of the four root differences on their rectangle. The pair indices \(0,1,2\) denote \(01,02,12\). Put \(\Delta=\prod_r V_r\prod_q H_q\). The results below allow arbitrary fourth-power classes for all nine products. [Grid definitions](../lean/ResearchClaims.lean) · [Six gaps](../lean/SixGapProduct.lean) · [Kernel proofs](../lean/InertGridParity.lean)

## Parity and exact masks

For every prime \(p\equiv2\pmod3\), including 2, each \(v_p(P_{rq})\) is even and

\[
\#\{(r,q)\mid v_p(P_{rq})\equiv2\pmod4\}\equiv v_p(\Delta)\pmod2.
\]

Indeed \(y^3-x^3=(y-x)(y^2+xy+x^2)\), and the quadratic factor has even valuation at an inert prime. Every root edge therefore has the valuation parity of its axial cube gap. In the sum of the nine face valuations each of the eighteen edges appears exactly twice. After dividing by two, summing the edge parities counts each of the six axial cube gaps three times. For \(p>3\), every face counted on the left has fourth-power class outside those supported on 2 and 3. The parity is specific to \(p\). Faces detected at different primes can overlap. [Parity and support implications](../lean/InertGridParity.lean)

If every root on a face is a unit at \(p\), then

\[
v_p(P_{rq})=2\bigl(v_p(V_r)+v_p(H_q)\bigr).
\]

One unit endpoint on each of its four edges suffices, since the quadratic factor then has valuation zero. The same formula holds whenever \(v_p(V_r),v_p(H_q)<3\), because two endpoints divisible by \(p\) would force their cube gap to be divisible by \(p^3\). Thus a grid of units has an XOR mask. A face has valuation 2 modulo 4 precisely when its two gap parities differ. If \(v_p(\Delta)=1\), all six gaps have valuation at most one. The three faces on the unique axial pair of valuation one have valuation 2, and all six other faces have valuation zero, regardless of the residues of the individual roots. [Exact face and stripe theorems](../lean/InertGridParity.lean)

For the eight-cube control, the gap valuations in pair order \(01,02,12\) are given below.

| Prime | Vertical gaps | Horizontal gaps |
| --- | --- | --- |
| 11 | \(0,0,0\) | \(0,0,1\) |
| 29 | \(0,0,1\) | \(0,0,0\) |

Any complete grid with these valuation profiles must have at least five distinct faces outside 2,3-support. They include the entire stripe on column pair \(12\) at 11 and the entire stripe on row pair \(12\) at 29. Both primes detect the face where the stripes meet. This conclusion applies to other gaps with the same valuations and uses only the five boundary entries of the control. [Control profiles and five faces](../lean/InertGridParity.lean) · [Eight-cube data](../lean/ResearchClaims.lean)

## A forbidden family of axial gaps

The first horizontal cube gap of the eight-cube control is

\[
D=21{,}302{,}334{,}250{,}076{,}367
 =3^3\,61^3\,421\,907\,9103.
\]

Its only representations \(y^3-x^3=D\) with \(0<x<y\) integers are \((118218,284199)\) and \((264252,341295)\). To check completeness, put \(h=y-x\). Then \(h\mid D\), \(h^3<D\), and \(3(4D/h-h^2)=[3(2x+h)]^2\). The kernel checks that every divisor of \(D\) is a subproduct of the displayed prime multiset. It evaluates the square test on this finite list and recovers the two starts. Consequently no full grid can have even this single gap on either axis, with the other five gaps and the starting cube free. [Divisor identity](../lean/AxialGapSearch.lean) · [Complete two-pair certificate](../lean/InertGridParity.lean)

More generally, take a positive integer \(d\), a prime \(p\equiv2\pmod3\) with \(d\le p^6\), and any \(k\ge0\). Every positive integral pair representing \(dp^{3k}\) is \(p^k\) times a pair representing \(d\). For \(k>0\), if either endpoint were a unit then \(v_p(y-x)=v_p(dp^{3k})\), hence \(y-x\ge p^{3k}\). Positivity gives \((y-x)^3<y^3-x^3\), whereas \(dp^{3k}\le p^{9k}\). Thus both endpoints are divisible by \(p\), and division gives the induction step. Scaling the two roots recovers the converse. [Scaling and three-start equivalence](../lean/InertGridParity.lean)

In particular, \(Dp^{3k}\) is forbidden on either axis for every prime \(p\equiv2\pmod3\) with \(p^6\ge D\), including \(p=557\). These exclusions hold for arbitrary positive integral root heights. The existence of an unrestricted full grid at other gaps remains open. [Unrestricted family exclusion](../lean/InertGridParity.lean)
