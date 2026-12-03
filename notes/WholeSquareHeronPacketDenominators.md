# Denominators of a Heron packet and its projective height

In a primitive physical grid write \(D=d u^6\), \(d=\delta m^2\) with \(\delta\) signed squarefree, and \(Z\) for the largest root. For one retained pair of rows or columns, let \(C\) be the gcd of its three paired root products. Denote the positive primitive triple by \((a,b,c)\), its maximum by \(H\), its product by \(B=abc\), and set \(t=u/C\). The three ordinary marks have abscissae \(4ab/t^2,\ 4ac/t^2,\ 4bc/t^2\). Let \(L\) and \(N\) be the lcms of the square roots of their abscissa denominators before and after the forward 3-isogeny. Here each packet has three **individual rectangle images**. None of these definitions refers to the single transversal point associated with their sum. [Packet indexing](WholeSquareHeronTransversalIsogeny.md#physical-indexing) · [Global scale and forward isogeny](WholeSquareHeronSubpowerScale.md)

For each of the six packets the identities and upper height bound are
\[
  L=\frac{t}{\gcd(t,2)},\qquad
  N=\operatorname{lcm}\left(L,\frac{B}{\gcd(B,2mt^2)}\right),\qquad
  \frac NL=\frac{B}{\gcd(B,2mt^2L)},\qquad
  H\le4\,|d|^{1/4}L\sqrt N.
\]
Thus the full denominator data control \(H\) polynomially. A common upper bound for the joint lcm alone uses \(L\le N\) and gives \(H\le4|d|^{1/4}N^{3/2}\). The finer estimate retains a different exponent on the ordinary and extra depths. [Lean](../lean/WholeSquareHeronPacketDenominators.lean) · [Pinned audit](../evidence/WholeSquareHeronPacketDenominators.kernel.log)

## Exact primewise comparison

Homogeneity of the signed Heron form gives \(C^6F(a,b,c)=d u^6\), so sixth-freeness gives \(C\mid u\) and \(F(a,b,c)=d t^6\). At a prime \(p\), write \(v=v_p\), \(\tau=v(t)\), \(s=v(2)\), \(q=v(m)\), and let \(A_1,A_2,A_3\) be the valuations of \(a,b,c\). Their minimum is zero. If \(\tau>0\), two of them are zero. Indeed \(F=0\bmod p\) and a triple with just one unit has Heron value the sixth power of that unit modulo \(p\). Consequently the smallest ordinary abscissa valuation is \(2s-2\tau\) when \(\tau>0\). When \(\tau=0\) all three ordinary abscissae are integral. This gives \(v(L)=(\tau-s)_+\).

For a source abscissa \(x\) of valuation \(\alpha\), put \(e=v(64d)=6s+v(d)\). Write \(\ell=\frac12(-\alpha)_+\) for its square-root denominator depth. Under \(x'=x+64d/x^2\), the depth becomes
\[
 b'=\max\bigl(\ell,\alpha-\lfloor e/2\rfloor\bigr).
\]
When \(\alpha<0\), the first term of \(x'\) has the unique smaller valuation. When \(2\alpha>e\), the second term has the unique smaller valuation \(e-2\alpha\). Negative valuations on the integral target Mordell equation are even, so \(e\) is even in that case. In the remaining regime both terms are integral. This last case includes \(x'=0\). Taking the maximum over the three marks uses \(\max_{i<j}(A_i+A_j)=v(B)\), so
\[
 v(N)=\max\bigl(v(L),\,v(B)-2\tau-s-q\bigr).
\]
The three displayed integer identities follow. If \(W=C^3B\) is the raw product of the six roots in the retained lines, the last also reads
\[
 \frac NL=\frac{W}{\gcd(W,(2/\gcd(t,2))\,m u^3)}.
\]
Across the three packets on either axis the three \(W\)'s multiply to the square of the product of all nine roots. [Source coordinate and denominator conventions](WholeSquareHeronSubpowerScale.md#local-recovery-under-the-forward-isogeny) · [Primewise and integer transfers](../lean/WholeSquareHeronPacketDenominators.lean)

**Splitting controls the additional depth.** If the depth increases, then \(2\alpha>e\), and the source equation \(y^2=x^3+16d\) first gives \(v(y^2)=v(16d)\). At odd \(p\), the ratio \(16d/y^2=1-x^3/y^2\) is \(1\bmod p\). At \(p=2\),
\(v(x^3/y^2)=3\alpha-v(16d)>2+\alpha\ge3\), so the ratio is \(1\bmod 8\). The unit-square criterion in \(\mathbb Q_p\) therefore implies that \(d\) is a square in \(\mathbb Q_p\). At every nonsplit prime \(v(N)=v(L)\), including bad primes and \(2\). At a split prime the exact increase is \((v(B)-2\tau-s-q-v(L))_+\). This is splitting for the rational 3-isogeny kernel, which is governed by \(d\); the calculation has no restriction on the splitting of the dual kernel or on \(p\bmod3\).

## Height with a bound on two parallel packets

Order \(a\le b\le H=c\). If \(2b\le H\), then
\[
 F(a,b,H)=H^6-2H^3(a^3+b^3)+(a^3-b^3)^2\ge H^6/2 .
\]
Thus \(H\le 2^{1/6}|d|^{1/6}t\). If \(2b>H\), then \(H^2\le2B\), and \(B\mid2mt^2N\) by the lcm formula. In this case \(H\le2\sqrt m\,t\sqrt N\). Use \(t\le2L\), \(m\le |d|^{1/2}\), and \(N\ge1\) for the stated upper bound.

For any two parallel packets with ordinary and forward lcms \(L_i,N_i\), the pinned \(Z^3<12(H_1H_2)^6\) therefore gives
\[
 Z< 587\,|d|\,(L_1L_2)^2 N_1N_2 .
\]
In particular a bound \((L_1L_2)^2N_1N_2\le K|d|^A Z^{1-\eta}\) for some parallel pair on every grid, with \(K>0,A\ge0,\eta>0\), would give \(Z^{\eta-(A+1)\epsilon}<587K\) on \(|d|\le Z^\epsilon\) when \(\eta>(A+1)\epsilon\). A sufficient separate cap \(N_i\le K|d|^A Z^\theta\) on each of the two packets gives \(Z^{1-6\theta-(6A+1)\epsilon}<587K^6\) when the exponent is positive. These implications concern both signs and every rank. [Pinned parallel-pair inequality](../lean/WholeSquareHeronTwoLineHeight.lean)

## What the divisibilities allow

A local denominator exponent can appear in all six packets with zero product-content charge. Use the semi-magic value table
\[
 M(e)=
 \begin{pmatrix}
  1+e&4-e&4\\
  4-e&1+e&4\\
  4&4&1
 \end{pmatrix}.
\]
It has raw \(D=64e(e-3)\). Over \(\mathbb Q_p\) for \(p\ne2,3\), Hensel at \(e=0\) sets \(D=d p^{6k}\) for any unit \(d\) and \(k>0\). If \(4\) is a cube modulo \(p\), all nine values have unit cube roots. For distinct values one can add \(p^{6k+1}\) times the usual nine-distinct integer magic table with rows \((8,1,6),(3,5,7),(4,9,2)\) before solving for \(e\). Hensel still gives \(v(e)=6k\). Within each group with the same affine expression in \(e\), distinctness follows from the added entries. Groups with different expressions differ modulo \(p\) or at depth \(6k\). The all-unit conclusions hold at \(p=11\), where cubing on units modulo \(p\) is bijective, and at \(31\), where \(4\) is a cube since \(4^5=1\bmod31\). Setting \(d=1\) or \(d=-1\) exhibits a split or nonsplit isogeny kernel, respectively, at either prime. In this local model \(u=p^k\), each \(C\) is a unit, and every individual mark and every packet have ordinary and forward depth \(k\).

The permutation family at \(11\) from the earlier work has the same \(v(N)=k\) in each of the six packets, with \(v(C)=k\) in **all six**. Each packet has raw product valuations \((k,k,2k)\). Its three ordinary depths vanish and its forward depths are \((0,k,k)\). The all-unit and permutation profiles work at the same prime, same \(k\), and same fixed \(d=1\), or \(d=-10\) for a negative class. Thus the six packet forward lcms alone cannot distinguish zero content charges from six full charges even at a fixed split prime and twist. The individual ordinary depths retain the distinction. These are local lifts of all nine roots. [Permutation family and sign conversion \(D=-J\)](WholeSquareUnitaryScale.md#local-obstructions-at-fixed-twist) · [All-unit polynomial in Lean](../lean/WholeSquareHeronPacketDenominators.lean)

There is also a global numerical relaxation showing why the exact denominator formulas and scale divisibilities alone do not ensure small forward lcms. Fix \(d=1\) or \(-1\), \(u=1\), and choose \(M_0\) divisible by \(2\) and every \(j^2-i^2\) for \(1\le i<j\le9\). Lay out the nine positive integers \(g_i=1+(M_0 i n)^2\), \(n\ge1\), in the array. They are pairwise coprime: a common prime divides \(j^2 g_i-i^2 g_j=j^2-i^2\), hence \(M_0\), which contradicts \(g_i\equiv1\). Every prime divisor is odd and \(-1\) is a square modulo it. For every packet \(C=L=1\), \(B=W\) is odd, and \(N=B\). The actual forward rational abscissae \(4P+64d/(4P)^2\) have exactly these denominator readings for each rectangle because \(P\) is odd and the numerator at any odd prime of \(P\) is a unit. The scale divisibilities, splitting restriction and raw product size inequalities hold for large \(n\), but every \(H\asymp Z^2\) and every \(N\asymp Z^6\). The relaxation drops the simultaneous common-sum and common Heron equations. The local point families above obey those equations at their specified prime, so combining them with the numerical relaxation would still require an argument across places on one rational grid.

Lean checks the exact single-mark depth with the ordinary square-denominator identities supplied, the residue-field obstruction, packet maxima, factorization-to-lcm transfers, all-unit discriminant, and the two height inequalities. The local square-root criterion and the applications of Hensel are written. Reducing the two parallel denominator budgets requires a further simultaneous estimate on the physical locus. [Lean](../lean/WholeSquareHeronPacketDenominators.lean) · [Pinned audit](../evidence/WholeSquareHeronPacketDenominators.kernel.log)
