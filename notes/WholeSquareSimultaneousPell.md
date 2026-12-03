# Simultaneous Pell equations on both axes

On the first pair of columns put \(a_i=g_{i1}-g_{i0}>0\), \(u_i=g_{i1}+g_{i0}\) and \(H=g_{i1}^3-g_{i0}^3\). The steps strictly decrease. Use \(a=a_2,\ b=a_1,\ c=a_0\) and \(q=au_2\). The identity \(4H=3a_i u_i^2+a_i^3\) gives \(b\equiv c\equiv a\bmod3\). For \(r=b,c\), with \(u_r\) the corresponding midpoint sum, write
\[
 D_r=ar,\qquad N_r=\frac{a(r^3-a^3)}3,\qquad
 q^2-D_r u_r^2=N_r,\qquad
 (D_r u_r)^2-D_r q^2=-D_r N_r .
\]
Rows \(0,1\) give the two equations with the same \(q\). The other pair of strips, rows \(0,1\) read down columns, supplies two more equations by transposition. If \(r\le T\), the exact positive lower bound \(rD_r\le N_r\) follows from \(r-a\ge3\), while \(D_r\le T^2,\ N_r\le T^4,\ D_rN_r\le T^6\). The right-hand sides therefore grow even in the close-step range. These generalized equations have the standard nonzero norm constants and put the common variable on either side as needed. [Midpoint identities and coefficient bounds in Lean](../lean/WholeSquareSimultaneousPell.lean)

## Effective bounds and their ranges

Bugeaud's Theorem 1.2 applies to \(p^2-Dq^2=M,\ s^2-Eq^2=N\) with \(D,E,DE\) nonsquares and \(MN\ne0\). Its upper bound is \(\max(|M|,|N|,2)^{C\sqrt{DE}\log D\log E}\) with an absolute effective constant. In the case of three distinct square classes these hypotheses hold for the two equations with negative common term. The physical height satisfies \(Z<H\le q^2\), because \(u_2>a\ge1\). Hence for all three steps at most \(T\),
\[
 \log Z \le 48C T^2(\log T)^3 .
\]
In the shared-square case the earlier elementary bound \(Z^4<T^{21}\) applies. Thus the general bounded-three-step result here is effective and singly exponential in a much smaller function of \(T\) than the previous BEG specialization. [Bugeaud, Theorems 1.1 and 1.2](https://msp.org/moscow/2020/9-4/moscow-v9-n4-p02-p.pdf) · [Earlier square-pair cutoff](WholeSquareParallelNoSpan.md) · [Previous BEG bound](../lean/WholeSquareParallelExplicit.lean)

A finite menu of squarefree radicands gives a polynomial. Write \(D_b=d s^2,\ D_c=e t^2\) with \(d,e\) squarefree. Multiplying the first equation with negative common term by \(t^2\) and the second by \(s^2\) gives common variable \(stq\), with right-hand sides bounded by \(T^8\) because \(s,t\le T\). An integer \(E\ge C\sqrt{de}\log d\log e\) gives \(Z\le T^{16E}\). Thus the exponent is uniform for bounded \(d,e\), and the underlying approximation result relates the possible gain to the two quadratic regulators. The full-grid equations used here supply no finite menu of \(d,e\) on either axis. [External height input and polynomial transfer in Lean](../lean/WholeSquareSimultaneousPell.lean) · [Regulator dependence](https://doi.org/10.2140/moscow.2020.9.353)

There is a second polynomial regime with moving square classes. Put \(S=c-a\) and suppose \(a\ge1089S^{15}\). In Bennett's Theorem 3.2 use nodes \(0,b-a,c-a\) and \(N=a\). In the statement reproduced by Dujella as Lemma 15 the parameter \(\gamma\le S^3\), since the denominator in its formula is at least \(S\). The product of squared node differences is at most \(S^6\). The gate implies \(N>S^9\) and
\[
 (33NS^3)^4\le (N^2/S^6)^3 .
\]
Consequently the exponent \(\lambda\le7/4\), and the lower bound is
\[
 \max_{r=b,c}\left|\sqrt{r/a}-\frac{r u_r}{q}\right|
 >\frac{1}{130aS^3 q^{7/4}} .
\]
The norm equations give
\[
 q^2\left(\frac{r}{a}-\left(\frac{r u_r}{q}\right)^2\right)
   =\frac{r(r^3-a^3)}3\le T^4 .
\]
Both approximants are positive and \(\sqrt{r/a}\ge1\), so the same maximum is at most \(T^4/q^2\). Now \(130a S^3\le130T^4\), giving \(q<(130T^8)^4\) and
\[
 Z<130^8 T^{64}.
\]
As a numerical refinement in the written argument, one can first divide the three step sizes by their common gcd for the gate and for the approximation constant. The ratios and the physical approximation error calculation stay the same. Lean carries the raw gate as an explicit specialization of the external approximation theorem. [Bennett 1998, Theorem 3.2](https://doi.org/10.1515/crll.1998.049) · [Dujella, Lemma 15 with the explicit constants](https://web.math.pmf.unizg.hr/~duje/pdf/finit.pdf#page=25) · [Close-step transfer](../lean/WholeSquareSimultaneousPellClose.lean)

## Scope of the other Pell results

Rickert's estimate for \((\sqrt2,\sqrt3)\) gives exponent \(1.913\) and constant \(10^{-7}\) for all positive denominators. Bennett's 1996 Theorem 1.1 gives a binomial approximation theorem with a gate on the expansion parameter and an effective threshold \(q_0\) for the approximation denominator. To deduce a polynomial for varying fields via that theorem requires polynomial control of the threshold and a uniform saving in the exponent. The close-step result above uses the explicit all-denominator estimate of the 1998 work. The eight-root example below violates even \(a>S\) on both axes. [Rickert 1993](https://doi.org/10.1017/S0305004100076118) · [Bennett 1996, Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Binom.pdf)

Bennett's 1997 families and the two-solution theorem of Bennett, Cipu, Mignotte and Okazaki concern systems with right-hand sides \(1,1\). Fujita–Le II also uses a Diophantine triple \(\{1,b,c\}\) and assumes either \(c\ge\max(200b^4,2b^5)\) or a special prime-power form of \(b\). Hilgart–Ziegler's Theorems 1.2 and 1.3 concern the crossed unit-norm system \(x^2-a y^2=1,\ z^2-b x^2=1\) for fixed \(b\), with a uniqueness check for \(1\le b\le10000\). The physical right-hand sides above are strictly larger than one in magnitude. Dujella's Pellian systems for extensions of \(D(-1)\) triples also have prescribed units, initial orbits and coefficients. For instance his family with \(c=P_{2k}^2+1\) has \(\gamma\)-orbits tied to the known initial solutions of one Pell sequence. Applying these results would require the corresponding norm and orbit structure and a separate height bound for the allowed solutions. [Bennett 1997](https://personal.math.ubc.ca/~bennett/B-Pell-JNT.pdf) · [Bennett–Cipu–Mignotte–Okazaki 2006](https://personal.math.ubc.ca/~bennett/BeCiMiOk.pdf) · [Fujita–Le 2023](https://doi.org/10.4064/aa221005-1-3) · [Fujita–Le II 2024](https://doi.org/10.5486/pmd.2024.9828) · [Hilgart–Ziegler preprint](https://arxiv.org/abs/2406.06191) · [Journal DOI](https://doi.org/10.1016/j.jnt.2026.06.006) · [Dujella 1998, Theorem 1 and §2](https://web.math.pmf.unizg.hr/~duje/pdf/ost.pdf)

## Quadratic fields and the ninth cube

With distinct square classes the two fields \(\mathbb Q(\sqrt{ab})\) and \(\mathbb Q(\sqrt{ac})\) are distinct subfields of one biquadratic field. Every automorphism of that compositum preserves each quadratic subfield. The two positive norm elements \(\alpha_r=q+u_r\sqrt{D_r}\) have norm \(N_r>1\), and a Galois conjugation cannot take one to the other. The positive norm-one units of the two quadratic subfields are multiplicatively independent: an automorphism that inverts the first and fixes the second doubles the first exponent in any proposed relation. In the Pell recurrences one must still express each norm element as a seed times a power of its own unit.

The quotient \(\alpha_b/\alpha_c\) near the real identity also has a large conjugate. If \(q^2\ge2T^4\), then
\[
 \left|\frac{\alpha_b}{\alpha_c}-1\right|
 =\frac{|N_b-N_c|}
 {\alpha_c\big(\sqrt{q^2-N_b}+\sqrt{q^2-N_c}\big)}
 \le T^4/q^2 .
\]
The automorphism fixing \(\sqrt{ab}\) and flipping \(\sqrt{ac}\) sends this quotient to \(\alpha_b\alpha_c/N_c\ge q^2/N_c\). Its logarithmic Weil height is therefore at least \(\tfrac14\log Z-\log T\). Using the actual quotient as a new coefficient in a logarithm estimate retains height on the scale of \(Z\). This estimate uses the independent quadratic characters and the exact physical norm sizes. It leaves open uniform control of the two regulators or of a logarithmic form with genuinely bounded seeds. [Physical norm bounds](../lean/WholeSquareSimultaneousPell.lean) · [Weil height normalization and linear forms, Bugeaud §2](https://msp.org/moscow/2020/9-4/moscow-v9-n4-p02-p.pdf)

For the vertical steps \(A_j=g_{1j}-g_{0j}\), write \(v_j=g_{1j}+g_{0j}\). Both strips recover their endpoints by halving midpoint sums and differences. The four overlaps identify \(u_0-a_0=v_0-A_0\), \(u_0+a_0=v_1-A_1\), \(u_1-a_1=v_0+A_0\), and \(u_1+a_1=v_1+A_1\). Along with endpoint parity and the two common-gap equations, these determine the eight marked roots. The remaining exact relation is
\[
 (2Z)^3=(u_2-a_2)^3+(v_2-A_2)^3-(u_0-a_0)^3.
\]
The two strip equations and this identity are equivalent to the full additive equations on an integral array. To force a polynomial cap through a short field menu, the needed extra step is an implication of this even-cube equation for the four square classes or the regulators. Equal trace within each axis, plus overlap of the two axes, does not furnish such an implication. [Strip equivalence and exact cube test](../lean/WholeSquareSimultaneousPell.lean)

An exact eight-root example from the saved family has rows
\[
 (6512,28305,35169),\qquad (25863,34114,39262),\qquad (45399,48766,*).
\]
Its positive distinct additive cube-value table has missing value \(136793410578280\equiv10\bmod19\), which is no cube modulo \(19\). The step triples are \((21793,8251,3367)\) and \((19351,5809,4093)\). Their four quadratic radicands based at the smallest step are \(27781117,73377031,23776237,79203643\). Every nonempty product of these four is nonsquare, as certified modulo \(5,11,29,43\). Thus the two biquadratic fields intersect in \(\mathbb Q\) even though every Pell midpoint and every overlap is integral. This is an eight-root obstruction to inferring shared fields before the last cube test. [Kernel certificate](../lean/WholeSquareSimultaneousPellControl.lean) · [Saved data, parameter 1](../evidence/witness_search_eight_cube_examples.jsonl)

## The other axis

With three first-pair steps at most \(T\), put \(k=Z-g_{02}\), \(v=g_{12}-g_{02}\), and \(w=Z-g_{12}\). The earlier reselection lemma gives \(w\le10935T^6v\), and the incident-arm bound gives \(k<45Tw\). Substituting either bound into the Heron estimate gives
\[
 Z\le175000000000000\,\bigl(T+(1+10935T^6)v\bigr)^{71},\qquad
 Z\le175000000000000\,\bigl(T+45Tw\bigr)^{71}.
\]
For example, writing \(C_0=175000000000000\), the first inequality forces \(v\ge((Z/C_0)^{1/71}-T)/(1+10935T^6)\) whenever the right-hand side is positive. Also \(A_2=v\) is the smallest of the vertical steps for the first pair of rows. The vertical radicands are at least \(v^2\) and the two absolute right-hand sides with negative common term are at least \(v^5\), by the norm height lower bound. On \(g_{20}\ge Z/L\) one has \(v>Z/[6(T+1)(1+10935T^6)L^3]\) by the span comparison. Thus for comparable far corners, the raw vertical coefficients themselves have lower bounds that grow with \(Z\). A uniform relation between the two field sets or a new estimate using the last cube remains open. [Perpendicular comparison and norm height](../lean/WholeSquareSimultaneousPell.lean) · [Heron cutoff with a perpendicular step](../lean/WholeSquareParallelNoSpan.lean)

The Lean audit uses explicit inputs for the Bugeaud and Bennett estimates. Field and logarithmic height arguments are written, and the arithmetic of the eight-root control is checked in Lean. [Pinned compiler, SHA-256 and axiom output](../evidence/WholeSquareSimultaneousPell.kernel.log)
