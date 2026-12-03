# Actual support of the six Heron line defects

Let \(D\) be the signed Heron discriminant \(t_q^2-4P_q^3\) of a positive primitive semimagic cube grid. Let \(J_{\mathrm{exc}}\) denote the separate closed exceptional locus in the reviewed étale argument. In the maximal quadratic algebra write \(\alpha_q=(t_q+\sqrt D)/2\); the split algebra is treated in either component. The six line classes are differences of two of the three \([\alpha_q]\) in each original row-pair or column-pair packet. The earlier finite-fibre theorem used here is the reviewed form of §§1–5. It assumes one square class of \(D\), bounded support of the six line defects and exclusion of \(J_{\mathrm{exc}}\). Its finiteness is ineffective. [Étale report, §§1–5](../reviewed/vectors/etale/REPORT.md) · [Independent review](../reviewed/vectors/etale-review/REVIEW.md)

## Exact line test at every prime

For a line packet let \(a,b,c\) be the three positive root products and put \(A=a^3,B=b^3,C=c^3\). All three conjugate marked pairs have cube norms, with root norm parameters \(ab,ac,bc\). At a nonsplit prime all the ideal orders are multiples of three by the norm. At a split prime write \(k=v_p(\sqrt D)\). In one component a mark has nonzero valuation modulo three exactly when
\[
 3v_p(P_q)>2k,\qquad k\not\equiv0\pmod3.
 \tag{1}
\]
Indeed the two orders add to \(3v_p(P_q)\), and if unequal their minimum is \(k\); if equal, the common order is divisible by three. The two nonzero digits are \(k,-k\) modulo three. This works at two and three. The argument concerns valuation defects. Unit Kummer ramification at three is separate. [Earlier split criterion and nine-mark relations](WholeSquareUnitaryMordellLedger.md#prime-support-and-the-role-of-the-quadratic-class-group)

Order the three depths as \(m_a\le m_b\le m_c\). The common factor of depth \(m_a\) can be removed from the three products, dividing every \(\alpha_q\) by a cube and \(D\) by a sixth power. The discriminant has depth at least \(6m_a\). With a unique minimum it has exactly that depth, since the sixth power of the unique least product is the unique least-order term of \(D\). If the three depths agree, (1) is false at each mark. Therefore an active packet has exactly two least depths \(m=m_a=m_b\) and one higher depth \(M=m_c\). The necessary and sufficient conditions at a split prime are
\[
 k\not\equiv0\pmod3,\qquad 3m<k,\qquad 2k<3(m+M).
 \tag{2}
\]
The two rectangles involving \(c\) carry nonzero opposite digits. The rectangle read from \(a,b\) is neutral. Conversely if no mark is charged, both cell-valuation differences on the line are zero. The packet product is a cube, so the two charged digits are necessarily opposite. In particular a constant nonzero triple of digits never occurs on any physical packet.

On an active packet the *signed gap of the normalized two least products* has exact depth
\[
 v_p(A-B)=k,\qquad
 v_p\!\left((a/g)^3-(b/g)^3\right)=k-3m>0,\quad g=\gcd(a,b,c).
 \tag{3}
\]
In fact \(D=(A-B)^2-2(A+B)C+C^2\), and the last two terms have depth at least \(3(m+M)>2k\). Hence this gap is nonzero even when some other two products happen to agree. Equivalently, on the line divided by its common content one can test \(l=v_p(A-B)\) on the two unit products and check \(3v_p(c)>2l,\ l\not\equiv0\bmod3\). These strict inequalities already force local splitting by the unequal-root valuation polygon for a charged \(\alpha\). For odd primes this also follows from the displayed square approximation. At two both normalized unit cubes are odd. The error term \(-2(A+B)C+C^2\) divided by \((A-B)^2\) is in \(8\mathbb Z_2\), since \(v_2(A+B)\ge1\) and \(v_2(C)>2l\). Thus the square-unit test holds there as well.

A packet with two equal products has empty valuation-defect support. If both are the least products, their gap is zero contrary to (3). If they are the highest products, the minimum is unique or all three orders agree, and (2) fails. This sharpens the support specification for the repeated-cell control of §5, in which every packet has two equal products.

At \(2\) the normalized gap depth \(l\) is exactly the ordinary difference depth of the two odd products, since their Eisenstein quadratic factor is odd. At \(3\) those two units are congruent modulo three and \(l=v_3(a/g-b/g)+1\ge2\), by the factorization of the cube difference. In particular \(3v_3(c/g)>2l\) forces \(v_3(c/g)\ge2\). At \(p\ne3\), the two normalized unit products agree modulo \(p\) up to a cubic phase. If cubing is injective on the residue units the ordinary difference captures all of \(l\); otherwise exactly one of the three linear factors over the residue cubic phases captures it. Splitting of the discriminant algebra in (1) and splitting of the cubic phases are separate facts.

## Both axes and the two support types

Use the original rectangle index by omitted row and column. The \(3\times3\) matrix \(M_p\) of the nine valuation digits in one component has each row and column summing to zero. The exact test above shows that each is either the zero triple or a permutation of \(0,1,-1\). This gives only the following possibilities.

- The matrix is zero, so all six line defects are neutral.
- It has one alternating nonzero \(2\times2\) block. Two row packets and two column packets are active. Their four neutral marks are four distinct positions, each in only one active direction.
- Every row and column is active. The six nonzero marks are the complement of a permutation of three neutral marks. Those three marks are neutral in both incident packets.

For a proof, one active row would force a nonzero constant column. With two active rows the corresponding third row is zero and each nonzero column has two opposite entries. Thus the active rows have the same two nonzero columns. With three active rows, each contributes one zero. An inactive column would consist of all three zeros and would force both other columns to be active triples with no zeros, an impossibility. This proves completeness. In particular the support of the six line differences equals the union of the nine cell supports, even though a single difference is not a cell valuation test. Denote the two sets of active rational primes by \(T_4,T_6\), according to the number of active packets. [Finite ternary profile certificate](../lean/WholeSquareLineDefectProfiles.lean)

There is an exact one-class detector of \(T_4\). Take the sum of the three \([\alpha_q]\) on any original rectangle-index permutation, for instance the main diagonal, and call this class \(\theta\). It belongs to the difference space, since adding a common reference class three times gives zero. The physical line differences span all differences: within a row or column the successive two differences are equal modulo cubes by the cube product law, and the complete row-column graph is connected. The value of \(\theta\) at each place is nonzero precisely in the block case. In the block case a permutation intersects the block in one or two places. With two places the signs agree, so their sum remains nonzero in characteristic three. In the six case, permuting the rows and columns to put the zeros on a diagonal leaves an alternating three-cycle of signs; every permutation either reads three equal digits or one of each. Thus the pure \(T_6\) valuation functionals annihilate \(\theta\). For a nontrivial \(\theta\) they act on a space of dimension at most two. The six line classes themselves span at most three by the reviewed character calculation. [Reviewed dimension-three description](../reviewed/vectors/etale/REPORT.md#3-connectedness-the-rank-three-group-and-albanese-quotients) · [Diagonal detector in Lean](../lean/WholeSquareLineDefectProfiles.lean)

## Exact permutation depths

At \(p\in T_6\) relabel the neutral marks onto the main diagonal. Write \(n_{ij}=v_p(g_{ij})\) for the **original grid roots**. The two low-product equalities at each diagonal mark give
\[
 n_{ii}=n_{jj},\qquad n_{ij}=n_{ji}\qquad(i\ne j).
\]
For example, the neutral mark omitting row and column 0 gives \(n_{11}+n_{21}=n_{12}+n_{22}\) and \(n_{11}+n_{12}=n_{21}+n_{22}\). The other two give the other pairs. The three strict high-product inequalities imply that each off-diagonal depth exceeds the common diagonal depth, by adding the two inequalities with that edge on the high side. Primitivity makes the diagonal depth zero. Put \(\lambda_{ij}=n_{ij}=n_{ji}>0\) for \(i<j\) and \(s_0=\lambda_{01}+\lambda_{02}+\lambda_{12}\). These three depths satisfy strict triangle inequalities. The low depth on the line for \(ij\) is \(\lambda_{ij}\), the high depth is \(s_0-\lambda_{ij}\), and (2) gives
\[
 3\lambda_{ij}<k,\qquad 2k<3s_0,\qquad
 s_0<k<3s_0/2 .
 \tag{4}
\]
At three the integer \(s_0-2\lambda_{ij}\), the difference from low to high depth on that line, is at least two by the normalized test. In particular all \(\lambda_{ij}\ge2\), since adding two such inequalities gives \(2\lambda_{ij}\ge4\). [Depth profile and inequalities in Lean](../lean/WholeSquareLineDefectProfiles.lean)

There is an exact ordinary axial charge. Let \(x,y,z,w\) be the four cube values on any neutral crossing. Here \(x,w\) are the two units at the retained permutation positions. The signed difference \(e=z-y\) is the common circulation of the off-diagonal entries up to sign. It is an actual gap of one sorted additive axis, with the axis and pair determined by the permutation. Set \(A_*=x+w,\ B_*=y+z,\ d=x-w\). The two half-gaps obey \(2L=(A_*+B_*)e+B_*(d-e)\) and \(2L'=(B_*-A_*)e+B_*(d-e)\). The row sums express \(d-e\) as the difference of the two other off-diagonal values meeting the omitted column. Thus
\[
 v_p(B_*(d-e))\ \ge\ 3\big(s_0-\max(\lambda_{ri},\lambda_{rj})\big)\ \ge\ k+2.
\]
Use infinity for a zero difference. The second inequality follows from the strict triangle inequality and \(2k<3s_0\). At odd \(p\), \(A_*\pm B_*\) are units, because \(x,w\equiv S\not\equiv0\bmod p\) and \(B_*\equiv0\). At \(2\) their valuations are one, since the off-diagonal cube values are multiples of \(8\) and \(x,w\equiv S\bmod8\). The two gaps have exact depth \(k\) by (3), so in both cases
\[
                         v_p(e)=k .
 \tag{5}
\]
The size of the actual axial gap therefore limits the full \(T_6\) contribution associated with that permutation. [Circulation and permutation expansion](../lean/WholeSquareHeronSexticMenu.lean) · [Half-gap factors](../lean/WholeSquareRarityPacketGaps.lean) · [Strict error depth](../lean/WholeSquareLineDefectProfiles.lean)

## Small primes and a local obstruction to an absolute menu

At an active prime there is a nonunit root. For \(p=2\) or \(3\), if \(S\) is a unit the reduction must be a scalar permutation. At \(2\) apply the shared zero-cell boundary chart over \(\mathbb F_2\). Its two parameters each have a complementary pair summing to one, so one of each pair vanishes. At \(3\) put a nonunit cell in the northwest corner. Its cube is zero modulo 27, and \(v_3(D)\ge4\) by the active gap test. The square discriminant formula with that zero cell gives \((B-C)^2=0\bmod27\), hence \(B=C\bmod9\). The same zero-cell chart now holds modulo nine after dividing by \(S\): the equality \(a d=(1-a)(b-d)\) gives \(d=(1-a)b\) in the chart. Choose a unit in each of \(\{a,1-a\},\{b,1-b\}\). The three cells supplied by the two chosen parameters and their product show \(S\) is a cube modulo nine by taking a product and a quotient. Thus both pairs are composed of cubes modulo nine. Two unit cubes modulo nine cannot sum to one. This proves the claimed permutation reduction. If \(S\) is a nonunit, the boundary rank-one rule gives support 4, 6 or 9. At \(2\) each nonzero rank-one factor has exactly two nonzero entries, so the support has size four. At \(3\) size six would give a zero row or column and an all-unit parallel line, hence three unit cubes summing to zero modulo nine, which is impossible. Size nine has no defect. Therefore the \(S\)-nonunit branch at both small primes has a \(2\times2\) block of units and only the four-packet profile can occur. [Boundary charts](WholeSquareHeronSexticMenu.md#every-residue-degeneration-and-its-contribution) · [Small-modulus cube facts](../lean/WholeSquareLineDefectProfiles.lean)

Every prime admits the six-packet profile locally on the full cube equations. This can be seen with a symbolic circulation. Let \(K=p^{3m}\) with \(m\ge4\). Put units on the diagonal, initially all equal to one, and put \(K(1+u)\) along one off-diagonal cycle and \(K\) along the reverse cycle. Take \(u=p\) for \(p\ne3\) and \(u=3^2\) for \(p=3\). The six sums are equal and \(1+u\) is a local cube. The permutation expansion gives \(D=S^2K^2u^2+O(p^{9m})\) in valuation units. Thus \(k=3m+v_p(u)\) is nonzero modulo three, and \(D\) is a local square, also at two since \(3m-2v_2(u)\ge3\). Each packet has depths \(m,m,2m\) and is active by (2). The cube and depth conditions are open at these nonzero entries. Generic sufficiently deep perturbations in the semimagic value chart separate the entries and retain both axes and the discriminant digit. For any prescribed square class the construction applies at its arbitrarily large splitting primes. This is a local square-class comparison, with no global rational root lift asserted. In particular neither the common fixed square class at one place nor the exact six packet constraints exclude fresh large defect primes place by place. [Permutation expansion and sixth-power extraction](WholeSquareHeronSexticMenu.md)

## Quantitative budgets and the remaining estimate

Write \(E_i=\prod_{p\in T_i}p^k,\ R_i=\prod_{p\in T_i}p\) for \(i=4,6\), let \(W\) be the product of all nine roots and let \(\Delta\) be the product of the six positive additive cube gaps. Each actual square satisfies
\[
 E_4^8 E_6^{12}\mid\prod_q G_q,\qquad
 E_4^2 E_6^4\mid W^3,\qquad R_6^6\mid W,\qquad E_6\mid\Delta ,
 \qquad G_q=\gcd(|D|,4P_q^3).
 \tag{6}
\]
The first claim charges \(2k\) at every nonzero mark. In the four case the old incidence charge \(3\sum_q v_p(P_q)=12v_p(W)\) and the four strict inequalities \(3v_p(P_q)>2k\) suffice. In the six case the two root-product bounds follow directly from (4). For the axial charge in (6), separate the \(T_6\) primes by their neutral permutation. Each of the six products of their full \(p^k\)'s divides its corresponding actual axial gap by (5). In particular \(R_6\le Z^{3/2}\). In the poor-cancellation region \(\max G_q\le M\), (6) improves the all-cell budget to \(R_4^8R_6^{12}\le M^9\). [Previous all-nine bound](WholeSquareHeronClassGroup.md#charged-split-primes-and-the-actual-gcds)

The neutral marks give a complementary budget. Put \(Q_q=|D|/G_q\). At the neutral mark of an active packet, its root product has depth \(2m\). Therefore \(v_p(Q_q)=\max(2(k-3m)-v_p(4),0)\). For odd primes one obtains
\[
     R_{4,\rm odd}^8 R_{6,\rm odd}^6\mid\prod_q Q_q .
\]
At three each such neutral mark pays at least four, since \(l\ge2\). At two the exact rule is \(2(l-1)\) and may vanish. This charge uses four distinct neutral marks in the block case and three in the permutation case, as opposed to the charge on the nonzero marks. Equation (3) also gives an actual divisor on each active line. The primitive gap product over the six lines, with exact zero factors omitted, is divisible by \(R_4^4R_6^6\). The corresponding raw product is divisible by \(E_4^4E_6^6\).

For a negative discriminant near its largest possible magnitude, the real side of the latter estimate can be small. With \(A,B,C\le U=Z^6\) on any packet, \(3(-D)=(A+B+C)^2-2\sum(A-B)^2\), where the sum runs over the three unordered pairs. Thus every charged prime power \(p^k\) is at most \(\sqrt{\tfrac32(3Z^{12}-|D|)}\) by its nonzero gap in (3). For example \(3Z^{12}-|D|=O(Z^{12-\eta})\) gives \(p^k=O(Z^{6-\eta/2})\). Large \(|D|\) alone does not impose that thin real range. [Real inequality in Lean](../lean/WholeSquareLineDefectProfiles.lean)

One can express the exact smaller Kummer conductor for the line compositum. Over \(F=\mathbb Q(\sqrt D,\zeta_3)\), taking a component when split, let \(r\le3\) be the dimension of the six specialized line classes. At \(p\ne3\) the inertia at each place over an active prime is cyclic of order three and all other tame places are unramified. Consequently the tame relative discriminant exponent per place is \(2\cdot3^{r-1}\) when \(r>0\), by the conductor-discriminant formula. The degree is at most 27 and the maximal exponent is 18, compared with at most 81 and 54 for the all-cell compositum. At three, normalize each nontrivial one-dimensional Kummer character or its inverse to a radicand with valuation zero or one. The local ramification index of \(F/\mathbb Q\) is at most two, because the local extension is tame biquadratic or quadratic with cyclic inertia. The monic cubic power basis has discriminant valuation at most \(3v_{\mathfrak p}(3)+2\le8\). The associated character conductor exponent is at most four, since the two nontrivial characters of the cyclic cubic field have equal conductor. Thus the wild contribution per place is bounded by \(4(3^r-1)\). This compresses the extension and the exponent, with the same tame prime support as the nine classes. [Reviewed line dimension and valuation criterion](../reviewed/vectors/etale/REPORT.md)

The remaining arithmetic input for the reviewed finiteness theorem is a uniform bound on the largest prime in \(T_4\cup T_6\) on the actual primitive grids outside \(J_{\mathrm{exc}}\) with the specified square class, or on \(\sup R_4R_6\) there. Equations (3), (5) and (6) bound it by moving integer invariants. Even a finite square-class menu leaves this quantitative problem. The six-packet local construction blocks a per-prime exclusion using only the two packet axes and the split square class. The exceptional locus and the square-class menu are separate inputs. Lean verifies the finite profiles, the split valuation test, the permutation depth equations, exact preservation of gap and circulation orders under the stated divisibility hypotheses, the small-prime cube facts and the real inequality. The passage through the maximal quadratic algebra, the physical congruences, the local construction, the conductor calculation and the assembly of all-prime products are written arguments. [Pinned audit](../evidence/WholeSquareLineDefectProfiles.kernel.log)
