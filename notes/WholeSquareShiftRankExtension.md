# Extending a chosen shifted-class minor outside the valuation plane

Let \(M_{p,e}=v_p(d_e)\bmod 3\), where \(e\) is one of the nine rectangles and \(d_e\) is the cubefree representative of \(q_e^3+2\). For a chosen pair of cards \(a,b\) and pair of primes \(p,q\), suppose the \(2\times2\) minor \(m\) is nonzero. For any third prime \(r\), solve
\[
 (M_{r,a},M_{r,b})
 =\alpha_r(M_{p,a},M_{p,b})+\beta_r(M_{q,a},M_{q,b}).
\]
The three-row determinant with columns \(a,b,c\) is
\[
 m\bigl(M_{r,c}-\alpha_rM_{p,c}-\beta_rM_{q,c}\bigr).
\]
Thus all extensions with row \(r\) vanish exactly when \(M_{r,\cdot}\) belongs to the span of \(M_{p,\cdot},M_{q,\cdot}\) in \(\mathbb F_3^9\). If every row has this property, the two selected row vectors themselves supply the factorization defining \(\mathrm{Plane}\). Its negation therefore gives an extension for **every** chosen nonzero minor, including any minor on an axial band. A nonzero determinant ensures \(r\notin\{p,q\}\) and \(c\notin\{a,b\}\). The new card can be the third card on the original band. The two independent readings on each of the six bands give the initial minors unconditionally. [Band independence](../lean/WholeSquareSixShiftClassification.lean) · [Definition of the valuation plane](../lean/WholeSquareSixShiftGlobal.lean)

For a proposed set \(T\) of carrier primes, the exact extra condition is
\[
 \operatorname{span}\{M_{r,\cdot}:r\in T\}
 \nsubseteq \operatorname{span}\{M_{p,\cdot},M_{q,\cdot}\}.
\]
It tests all possible new cells together. The condition makes sense for the primes hitting two distinct cards on parallel bands, for the primes dividing the six-gap product, and for the primes of the actual retained cofactor. A hit on one card automatically belongs to both bands through that card. Both memberships refer to the same coordinate.

## What a shifted hit says about ordinary gaps

Let \(v\) be the additive table of cube values and write \(A=v_{ac}v_{bd}\), \(B=v_{ad}v_{bc}\) at a rectangle with \(a<b,\ c<d\), so \(q^3=A/B\). Its raw ordinary numerator is
\[
 B-A=(v_{b0}-v_{a0})(v_{0d}-v_{0c}).
\]
If a prime \(p>3\) has a nonzero shifted digit, the reduced cubed ratio has unit denominator at \(p\) and its numerator is \(-2\) times the denominator modulo \(p\). Clearing that ratio gives \(A+2B=0\bmod p\). Hence \(B-A=3B\bmod p\). The ordinary numerator on that card is divisible by \(p\) exactly when \(B\) is divisible by \(p\), equivalently when both raw products are nonunits. With unit corner values neither incident axial gap carries the prime. A second hit can change the conclusion. For example, on a band with two short cubed ratios \(u,v\) and the long ratio \(w=uv\), two hits \(w=u=-2\) force \(v=1\). This forces the ordinary gap product of the other short card to vanish modulo \(p\). Two short hits instead give \(w=4\).

The product \(\Delta\) of the six cube gaps contains every raw ordinary numerator's support and every ordinary axial root step's support. Every prime of \(\mathrm{afterInert}(g,S)\) also divides \(\Delta\). Divisibility of the raw shifted numerator \(A+2B\) comes for free at a shifted hit. The relevant prime set for an actual cofactor contribution is its own support after cancellations and inert extraction. Membership in this set remains a separate condition even after all valuation minors have been considered. [After-inert divisibility](../lean/WholeSquareCofactorContentSplit.lean)

## All nine local cube roots with nine private primes

At the specified rectangle start from the additive cube-value table
\[
 \begin{pmatrix}5&10&21\\-1&4&15\\12&17&28\end{pmatrix}.
\]
For its upper-left rectangle \(A=20,\ B=-10\), so \(A+2B=0\). The remaining eight shifted forms are nonzero in both orientations, and the reverse form on this rectangle is nonzero. All nine values and six gaps are nonzero. Independent row and column permutations can place the marked rectangle at any of the nine positions, preserving the orientation on that rectangle. On adding \(t\) to every value the marked form becomes \(3t(t+9)\). At a prime \(p>3000\), translation by \(t=p\) gives order one. Every other shifted form, every value and every gap stays a unit. The bound 3000 exceeds all the absolute values tested in the unshifted table.

Choose nine distinct primes greater than 3000 splitting completely in the fixed Galois field obtained by adjoining the cube roots of the nine values and \(\zeta_3\). Chebotarev gives arbitrarily large choices, all split modulo three. At each prime the chosen permutation and translation have all nine unit cube roots over \(\mathbb Z_p\) by simple-root Hensel. Apply CRT modulo the squares of the nine primes to the five integer parameters of an additive table: the common start and the two offsets on each axis. The result is a single additive value table with these nine local realizations. Multiples of the common modulus in the four offsets and the start can make the table positive, strictly sorted along both axes and with all entries distinct. For instance, add offsets \(3L,6L\) on the first axis and \(L,2L\) on the second, with \(L\) a sufficiently large multiple of the modulus.

On the nine selected prime rows \(\nu_p(U_e+2)\bmod3\), \(U_e=A_e/B_e\), the valuation matrix is the identity. It provides all six band minors simultaneously. Every extension using the selected primes is supported on just one card, and every selected prime is absent from every gap and raw ordinary numerator. Any extra prescribed prime \(p>3\) can be included in the CRT with all values congruent to \(1\bmod p\). All nine values are then local cubes, and the shifted rows at the extra primes vanish even when the ordinary gaps are divisible by those primes. This is independence on any prescribed finite set of places. The single table has exact positive real roots, and one field of local roots at each monitored prime. Their simultaneous rationality is a separate condition.

## Independent rational controls

The taxicab control gives all nine rational root ratios, the six product laws, the determinant and independent valuation rows, with all good-prime supports singleton across the nine positive readings. Its rational roots do not form an additive cube table. The precise missing test is the existence of the two rational axial triples in `full_lift_iff`. In particular testing all good primes in those rational ratio data cannot force a parallel-band overlap. [Private primes and exact rational lift test](../lean/WholeSquareHigherShiftReadings.lean)

For the exact table \(\mathrm{eightCube}\) of ResearchClaims, the missing value is \(J=5987127171824175311\) at \((2,1)\). Five rectangle ratios have four known rational roots, including the entire band for physical rows 0 and 1. The other four cubed ratios \(U_e\) are also rational, computed from the additive values. Put \(N_e=\operatorname{num}(U_e+2)>0\) in lowest terms. On all nine cards the exact certificates give
\[
 \gcd(N_e,N_f)\mid6\quad(e\ne f),\qquad \gcd(N_e,\Delta)\mid6,\qquad
 \gcd(N_e,J)=1 .
\]
Every \(N_e\) with its 2 and 3 parts removed lies strictly between consecutive integer cubes. Hence it supplies a private prime \(p>3\) of nonzero digit, outside \(\Delta J\), on each of the nine cards. On the observed band the 2 and 3 rows have a unit minor at the cards \((2,0),(2,2)\). All extensions in the exact five-card submatrix must use good primes, whose support there is a singleton outside \(\Delta\). [Eight exact roots and missing cube](../lean/ResearchClaims.lean) · [GCD and rank certificates](../lean/WholeSquareShiftRankExtension.lean)

Adjoin the positive cube root of \(J\). This gives an exact, positive, sorted table with **nine roots in one real cubic field**. At a finite place above \(p\), negative valuations of \(U_e+2\) are multiples of three because \(U_e=q_e^3\) and a negative valuation cannot cancel against the integral constant 2. Positive valuations have the support of \(N_e\), with ramification multiplying their exponents. Thus every row above \(p>3\) has at most one nonzero entry and all rows at good primes dividing \(\Delta\) vanish. The certified private primes are away from \(3J\) and hence unramified in the root extension, so all nine independent rows persist. There are degree-one places above 2 and 3. At 2 use the oddness of \(J\) and the simple root modulo 2. At 3 use \(J\equiv-1\bmod9\), set \(x=-1+3t\) and solve \(t-3t^2+3t^3=(J+1)/9\) by simple-root Hensel. Every other row above 2 or 3 is a scalar multiple of its corresponding rational-prime row. Consequently for the selected 2 and 3 pivot **every** extension on all nine cards uses a private good prime outside the support of the six gaps. This is a global algebraic control, with the missing rational root the only failure of the original nine-root requirement.

The earlier eight-root ellipse results give a separate test of the role of local lifting on an infinite parameter family. The missing value is a noncube modulo \(31\) on the designated progression, while finitely many other primes can have ninth-root lifts and independent branch contacts. Those earlier contacts concern a different branch function. [Ellipse and local ninth roots](../lean/WholeSquarePivotDenominatorEscape.lean) · [Earlier branch contacts](WholeSquareBandBranchSupport.md)

These controls leave open the existence of a carrier extension on every genuine rational nine-root grid. In that case the missing input is a global relation linking the rational lift equations to the restricted rows on the actual carrier support. Even a nonzero restricted row would need a quantitative estimate on retained or cancelled depths to bound the cofactor. The rank tools give neither such a relation nor a uniform cubic upper bound. [Remaining cubic estimate](../lean/WholeSquareOutsidePlane.lean)

Lean checks the prescribed-pivot extension, its six-band application, the exact restricted-row criterion, the ordinary-numerator and cofactor support implications, the local template certificates, the nine-root Hensel transfer, and the exact eight-root GCD, private-prime and pivot certificates. It constructs the sorted real completion and checks the simultaneous extension exclusion given the valuation comparison over the cubic field. Chebotarev, CRT assembly and that valuation comparison are written inputs. [Lean](../lean/WholeSquareShiftRankExtension.lean) · [Pinned audit](../evidence/WholeSquareShiftRankExtension.kernel.log)
