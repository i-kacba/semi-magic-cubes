# Common secant denominators and all six layouts

The sum secants of a rectangle and its transpose have exactly the same reduced denominator on the two rational gap curves, including at the bad primes. On untwisting, the remaining denominator factor is a square in each orientation. Its inert part gives a lower bound that adds to the raw denominator cost for every choice of axis, packets and signs. The two axis margins below give the exact absorption test. An absolute bound on the grid height when both margins fail remains open. [Pair secants and signed isolation](WholeSquarePairSecantGram.md) · [Existing fixed-gap class criterion](WholeSquareTwistCoupling.md)

## Two orientations of the same rectangle

Take an actual increasing rectangle \(a,b;c,d\) with \(a^3+d^3=b^3+c^3\). Write \(D=b^3-a^3\), \(U=c^3-a^3\) for its horizontal and vertical gaps. Set
\[
 s=a+d,\quad t=b+c,\quad A=d-a,\quad B=c-b,\quad e=t-s,\quad
 S=a^3+d^3=b^3+c^3,\quad q=S/(st).
\]
The two step differences both equal \(e\), which is positive by strict concavity of the positive cube-root function applied to either gap. The diagonal cube equation gives
\[
 3(bc-ad)=e(s+t+q),\qquad 3A^2=4qt-s^2,\qquad 3B^2=4qs-t^2.
\]
Let \(X_{h,\pm},X_{v,\pm}\) be the raw abscissae of the sum and subtraction on \(Y^2=X^3-432D^2\) and \(Y^2=X^3-432U^2\), respectively. The normalized abscissae on \(Y^2=X^3-432\) divide by the squared real cube roots of \(D,U\). The addition slopes on the raw curves have numerators \(6(bc-ad)\) in both orientations. The subtraction slopes have numerators, up to sign, \(3(tA-sB)\), \(3(tA+sB)\). Using the common diagonal relation gives the sums
\[
 X_{h,+}=2st+4q^2-6AB,\qquad X_{v,+}=2st+4q^2+6AB .
 \tag{1}
\]
The differences admit a joint formula. Put
\[
 M=s^2+st+t^2,\qquad C_-=4q(s+t)M-6s^2t^2-(4(s^2+t^2)+6st)e^2 .
\]
Then \(e^2X_{h,-}=C_--6ABM,\ e^2X_{v,-}=C_-+6ABM\). In particular
\[
 e^2(X_{h,+}X_{v,-}-X_{v,+}X_{h,-})
   =12ABM\big((2q-s-t)^2+3e^2\big).
 \tag{2}
\]
All four raw abscissae are positive. Thus the sign of the difference of the two archimedean log ratios is precisely the sign of \(c-b\). The sign comparison gives no upper bound for the signed finite cost. [Polynomial identities and real slopes](../lean/WholeSquareAllAxisSecantBudget.lean) · [Raw-to-fixed secant normalization](WholeSquarePairSecantGram.md#two-real-secants-and-the-signed-height-ledger)

Write \(2q=m/n\) in lowest terms, \(n>0\). Since \(S=s(a^2-ad+d^2)=t(b^2-bc+c^2)\), the denominator \(n\) divides \(\gcd(s,t)\), hence \(e\). More exactly, with \(g=\gcd(s,t)\) and \(L=S/\operatorname{lcm}(s,t)\), one has \(n=g/\gcd(g,2L)\). In (1) the two fractions have reduced denominator exactly \(n^2\), because the term \(m^2/n^2\) has numerator coprime to \(n\) and the other term is integral. This is an all-prime identity. For the minus secants put \(n_{h,-}=\operatorname{den}(3(tA-sB)/e)\) and \(n_{v,-}=\operatorname{den}(3(tA+sB)/e)\). Their raw abscissae again have denominators exactly the squares of these two numbers, by the square of the raw slope and the integral abscissae of the original points. [Coprimality under an integral translation](../lean/WholeSquareAllAxisSecantBudget.lean)

Write \(n_{h,+}=n_{v,+}=n\), \(u_{o,\pm}=n_{o,\pm}^2 X_{o,\pm}\in\mathbb Z_{>0}\), \(D_h=D,D_v=U\) and \(C_{o,\pm}=\gcd(u_{o,\pm}^3,D_o^2)\). Each \(u_{o,\pm}\) is coprime to its \(n_{o,\pm}\). On the fixed real curve the cubed abscissa is \(u_{o,\pm}^3/(D_o^2n_{o,\pm}^6)\) and is larger than one. The two orientations therefore have exactly the height ledger
\[
 6h_{o,\pm}
   =6\log n_{o,\pm}+3\log X_{o,\pm}-\log C_{o,\pm}+O(1),
 \tag{3}
\]
where \(h_{o,\pm}\) are the Néron–Tate heights of the two secants. The error is absolute on the fixed model. Subtracting the two Gram entries cancels the shared plus denominator:
\[
 24(G_h-G_v)=6\log(n_{v,-}/n_{h,-})
   +3\log\frac{X_{h,+}X_{v,-}}{X_{h,-}X_{v,+}}
   -\log\frac{C_{h,+}C_{v,-}}{C_{h,-}C_{v,+}}+O(1).
 \tag{4}
\]
This handles the archimedean terms and all the bad factors using one common rectangle. No restriction to inert places is used in (1)–(4). [Height comparison and polarization](WholeSquarePairSecantGram.md#two-real-secants-and-the-signed-height-ledger)

For \(p\nmid6abcdDU\), the common height allocation is stronger than the inert check. If \(p\mid e\), the equal diagonal sums and equal diagonal cube sums imply either \(s=t=0\bmod p\) or \(\{a,d\}=\{b,c\}\bmod p\). The latter contradicts the two unit gaps. Thus \(d=-a,\ c=-b\bmod p\), including at split primes. The secant cancellation is the minus one in both axes. If \(v_p(e)=k\), the two diagonal quadratic cofactors are units with unit difference, giving \(v_p(s)=v_p(t)=v_p(S)=k\) from \(e\,Q_sQ_t=S(Q_s-Q_t)\). Consequently \(v_p(n)=k\) and \(v_p(n_{h,-})=v_p(n_{v,-})=0\). At primes of this set with \(p\nmid e\) all three denominators are units. In the full grid \(S\) of each rectangle is the common line sum minus the cube in the complementary cell. At a prime avoiding the axial gaps its zero positions form a partial matching in the omitted row and column. The six-line constraints correlate the supports of the shared denominators. They give no lower bound for their log mass. [Shared antipodes and complementary sums](../lean/WholeSquareAllAxisSecantBudget.lean) · [Full single-prime ledger](WholeSquarePairSecantGram.md#exact-prime-power-allocation)

## Six exact signed budgets

Choose either axis and any two of its three gap labels. Orient both from their shared endpoint, using signed real cube roots in the gap chart. Reversing an entire packet negates all its points in the fixed group and preserves the secant heights. The two absolute lengths are different. The outer gap is larger than either adjacent gap, and equality of the adjacent gaps would give three distinct positive cubes in arithmetic progression. The signed ratio at the common anchor is therefore not a root of unity. This is the one clause of the signed isolation proof that needs attention when the shared endpoint is the middle one. The proof on the cubed ratio functions otherwise applies to all six choices. The two complete packets and the two marks in the unused label have the same binomial supports and mixed weights \(15,15,13\), with the first perpendicular line as pivot. [Signed isolation and exact weights](WholeSquarePairSecantGram.md#all-signed-diagonal-directions-isolate-on-actual-grids) · [Unequal adjacent gaps](../lean/WholeSquareAllAxisSecantBudget.lean)

For each of the six packets \(d\) indexed by axis and gap, let \(H_d\) be its three point heights summed and \(h_{d,0}\) its pivot height. Let \(D_d^*\) be its smallest signed sum of three difference heights, and \(W_d^*\) the smallest signed sum with weights \(15,15,13\). The signs are chosen together within each packet. A chart \(L\) with complete labels \(a,b\) and omitted label \(c\) has
\[
 H_L=H_a+H_b+H_c-h_{c,0},\quad
 D_L=D_a^*+D_b^*,\quad B_L=81(W_a^*+W_b^*).
\]
These are the exact minima within the chosen signed diagonal directions, after the charts are fixed. In particular its spectral test is \(D_L<H_L/108\), and its actual mixed absorption test is \(B_L\le\rho H_L\) for \(\rho<1\). On that branch \(H_L\le B_L+C\) supplies a cutoff, with the fixed additive error from the mixed bound. The condition that some chart passes is exactly the minimum of the six corresponding ratios. The unequal values of \(H_L\) matter for the ratio test. [Threshold and fixed signed-diagonal height bound](WholeSquarePairSecantGram.md#universal-reverse-budget-and-the-missing-upper-estimate)

For either choice of weights \(w\), define \(\delta_e=w_e(h_{e,-}-h_{e,+})\) for the three edges of a packet. Point signs can switch an even number of edges. Its exact minimum cost is therefore
\[
 C_d=\sum_e w_e h_{e,-}-
   \max\{0,\delta_{01}+\delta_{02},\delta_{01}+\delta_{12},\delta_{02}+\delta_{12}\}.
\]
This gives \(W_d^*\) for the mixed weights and \(D_d^*\) for unit weights. For axis \(o\) let \(H_o=\sum_{d\in o}H_d\). For any scaling \(k\) and target \(\rho\), the best margin on that axis is precisely
\[
 F_o(k,\rho)=\rho H_o-k\sum_{d\in o}C_d+
                \max_{c\in o}\big(k C_c-\rho h_{c,0}\big).
\]
Thus some mixed layout absorbs at \(\rho<1\) if and only if \(\max_o F_o(81,\rho)\ge0\). Some signed-diagonal layout passes the stated spectral test if and only if \(\max_o F_o(108,1)>0\) with unit weights. The omitted packet maximizes its cost minus the pivot charge. Formula (3) evaluates all the terms together up to a fixed error, with the same plus denominator for the two orientations in each rectangle. [Sign and omission identities](../lean/WholeSquareAllAxisSecantBudget.lean)

Write \(\bar H=\sum_d H_d,\ H_0=\sum_d h_{d,0}\). Summing over the six layouts gives
\[
 \sum_L H_L=3\bar H-H_0,\qquad
 \sum_L D_L=2\sum_d D_d^*,\qquad
 \sum_L B_L=162\sum_d W_d^*.
 \tag{5}
\]
Thus \(216\sum_d D_d^*<3\bar H-H_0\) suffices for one spectral test. The inequality \(162\sum_d W_d^*\le\rho(3\bar H-H_0)\) suffices for one absorption test. These are sufficient total tests, and an individual layout can pass when its total test fails. [Averaging in Lean](../lean/WholeSquareAllAxisSecantBudget.lean)

For comparison, use only the consistent all-positive point signs. Denote the resulting sums by \(D_d^+,W_d^+\); the superscript here refers to point signs, so the costs are subtraction heights. The parallelogram law gives
\[
 \begin{split}
 \sum_d D_d^+ &=4\bar H-\sum_R(h_{h,+}+h_{v,+}),\\
 \sum_d W_d^+ &=56\bar H+4H_0-\sum_R(w_hh_{h,+}+w_vh_{v,+}),
 \end{split}
 \tag{6}
\]
where \(R\) runs through the nine rectangles and \(w_h,w_v\) are the weights \(15,15,13\) for its perpendicular line pair in each orientation. In the weighted total of plus heights, (3) gives for each rectangle
\[
 (w_h+w_v)\log n
 +\tfrac12\big(w_h\log X_{h,+}+w_v\log X_{v,+}\big)
 -\tfrac16\big(w_h\log C_{h,+}+w_v\log C_{v,+}\big)+O(1).
 \tag{7}
\]
The archimedean pair is determined by the common \(2st+4q^2\) and its opposite corrections \(6AB\), and the last term is exactly the remaining twist gcd cost. Thus (6)–(7) give explicit sufficient joint tests using common denominators and both orientations. They are the parallelogram ledger combined with the exact common denominator, rather than a new upper estimate of the subtraction heights. [Weighted parallelogram identity](../lean/WholeSquareAllAxisSecantBudget.lean)

## An unavoidable denominator and twist cost on actual grids

A nonidentity signed secant in a packet of gap \(D\) has raw abscissa \(u/q_0^2\) in lowest terms on \(Y^2=X^3-432D^2\), with \(q_0=n_{o,\pm}\). Write its fixed-model ordinate \(m/N\) in lowest terms and put \(M=m^2+432N^2\). The fixed-model cubed abscissa is \(M/N^2=u^3/(D^2 q_0^6)\). Both \(\gcd(M,N)\) and \(\gcd(u,q_0)\) are one, so equality of reduced denominators gives
\[
 N=q_0^3 t,\qquad
 D^2=\gcd(u^3,D^2)t^2,\qquad
 MtD^2=(ut)^3.
\tag{8}
\]
The symbol \(t\) in (8) denotes the residual ordinate denominator, independently of the diagonal sum used above. This identity includes the primes \(2,3\) and every prime dividing the raw slope denominator or twist. The pseudoheight in (3) is exactly \(\log M/6=\log q_0+\tfrac13\log t+\tfrac16\log(M/N^2)\). The signed sums and differences used here are all nonidentity because the marks within a packet are distinct with positive ordinate. [Reduced denominator identity](../lean/WholeSquareAllAxisSecantBudget.lean)

Let \(c_D\) be the positive cubefree representative of \([D]\), and \(i_D\) its factor supported on \(p>3\), \(p\equiv2\bmod3\). The last identity of (8) gives \(c_D\mid Mt\). A prime in the support of \(i_D\) cannot divide \(M\), since
\[
 M=(m-12N)^2+(m-12N)(24N)+(24N)^2
\]
is an Eisenstein norm of a primitive pair at that prime. Thus \(i_D\mid t\). Also \(M\ge q_0^6t^2\). The fixed-curve comparison now gives both inequalities
\[
 \hat h(P_i\pm P_j)\ \ge\
 \max\left\{\tfrac19\log c_D+\tfrac13\log q_0,\,
                \tfrac13\log i_D+\log q_0\right\}-O(1).
\tag{9}
\]
For the first bound use \(\log c_D\le\log M+\log t\le\tfrac32\log M-3\log q_0\). For the second use \(i_D\mid t\) in the exact pseudoheight. In particular the shared plus denominator enters additively whenever a plus secant is selected. [Inert norm, class digits and height inequalities](../lean/WholeSquareAllAxisSecantBudget.lean)

For a layout \(L\) completing packets \(a,b\), let \(\mathcal N_{L,w}\) be the minimum weighted sum of \(\log q_0\) over the consistent signed choices in those two packets. Then
\[
 B_L\ge\max\{387\log(c_a c_b)+27\mathcal N_{L,w},\
                 1161\log(i_a i_b)+81\mathcal N_{L,w}\}-O(1).
\tag{10}
\]
The two unweighted bounds for \(D_L\) are \(\tfrac13\log(c_a c_b)+\mathcal N_{L,1}/3-O(1)\) and \(\log(i_a i_b)+\mathcal N_{L,1}-O(1)\). Since \(H_L\le\tfrac83\log Z+O(1)\), the spectral test requires \(c_a c_b\ll Z^{2/27}\) and \(i_a i_b\ll Z^{2/81}\). Mixed absorption at \(\rho\) requires \(c_a c_b\ll_\rho Z^{8\rho/1161}\) and \(i_a i_b\ll_\rho Z^{8\rho/3483}\). The stronger necessary inequalities retain the denominator costs in (10). These bounds apply to every physical full grid and to both axes regardless of rank. Large minima of the two-packet class products across the axes obstruct all six tests. [Exponent arithmetic](../lean/WholeSquareAllAxisSecantBudget.lean) · [Individual pair-height comparison](WholeSquareLineDifference.md#moduli-and-projective-height)

## Exact remaining condition

Take uniform constants \(C,R\) with \(H_L\le B_L+C\) and \(\log Z\le18H_L+R\) on every layout. For each fixed \(0\le\rho<1\),
\[
 \max_o F_o(81,\rho)\le C-\frac{1-\rho}{18}(\log Z-R).
\]
Thus absorption at that \(\rho\) gives \(\log Z\le R+18C/(1-\rho)\). A uniform bound on the primitive grids is equivalent to a uniform bound restricted to the grids with both \(F_h(81,\rho)<0\) and \(F_v(81,\rho)<0\), for any fixed such \(\rho\). In particular an unbounded sequence would eventually fail all six tests for every fixed \(\rho<1\). An absolute bound on the smallest signed budget would also suffice by \(\log Z\le21870\min_L D_L+O(1)\).

A bounded product \(c_a c_b\) for one **inequivalent** pair on either axis gives qualitative finiteness by the existing fixed-class theorem. That theorem assumes inequivalence, and an upper bound on the class product. Large class products imply failure of the budget tests in the range of (10). The tests can also fail through the residual denominator and secant costs. The remaining input is an upper bound for at least one of the two axis margins' deficits at the absorption threshold, in the form \(F_o(81,\rho)\ge0\) outside a bounded set, or an independent height bound on their common failure set. The shared-denominator identity, parallelogram law and known twist-height bounds supply neither input. [Mixed bound and root recovery](WholeSquarePairSecantGram.md#universal-reverse-budget-and-the-missing-upper-estimate) · [Fixed inequivalent classes](WholeSquareTwistCoupling.md#a-criterion-for-the-absolute-gap-cap-using-ordinary-gaps) · [Six-twist height criterion](WholeSquareBiaxialDescent.md)

Lean checks the shared denominator algebra, archimedean cross difference, good-prime antipodes, unequal gaps, square twist loss, inert norm and digit bounds, the signed and omitted-packet maxima, and the budget arithmetic. The canonical height comparisons, application of the prime digits to products and geometric finiteness inputs are written arguments. [Lean](../lean/WholeSquareAllAxisSecantBudget.lean) · [Pinned audit](../evidence/WholeSquareAllAxisSecantBudget.kernel.log)
