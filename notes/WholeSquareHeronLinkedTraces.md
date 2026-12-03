# Two linked Heron traces and their signed gap

Use the original semi-magic order and the nonzero raw discriminant \(D=-J\). In the first two rows write the three paired-root products as \(a,b,c>0\). The two linked raw traces and the signed gap are
\[
 t=a^3+b^3-c^3,\qquad t'=a^3+c^3-b^3,\qquad L=b^3-c^3 .
\]
Thus \(t+t'=2a^3>0\) and \(t-t'=2L\). The two rectangle products are \(ab,ac\), and
\[
   D=L^2+a^6-2a^3(b^3+c^3).
\]
The shared product and the difference come from the linked read. No scan over raw discriminants is needed for the transfer below. [Earlier one-mark transfer at fixed raw \(D\)](WholeSquareHeronFieldFibres.md)

## A subpower fibre over one signed gap

For \(L\ne0\), fixing the signed gap gives at most \(\tau(|L|)\) ordered positive pairs \(b,c\). Indeed \(|b-c|\mid |L|\), the sign of \(b-c\) is fixed, and at a fixed positive ordinary step the cube difference is strictly increasing with the smaller root. Factor \(b,c\) in the two labelled columns. Each factorization costs at most \(\tau(b)\) and \(\tau(c)\). With the four exterior roots fixed, equality of the two row sums fixes the signed cube gap in the common column:
\[
  \Delta=g_{00}^3-g_{10}^3
         =g_{11}^3+g_{12}^3-g_{01}^3-g_{02}^3 .
\]
Distinctness gives \(\Delta\ne0\). Choose its ordinary step from the divisors of \(|\Delta|\). This fixes the two missing roots of the first rows. The common sum and the three column equations give the bottom values. Thus, for any fixed \(L\ne0\), the labelled fibre at \(Z<2B\) is \(O_\varepsilon(B^\varepsilon)\). The four divisor choices have arguments bounded by a fixed power of \(B\). The same counting proof applies to a partial table with its bottom values forced. [Finite roster transfer](../lean/WholeSquareHeronLinkedTraces.lean)

Every grid has such a nonzero gap after choosing a retained row pair. If all three pairwise products in column 1 matched their counterparts in column 2, the products involving row 0 divided by the product of the other two rows would give \(g_{01}^2=g_{02}^2\), contrary to distinctness and positivity. The large-\(D\), poor-gcd condition makes **every** packet on either axis eligible for a choice of two different traces. A constant packet would have \(a=b=c\), \(D=-3a^6\), and each of its three gcds would equal \(a^6=|D|/3\). A cutoff \(\max_i\gcd(|D|,4P_i^3)<|D|/3\) excludes that case. These two statements concern a choice within a packet. Two particular slots can still have equal traces. [Constant-packet geometry and incidence](WholeSquareHeronPacketIncidence.md#intersections-and-repeated-marks)

## A joint support estimate for the hard shell

Here is one sufficient estimate involving only two bottom cube conditions. Fix \(B\le Z<2B\), a raw threshold \(X\) for \(|D|\) and a gcd threshold \(M\), for example \(X=B^{12-\theta}\), \(M=B^\kappa\) with fixed small \(\theta,\kappa>0\). Define \(\mathcal L_B(X,M)\) to consist of the nonzero signed gaps \(L\) with the following simultaneous representations.

- Represent \(L=b^3-c^3\) and factor \(b=u_1v_1,\ c=u_2v_2\) into labelled positive integer roots below \(2B\). Fill the shared column by a positive integral pair \(u_0,v_0\) with the nonzero cube gap \(\Delta=v_1^3+v_2^3-u_1^3-u_2^3\). Put \(a=u_0v_0\) and let \(S\) be the resulting common row sum.
- Form the three bottom values \(w_j=S-u_j^3-v_j^3\). Require \(w_0,w_1\) to be cubes. Require all nine values, including \(w_2\), to be positive and distinct, with maximum in \([B^3,(2B)^3)\). The six known roots in the first two rows have gcd one. This is necessary for primitive full squares, since their common divisor cubed divides every bottom value.
- Impose the raw bound \(|D|\ge X\) using \(D=L^2+a^6-2a^3(b^3+c^3)\). Compute the nine product-cubes \(P_i^3\) as products of four integer values, and require \(\gcd(|D|,4P_i^3)\le M\) everywhere. This uses the predicted integer \(w_2\) directly. The criterion leaves its cubeness unspecified.

The predicted row has sum \(S\), so the Heron value used above is the common invariant on this entire value-table envelope. Row or column relabelling preserves the raw invariant and permutes the gcd conditions. Every physical grid in the shell can be represented in the envelope, using the choice of a nonzero gap and a bounded labelling factor. The single sufficient estimate is, for an absolute saving \(\eta>0\) in the stated threshold range,
\[
               |\mathcal L_B(X,M)|\ll_\varepsilon B^{4/3-\eta+\varepsilon}.
                                                                    \tag{1}
\]
Indeed the four divisor choices bound the grid count by \(O_\varepsilon(B^\varepsilon)|\mathcal L_B(X,M)|\). On the support of actual grids the label count and grid count agree up to this subpower factor. Any proof of (1) must incorporate a joint incidence of the product factorization, shared-column cube gap and transverse bottom conditions. The existing anchor bound gives \(B^{4/3+\varepsilon}\) for the envelope: in additive order move the omitted cell to the far corner, use the four visible opposite anchor roots and the two visible gap pairs. The bound is invariant under the finite change of labels. It supplies no saving in (1). [Existing anchor and gap count](WholeSquareRarityCount.md#bounds-for-the-eight-root-set)

## Why the quadratic field does not fold the pair count

With \(A=a^3,B_1=b^3,C=c^3\), let
\[
 \alpha=(t+\sqrt D)/2,\quad \beta=(t'+\sqrt D)/2,\quad
 \gamma=(B_1+C-A+\sqrt D)/2 .
\]
The full one-packet identities include \(\alpha+\bar\beta=A\), \(\alpha\beta=-A\bar\gamma\), and \(\alpha\bar\beta-\bar\alpha\beta=(C-B_1)\sqrt D\). In the large fundamental-discriminant range of the maximal-order gap argument, each mark class is nonzero and the two linked classes are independent. If the classes were proportional, the product with the appropriate conjugate would be a cube. The gap bound would force that product to be rational, giving either \(t=t'\) or \(t+t'=0\). Both are excluded for these linked slots. For \(D<0\) it suffices to have \(|D_K|>4\max((ab)(ac),ab,ac)\); for \(D>0\) the uniform \(D_K>16 Z^8\) suffices. Over \(\mathbb Q(\sqrt D,\mu_3)\) the two Cardano extensions then have compositum of degree nine. In particular a same-cubic-field multiplicity estimate cannot sum the linked pair in that range. [Global conjugate-gap thresholds](WholeSquareHeronClassGroup.md#a-lower-bound-in-the-maximal-quadratic-order) · [Cardano field dictionary](WholeSquareHeronFieldFibres.md#a-linear-class-group-bound-for-the-raw-mark-roster)

Even after specifying the two classes, the linked relation reads \(\lambda x^3+\bar\mu y^3=1\), where \(\lambda,\mu\) are the chosen Kummer representatives and \(x,y\) are the normalized unknowns divided by \(a\). This is a family of diagonal cubics. Their unrestricted rational-point counts may be infinite in positive rank. The integral factorization and transverse conditions in (1) are extra. The first moment of quadratic 3-torsion does not bound the number of ordered pairs of independent classes by a linear field weight. Even a higher moment would leave the incidence with the two bottom conditions and the large raw-\(D\) support. In the small fundamental-part case the scale in \(D=\delta s^2\) can vary at fixed \(K\), and the class gap can fail. The known rank-five condition in the near-maximum poor-gcd regime is a lower bound on marked Mordell–Weil rank. It cannot provide a uniform low-rank fibre for this diagonal equation. [Existing rank-five hypothesis and scope](WholeSquareHeronIntegralRank.md#near-maximum-raw-discriminant)

## A many-field family on the one-packet relaxation

Both signs admit \( \gg_\varepsilon B^{4-\varepsilon}\) distinct linked gaps with \(|D|\asymp B^{12}\), all three available gcds equal to one, and six distinct positive integer factors below \(2B\). This is a symbolic family of individual packets. It isolates the role of the row and column coupling.

Choose six distinct primes congruent to \(1\bmod5\), two in each prescribed pair of disjoint intervals of lengths comparable to \(B\), and form their pair products \(a,b,c\). For negative \(D\) all six intervals can lie in \((B,1.01B)\), with the product ranges of \(b,c\) separated. Then \(A,B_1,C\) are between \(B^6\) and \(4B^6/3\), giving \(D\le-2B^{12}/3\). For positive \(D\) take the pairs from \((B/8,B/7),(B/6,B/5)\), then \((B/4,B/3),(B/3,B/2)\), then \((B,9B/8),(5B/4,3B/2)\). The last cubed product dominates with \(4(A+B_1)<C\), so \(D\ge C^2/2\). These positive intervals can never give equal row sums for any orientation of the three columns. The cube difference in the last column exceeds the sum of the two possible cube differences in the first two columns.

In either sign \(D\equiv2\bmod5\) is nonsquare, and \(D\equiv1\bmod4\). For an odd prime dividing one pair product, \(D\) reduces to the square of the difference of the other two cubed products. Exclude equality of that difference modulo the prime. For any one of the six exclusions, fix the other five variables, including the modulus. The excluded final variable has at most three residue classes modulo a prime comparable to \(B\). Hence there are \(O(1)\) choices in its interval for each quintuple. The prime number theorem in the fixed progression leaves \(\gg B^6/(\log B)^6\) admissible tuples after subtracting \(O(B^5/(\log B)^5)\). All three mark gcds are one. All \(P\)'s are comparable to \(B^4\). Dividing by the at most \(O(B^2/(\log B)^2)\) choices of \(a\) and by the divisor bound for \(b,c\) at fixed gap gives the claimed distinct-gap count.

There are \(\gg B^2/(\log B)^2\) different quadratic fields in this family. For fixed \(a,b,K\), the ideal of the first norm factor has norm \((ab)^3\), giving only \(O(1)\) ideals since \(a,b\) together involve four distinct primes. For imaginary \(K\) the generators differ by finitely many units. For real \(K\) use the positive generator \(-\bar\alpha\), whose first embedding lies in a fixed-ratio interval comparable to \(B^6\). Two such generators of one ideal differ by a totally positive norm-one unit. A nontrivial such unit \(u>1\) has integer trace \(u+1/u\ge3\), bounding the number of generators in that interval by an absolute constant. The trace recovers \(c\) from \(a,b\). Each field therefore accounts for \(O(B^4/(\log B)^4)\) tuples. This family precludes a power-saving bound from the raw two-mark and one-packet conditions alone. [Prime number theorem in arithmetic progressions, Montgomery–Vaughan](https://doi.org/10.1017/CBO9780511618314) · [Quadratic norms and units](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

Lean checks the linked packet and quadratic norm identities, nonzero row-pair selection, the constant-packet gcd charge, the four-choice cardinality bound, the predicted margins, and the residue and sign algebra for the one-packet family. Prime counting, ideal counting and the use of (1) across the fixed relabellings are written arguments. [Lean](../lean/WholeSquareHeronLinkedTraces.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronLinkedTraces.kernel.log)
