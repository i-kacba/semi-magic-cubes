# The exact tame support of the six-line splitting field

Use \(D=t_q^2-4P_q^3\) for the signed common Heron discriminant on a primitive positive grid with nine distinct roots, and \(Z\) for its largest root. The independently reviewed §8.4 gives qualitative finiteness for fixed rational square class of \(D\) and fixed finite six-defect support on this entire set. The earlier exceptional locus is absent from that theorem. The arithmetic question is whether the support below can grow. [Reviewed theorem](../reviewed/vectors/etale/REPORT.md#84-the-positive-shape-count-and-the-finiteness-theorem) · [Second referee](../reviewed/vectors/etale-review/REVIEW-section8.md)

Let \(O\) be the product of primes \(p\ge5\) with \(v_p(D)\) odd. For \(i=4,6\) let \(R_i=\prod_{p\in T_i,\ p\ge5}p\), using the exact four- and six-packet profiles. These sets of primes are disjoint. Put \(\mathcal B=OR_4R_6\). The precise rule at \(p\ge5\), with \(d_p=v_p(D)\bmod6\), is as follows.

- Digits \(1,3,5\) always contribute to \(O\) and never to the charged set.
- Digits \(2,4\) contribute exactly when the quadratic algebra of \(\sqrt D\) is split at \(p\) and some rectangle satisfies \(3v_p(P_q)>v_p(D)\). The exact profiles then assign the prime to \(T_4\) or \(T_6\).
- Digit zero contributes nothing.

Thus every even and uncharged prime can be discarded unconditionally. This includes all nonsplit primes with digit \(2\) or \(4\), all even-digit primes with nine unit roots even when split, and split nonunit primes at which the depth test fails. Primes \(2,3\) can be adjoined once to any support bound. Their valuations may affect the square class, the defect set and wild ramification, but there are only two such primes and finitely many square-class digits there. The real sign costs one extra bit. [Exact split tests and two packet profiles](WholeSquareLineDefectProfiles.md) · [Digit arithmetic in Lean](../lean/WholeSquareTameLineField.lean)

## Minimal field and discriminant

For each of the six lines let \(C_\ell\) be the cubic étale algebra of its three intersections with the Fermat cubic. Let \(L\) be their splitting-field compositum over \(\mathbb Q\). It is the minimal field containing two specified distinct intersection points on each line, since the elliptic sum recovers the third. The common quadratic resolvent is \(K'=\mathbb Q(\sqrt{-3D})\); this comes from the line discriminant, including transverse flexes by working with the projective intersection. Thus \(K'\subset L\), taking \(K'=\mathbb Q\) if the radicand is square. The subgroup over \(K'\) embeds in \(A_3^6\). Write its order \(3^r\). Over \(F=\mathbb Q(\sqrt D,\zeta_3)\), adjoining the line radicals has degree \(3^r\), since \(F/K'\) has degree at most two and is disjoint from the cubic extension. The six character directions span at most three by the reviewed relation. Thus \(r\le3\) and \(N=[L:\mathbb Q]\le54\). The six lines include at least five scalene ones. Each scalene line is irreducible by FLT3 and Cardano, and its rotation character remains nontrivial over \(F\) since \([F:\mathbb Q]\) is prime to three. Hence \(r>0\). [Cardano and the rank-three character group](../reviewed/vectors/etale/REPORT.md) · [Scalene lines](WholeSquareHeronScalene.md)

If \(K'\ne\mathbb Q\), the sign kernel is the unique index-two subgroup of \(\operatorname{Gal}(L/\mathbb Q)\). In the embedding into \(S_3^6\) a common odd element is a tuple of transpositions, so it acts by inversion on the sign kernel. Equivalently, any homomorphism to a group of order two kills the odd-order kernel. If \(K'=\mathbb Q\) there is no nontrivial quadratic subfield. Thus the abstract field \(L\) determines the square class of \(D\), including the case \([D]=[-3]\).

At \(p\ge5\), a prime of \(O\) has ramification index two in \(K'/\mathbb Q\). Its cubic classes have neutral valuation by the exact cell test. At a charged prime \(K'/\mathbb Q\) is unramified and the cubic inertia over \(F\) has order three. The relative base change \(F/K'\) has degree prime to three and preserves whether there is cubic ramification. At every other prime \(p\ge5\), both parts are unramified. The inertia index in the Galois field \(L/\mathbb Q\) is therefore respectively \(2,3,1\) at these three types. For a tame Galois field of degree \(N\) the local discriminant exponent is \(N(1-1/e_p)\), with \(e_p\) the inertia index. Writing \(\operatorname{rd}(L)=|\operatorname{Disc}L|^{1/N}\) gives the exact identity
\[
              \operatorname{rd}_{>3}(L)
                   = O^{1/2}(R_4R_6)^{2/3}.                    \tag{1}
\]
In particular the auxiliary Cardano field \(F\) need not be adjoined to the field whose discriminant is measured.

There is a complementary identity for the six cubic étale algebras. A transposition in the degree-three permutation representation has invariant codimension one. A three-cycle has invariant codimension two. Thus
\[
              \prod_\ell |\operatorname{Disc} C_\ell|_{>3}
                   =O^6 R_4^8 R_6^{12}.                        \tag{2}
\]
This holds also for a reducible line algebra. At a charged prime, four or six of the six inertia actions are three-cycles. A basis of at most three nontrivial rotation characters among the six lines suffices to generate \(L\) together with \(K'\) and to detect all the charged primes. In rank one, any charge activates every nontrivial line. Since at least five lines are scalene, \(T_4=\varnothing\) in rank one. If exactly five lines are scalene and the rank is one, the entire charged set is empty. [Finite permutation codimensions and profile costs in Lean](../lean/WholeSquareTameLineField.lean)

The omitted root-discriminant factors have a uniform explicit bound. At two, if there is a charge then \(D\) is a \(2\)-adic square, so the orientation base \(K'\) is locally unramified, since \(\mathbb Q_2(\zeta_3)\) is unramified. This gives exponent \(2/3\) in the root discriminant. Otherwise the cubic extension is unramified and a quadratic discriminant exponent is at most three, giving root-discriminant exponent at most \(3/2\). At three pass to \(LF\). The base \(F/\mathbb Q\) has local ramification index two at three: it contains \(\zeta_3\) and its inertia is cyclic and has exponent at most two in a tame multiquadratic extension. Its root-discriminant exponent is \(1/2\). For each nontrivial cubic Kummer character or its inverse choose a local integral radicand of valuation zero or one. The monogenic discriminant has valuation at most \(3v_{\mathfrak p}(3)+2=8\) in \(F_{\mathfrak p}\), so conductor-discriminant gives character conductor exponent at most four. The cubic compositum therefore adds at most \(2(1-3^{-r})\) to the root-discriminant exponent at three after taking the norm and dividing by \([LF:\mathbb Q]\). A subfield has no larger prime contribution to its root discriminant, by transitivity of discriminants. With \(C=2^{3/2}3^{5/2}\) it follows that
\[
          \mathcal B^{1/2}\ \le\ \operatorname{rd}(L)\
                      \le\ C\mathcal B^{2/3}.                    \tag{3}
\]
[Prior wild estimate over the Kummer base](WholeSquareLineDefectProfiles.md#quantitative-budgets-and-the-remaining-estimate) · [Power comparisons in Lean](../lean/WholeSquareTameLineField.lean)

## What the actual aggregate budgets bound

The earlier divisibilities on the same integral grid give
\[
 R_4^8R_6^{12}\mid\prod_q G_q,\qquad
 E_6\mid\Delta,\qquad R_6^6\mid W,\qquad O(E_4E_6)^2\mid |D|,
 \quad G_q=\gcd(|D|,4P_q^3).
\]
Here \(E_i\) replaces each \(p\) of \(R_i\) by \(p^{v_p(D)/2}\), \(W\) is the nine-root product, and \(\Delta\) is the six additive gap product. The last divisibility follows from disjoint prime support and retains the full even depth. From (1),
\[
 \operatorname{rd}(L)
 \ \le\ C\,\frac{\sqrt{|D|}}{(R_4R_6)^{1/3}}
 \ \ll\ \frac{Z^6}{(R_4R_6)^{1/3}} .
 \tag{4}
\]
On a family with \(\max_qG_q\le M\) the sharper comparison is
\(\operatorname{rd}(L)\le C\,O^{1/2}M^{3/4}R_6^{-1/3}\).
These are height-dependent bounds. With a fixed square class and uniformly bounded \(G_q\), they do give a finite field menu. A bound on the \(G_q\)'s alone gives no bound on \(O\). Even a fixed square class with \(T_4=\varnothing\) leaves the growing allowance \(R_6\le Z^{3/2}\), now charged to actual axial gaps. [Previous product budgets](WholeSquareLineDefectProfiles.md#quantitative-budgets-and-the-remaining-estimate) · [Raw budget in Lean](../lean/WholeSquareTameLineField.lean)

The lack of coercivity of these budgets can be checked separately for the three allowed tame inertia types.

- On the smooth all-unit Heron boundary, at every sufficiently large prime one can prescribe \(v_p(D)>0\) and its leading unit. This is the existing geometrically integral boundary, with a smooth unit point over \(\mathbb F_p\) and Hensel at a unit derivative. All nine roots remain units. At odd depth the prime is retained in \(O\) although every \(G_q\) is a unit. The budgets restrict that contribution only by \(p^{v_p(D)}\le |D|\ll Z^{12}\). At depth two or four the same construction allows a square or a nonsquare leading unit. It realizes both unit-root split and unit-root nonsplit uncharged primes. In either case all six line algebras are unramified there, with an unramified residue extension still possible. Such a prime can therefore be genuinely present in the sextic class while absent from (1).
- For \(T_4\), use the one-zero boundary in the original value chart. Set \(S=1\), let \(a\) be the northwest value, set the other values on its row and column by \(b=\alpha,\ c=1-\beta\), and take the southeast entry of this block to be \(d=(1-\alpha)\beta+\epsilon\). Choose rational \(\alpha,\beta,1-\alpha,1-\beta\) all nonzero. At \(a=\epsilon=0\) the remaining eight boundary values are nonzero and the two nonzero pair products \(B,C\) coincide. At primes splitting in a fixed normal field containing the cube roots of those eight values, use \(a=p^{3m}\), \(\epsilon=p^k\) with \(0<2k<3m\) and \(3\nmid k\). The identity \(B-C=(1-a)\epsilon+a\alpha\beta\) gives depth \(k\). The vanishing product has depth \(3m\) in cube values, so \(v_p(D)=2k\) and \(D\) is a local square. Away from the pivot, the same unit cubes lift. The two retained row pairs and the two retained column pairs through the pivot are active and the other packets have all unit products. This gives the four-packet profile at arbitrarily large primes, with \(m=k=1\) already sufficient at odd primes. One may require these primes to split in any specified quadratic field by enlarging the fixed normal field. [Single-zero boundary](WholeSquareHeronBoundary.md#smaller-strata-and-all-rational-boundary-points) · [Linear specialization in Lean](../lean/WholeSquareTameLineField.lean)
- For \(T_6\), the existing permutation circulation gives the six-packet profile at every large odd prime, with \(m=1,k=4\) already sufficient. The six off-diagonal root depths are one. The six charged marks have product depth three and the three neutral marks have depth two. The exact local allocations are \(v_p(D)=8\), \(v_p(W)=6\), \(v_p(G_q)=8\) on the charged marks and \(6\) on the neutral marks, and \(v_p(\Delta_{\rm assigned})=4\). They meet both orthogonal packet constraints and all the displayed budgets. [Permutation local construction and axial charge](WholeSquareLineDefectProfiles.md)

These are local full-cube constructions. They can be imposed at any fixed finite list of appropriate places by approximation in the rational *value* chart, together with a positive distinct real shape. Requiring a fixed local square class at the selected primes is possible for the charged patterns at primes splitting in it. A common global square class and simultaneous rational cube roots are further conditions. Equivalently, in the numerical relaxation consisting of the displayed aggregate budgets, one can allocate a single arbitrarily large \(p\) with the fixed exponents just given, leave the other support buckets empty, and increase \(Z\) to meet the height allowances. The inequalities impose no absolute cap in that relaxation. This identifies the missing use of a simultaneous rational cube lift and does not give a sequence of actual primitive cube grids.

## Exact criterion and effectivity

For the set of actual primitive nine-distinct grids, bounding \(\mathcal B\), bounding the largest prime in its support, and bounding \(|\operatorname{Disc}L|\) are equivalent by (3), the squarefreeness of \(\mathcal B\) and \(N\le54\). Bounded discriminant is equivalent to a finite menu of the minimal fields \(L\) by Hermite–Minkowski. A bound on \(\mathcal B\) supplies the finite square-class menu and the finite line-defect support for §8.4 directly. Conversely a finite set of grids, or a finite joint menu of the two §8.4 parameters, forces bounded \(\mathcal B\). This is the exact remaining arithmetic target for that criterion.

A finite sextic-class menu or a fixed support for all primes dividing \(D\) is sufficient. Neither support equals the arithmetic support of the minimal fields. The discarded even primes on the unit-root charts illustrate the difference. Strict weakness on the full set of rational cube grids would be a separate claim: once that set is finite both kinds of menus exist. Conversely bounded \(T_4\cup T_6\) alone leaves the odd square-class primes free. A fixed quadratic field alone leaves the charged primes free in the local analysis.

Even an explicit field discriminant bound would at this stage give a field menu and a qualitative finiteness result via §8.4. The finiteness theorem and the separate cardinal bounds of §8.5 do not supply a computable bound on the largest primitive root from that menu. That requires an effective height bound on the finitely many admissible fibers or another effective reduction.

Lean checks the local digit arithmetic, the degree-three permutation codimensions, the six-profile count, the rank-one numerical consequence, the tame power comparisons and the single-zero direction identity. The number-field construction, local ramification and conductor-discriminant calculations, and the application of the reviewed theorem are written arguments. [Pinned audit](../evidence/WholeSquareTameLineField.kernel.log)
