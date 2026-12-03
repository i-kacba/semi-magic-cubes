# Quadratic class capacity and the one-read cancellation bound

Let \(Z\) be the largest root of a primitive positive distinct integral grid. Use the common signed Heron invariant \(D=-J\), the rectangle product \(P_i>0\), and the signed trace \(t_i\) with \(t_i^2-D=4P_i^3\). Write \(D=\delta s^2=d u^6\), where \(\delta\) is signed squarefree, \(s\ge1\), and \(d\) is signed sixth-power-free. Put \(U=\max_i P_i\le Z^4\), \(G_i=\gcd(|D|,4P_i^3)\), and let \(H_i\) be the ordinary multiplicative height of \(t_i^2/D\). The exact one-read criterion is taken from the pinned quotient module. [One read and finite menu](WholeSquareHeronSingleQuotient.md)

## A square-part requirement at all nine positions

For every grid and every position,
\[
               G_i\mid s^3,\qquad
 H_i\ge\operatorname{den}(t_i^2/D)\ge\frac{|\delta|}{s}
       =\frac{|\delta|^{3/2}}{\sqrt{|D|}}
       \ge\frac{|\delta|^{3/2}}{\sqrt3\,Z^6}.                       \tag{1}
\]
Indeed if \(p\mid G_i\), then \(p\mid t_i\) and \(p^2\mid4P_i^3\). For odd \(p\) the latter holds since \(p\mid P_i\), and at two it holds from the factor four. Hence \(p^2\mid D\). At depth \(b=v_p(D)\ge2\), the cancellation is at most \(b\le3\lfloor b/2\rfloor\). This gives the divisibility. The raw size bound \(|D|\le3Z^{12}\) follows from the Heron quadratic in the three cubed pair products, each in \([0,Z^6]\). The signed trace has \(|t_i|\le2Z^6\).

For every odd \(p\) with sextic digit \(e_p=v_p(D)\bmod6\in\{1,5\}\), its cancellation depth is a multiple of six. In fact \(a=3v_p(P_i)\) and \(b=v_p(D)\) differ, so \(\min(a,b)\) is even by the square identity. Since \(b\) is odd, this gives \(a<b\) and \(6\mid a\). Thus
\[
           \prod_{\substack{p\ {\rm odd}\\e_p\in\{1,5\}}}p^{e_p}
             \ \mid\ \operatorname{den}(t_i^2/D)
                 \qquad \text{for all nine }i .                  \tag{2}
\]
This retains residual digits even when \(u\) is large. In particular squarefree raw \(D\) gives \(G_i=1\) at every position. [Existing split and nonsplit digit rules](WholeSquareHeronSexticMenu.md) · [Cancellation and physical transfer in Lean](../lean/WholeSquareHeronClassGroup.lean)

A single reading with \(H_i\le B\) requires \(s\ge(|D|/B)^{1/3}\), \(|\delta|\le 3^{1/3}B^{2/3}Z^4\), and the divisor in (2) at most \(B\). If \(|D|\ge cZ^{12}\), all real ratios satisfy \(|t_i^2/D|\le4/c\). In that chamber simultaneous poor gcds, \(\max_i G_i\le M\), still give \(H_i\ge cZ^{12}/M\) everywhere. The weaker packing conditions \(|D|\ge Z^{12-1/100}\) and \(\max_i G_i\le Z^{1/100}\) give \(H_i\ge Z^{12-2/100}\). An upper bound for the real ratios in the comparable-size chamber supplies no finite cancellation. [Existing rank-five test and its raw hypotheses](WholeSquareHeronIntegralRank.md#near-maximum-raw-discriminant)

## A lower bound in the maximal quadratic order

Assume \(K=\mathbb Q(\sqrt{\delta})\) is quadratic, and let \(D_K\) be its fundamental discriminant. Put
\[
 \alpha_i=(t_i+s\sqrt{\delta})/2,\qquad
 V=\langle [\alpha_i]\rangle_{\mathbb F_3}\subset K^\times/K^{\times3}.
\]
The trace and norm are \(t_i\) and \(P_i^3\), so \(\alpha_i\) is an algebraic integer. The six packet laws give zero class sums in the three rows and three columns, hence \(\dim V\le4\).

**If \(D<0\) and \(|D_K|>4U^2\), or if \(D>0\) and \(D_K>16 Z^8\), then all nine signed classes are distinct and nonzero. In particular \(\dim V\ge3\).** Neither condition assumes raw-order primitivity, disjoint supports, or an auxiliary resolvent-discriminant threshold.

To prove this, if a product of one or two norm factors, allowing conjugates, is \(\beta^3\) for \(\beta\in K\), then \(\beta\in\mathcal O_K\) by integrality. If \(\beta\notin\mathbb Q\), its conjugate gap is at least \(\sqrt{|D_K|}\). In detail \(\beta-\bar\beta=k\sqrt{\delta}\) initially with \(k\in\mathbb Q\). Its square is \(\operatorname{Tr}(\beta)^2-4N(\beta)\in\mathbb Z\), so clearing the reduced denominator of \(k\) and using squarefreeness gives \(k\in\mathbb Z\). If \(\delta\not\equiv1\bmod4\), the same equation modulo four forces \(k\) even. These are precisely the two fundamental discriminant conventions. Over the imaginary field \(|\alpha_i|=P_i^{3/2}\), so \(|\beta-\bar\beta|\le2U\) for two factors and at most \(2\sqrt U\) for one. Over the real field both embeddings of every factor are bounded in magnitude by \(2Z^6\), so both embeddings of \(\beta\) are bounded by \(2Z^4\) for two factors. This proves that any such cube must be rational under the stated thresholds.

No single \(\alpha_i\) is rational. Equality of two classes makes \(\alpha_i\bar\alpha_j\) a cube, since \(\alpha_j\bar\alpha_j=P_j^3\). The difference from its conjugate is \((t_j-t_i)\sqrt D/2\), so equality of classes forces equality of traces. Inverse classes likewise force \(t_i+t_j=0\). Off-axis equality of traces is excluded by physical incidence. If two classes on one line agree, its zero sum in exponent three makes all three classes agree, hence all traces equal \(t\), and the packet trace identity gives \(D=-3t^2\). This contradicts either field-discriminant threshold. The nine classes are thus distinct as signed elements. A two-dimensional ternary space contains only eight nonzero elements. The use of signed distinctness permits inverses in different rows and columns. [Six cube products and their class relations](WholeSquareUnitaryMordellLedger.md#what-the-row-and-column-sums-give-on-the-elliptic-curve) · [Physical trace incidence](WholeSquareHeronPacketIncidence.md#intersections-and-repeated-marks)

## Charged split primes and the actual gcds

Let \(T\) consist of rational split primes at which one of the nine factors has a nonzero valuation modulo three, using either place above the prime. Let \(r_T\) be the rank of the resulting valuation map on \(V\). At a nonsplit prime the cubic norm forces the prime ideal order to be a multiple of three. At a split prime the two orders add to \(3v_p(P_i)\). If one order is nonzero modulo three, the orders differ and the lower is \(v_p(\sqrt D)\). Hence \(b_p=v_p(D)\) is even, \(b_p\bmod 6\in\{2,4\}\), and \(3v_p(P_i)>b_p\) at that position. The argument includes two if it splits. Conjugate orders are negatives modulo three, so a rational split prime contributes one valuation coordinate.

On the valuation kernel the principal ideal is a cube in the maximal order. Taking its ideal cube root and passing to classes gives a map into \(\operatorname{Cl}(K)[3]\). Its kernel consists of unit classes, of dimension zero for imaginary \(K\ne\mathbb Q(\sqrt{-3})\) and at most one for real \(K\) by the unit theorem. Combining the existing exact sequence with the preceding lower bound gives, under either threshold,
\[
       r_3(\operatorname{Cl}(K))+r_T+\mathbf 1_{D>0}\ \ge\ 3.
                                                                    \tag{3}
\]
Here \(r_T\le |T|\). Set \(D_T=\prod_{p\in T}p^{b_p}\). Each nonzero valuation matrix has zero row and column sums and therefore at least four nonzero positions. Each of those positions pays the entire exponent \(b_p\) in its \(G_i\). Consequently
\[
       D_T^4\mid\prod_{i=1}^{9}G_i,\qquad
       \max_i G_i\ge D_T^{4/9},\qquad
       \min_i H_i\le 4Z^{12}/D_T^{4/9}.                            \tag{4}
\]
In a simultaneously poor-gcd configuration with every \(G_i\le M\), (4) restricts \(D_T\le M^{9/4}\) and \(\prod_{p\in T}p\le M^{9/8}\). The proof pays full depth, including repeated prime powers. The averaging in (4) gives one actual rectangle but does not force the primes outside \(T\) into its gcd. [Split valuation budget and four nonzero entries](../lean/WholeSquareUnitaryMordellLedger.lean) · [Quadratic ideals and units](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

## Comparison with the independent review

- **Forms, §§3–5.** The clean branch uses primitive invertible ideal roots in the possibly nonmaximal order \(\mathcal O_D\), with \(\gcd(P_i,t_i)=1\) at every mark, and obtains imaginary \(\operatorname{Pic}(\mathcal O_D)\) 3-rank at least three for \(4U^2<|D|\). For fundamental negative \(D\) this already gives the rank-three conclusion on the same size range. Its maximal-order exact sequence is also already available. On the unclean imaginary branch its distinct-cubic-field argument additionally assumes \(D_{\mathbb Q(\sqrt{-3D})}>108U^2\). The signed-class argument above gives \(\dim V\ge3\) from \(|D_K|>4U^2\) alone. For real nonsplit \(K\) it gives a regulator-independent threshold using bounds at both embeddings of the actual elements. The real unit term in (3) remains. [Forms report](../reviewed/vectors/forms/REPORT.md)
- **Physics, §1.** The phase argument gives the negative no-defect obstruction \(3\mid h_K\) without an archimedean threshold and separately excludes the listed fixed angle classes. The rank-three statement here is conditional on the size of the maximal-order discriminant. For squarefree raw positive \(D>16Z^8\), \(T=\varnothing\) and (3) requires \(9\mid h_K\). For squarefree raw negative \(D\) the corresponding \(27\mid h_K\) under \(4U^2<|D|\) is already covered by Forms. [Physics report](../reviewed/vectors/physics/REPORT.md)

These refinements apply to actual global elements. The earlier neutral adelic systems permit all-unit primes of \(D\) and deliberately vary their local elements and scale. The quadratic lattice gap concerns one algebraic integer and its two global embeddings. The S-unit argument at fixed support requires a support bound, and the weighted orthogonal lift supplies rectangle norms with moving weights. The Cayley graph argument controls real ratios; the extraction cofactor controls a different denominator. Equations (1)–(4) identify the relevant cancellation and class costs on the common Heron discriminant. [Joint Selmer profiles](WholeSquareHeronJointSelmer.md) · [Fixed-support integral methods](WholeSquareUnitaryScale.md#effective-scope-at-fixed-j) · [Weighted unitary descent](WholeSquareUnitaryDescent.md) · [Real cycles](WholeSquareHeronRealCycle.md) · [Cofactor scope](WholeSquareRarityHeronCofactor.md)

## Residual and verification scope

On a nonsplit family with \(|\delta|\ge c Z^{8+\eta}\), \(\eta>0\), and \(r_3(\operatorname{Cl}(K))+r_T+\mathbf1_{D>0}\le2\), (3) bounds \(Z\le(C/c)^{1/\eta}\), with \(C=4\) for negative \(D\) and \(C=16\) for positive \(D\). It also bounds \(|d|\le3(C/c)^{12/\eta}\) on that family. Large-capacity quadratic fields remain possible under these inequalities. In the large-square-part branch the exact class has \(d=\delta\,\operatorname{cf}_3(s)^2\), where \(\operatorname{cf}_3\) reduces each exponent modulo three. Growth of \(s\) gives no upper bound for \(\operatorname{cf}_3(s)\), and (4) leaves the uncharged part of \(D\) free, including even sextic digits at primes with no contributing split valuation. These are the remaining global inputs to a uniform one-read bound or finite class list.

The pinned Lean checks cover the real size inequalities, the signed products, the integer gap inequalities and discriminant congruence, the packet injection given the physical trace conditions, the ternary cardinality, the full-depth charge, and the cancellation floor applied to the physical quotient. Quadratic integrality, the ideal-class exact sequence, and the assembly of the displayed arithmetic implications are written arguments using the cited inputs. [Lean](../lean/WholeSquareHeronClassGroup.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronClassGroup.kernel.log)
