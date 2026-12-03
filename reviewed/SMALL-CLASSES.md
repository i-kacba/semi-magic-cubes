# Sextic classes through 200

The census concerns signed sixth-power-free integers $d\ne0$ with $\lvert d\rvert\le200$. It allows every positive scaling parameter $v$ in $D=dv^6$. There are 394 representatives: among the 400 nonzero integers in the range, the six signed multiples of $2^6$ are removed.

| Step | Excluded at this step | Candidates left | Certificate |
| --- | ---: | ---: | --- |
| Exact rank intervals on the two rationally isogenous Mordell models. Rank zero excludes 168 classes. The uniform scalene theorem excludes all 190 rank-one classes. | 358 | 36 | [Rank rows](vectors/ranksieve/ranks.csv), [PARI driver](vectors/ranksieve/ranks.gp), [uniform rank-one proof](vectors/rankone/REPORT.md) |
| At $d=-44$ the rational cell Kummer image is zero. Any physical scalene line requires a nonzero difference of cell classes. | 1 | 35 | [Image proof](vectors/shapes/REPORT.md#5-ranks-and-sextic-classes), [witnesses](vectors/shapes/points.tsv), [additional witnesses](vectors/shapes/more.tsv), [verifier](vectors/shapes/images.py), [image rows](vectors/shapes/sextic.csv) |
| For the forced-zero-axis classes and class 117, apply the Fermat curve over each cubic line field and the relative-index sieve. | 23 | 12 | [Proof](vectors/zerorow/REPORT.md), [41 direction rows](vectors/zerorow/certificates.csv), [independent review](vectors/zerorow-review/REVIEW.md) |
| Exact points, additional relative-index constraints, and paired-line constraints exclude nine more classes. | 9 | 3 | [Proof](vectors/zerorow2/REPORT.md), [class rows](vectors/zerorow2/certificates.csv), [16 point coordinates](vectors/zerorow2/points.csv), [independent review](vectors/zerorow2-review/REVIEW.md) |

The computation of both full rational Kummer images uses the rank identity $r=a_E+a_F-\mathbf1_{d\in\mathbb Q^{\times2}}-\mathbf1_{-3d\in\mathbb Q^{\times2}}$. The supplied rational points give certified lower bounds on both dimensions, which sum to the required total. The 35-class list is also the endpoint of the earlier 116-class packet sieve, which used a written-geometric height cap. The current count uses the later uniform rank-one theorem in its place. [Earlier table](vectors/zeroaxis/sextic.csv) · [Scope of the earlier sieve](vectors/packet-review/REVIEW.md) · [Height-cap review](vectors/cap-review/REVIEW.md)

The 23 exclusions comprise six cases with rank zero on the fixed Fermat curve, sixteen relative-index cases, and all four directions of class 117. The next nine excluded classes are $-182,-157,-109,-107,-23,33,96,173,182$. The paired-line arguments compare two inequivalent Fermat lines with a common marked invariant. A unit directional derivative gives injectivity within a regular rank-one logarithm disk, which is essential in the equal-residue case. The genus-two point sets in the same report are separate results. [First exclusions](vectors/zerorow/REPORT.md) · [Paired-line proof](vectors/zerorow2/REPORT.md#2-a-two-line-sieve-with-a-rank-one-logarithm)

## The remaining classes

Let $Z=\max c_{ij}$ for a primitive positive square. The rows below describe necessary congruences in $E_d(\mathbb Q)/72E_d(\mathbb Q)$, up to permuting rows and transposing the additive grid. Each symbol denotes one constant row of residues. The points on the hypothetical grid are distinct where required by the grid identities, even when their residues coincide.

| Class and case | Row residues | Necessary size |
| --- | --- | ---: |
| 68, zero axis | $O,R,-R$ | $Z>10^{438}$ |
| 68, without a zero axis | $(-2B,-2A,-A-B)$ or its negative | $Z>10^{413}$ |
| 181 | $O,R,-R$ | $Z>10^{2453}$ |
| 199 | $O,R,-R$ | $Z>10^{4850}$ |

Here $A,B$ are the respective rational bases specified in the proof. For 68 the only remaining line direction is 4, with field polynomial $Y^3-6Y-10$. The two remaining cubic fields for 181 and 199 force triple-flex reductions at 7, with further local restrictions. The cell sieve retains boundary triples such as $(O,R,-R)$, and a point congruent to $O$ can be nonzero. These are restrictions on hypothetical squares. All three classes remain unresolved. [Proof and bases](vectors/lastthree/REPORT.md) · [Full sieve output](vectors/lastthree/certificate.txt) · [Height certificate](vectors/lastthree/heights.txt) · [Independent replay and limits](vectors/lastthree-review/REVIEW.md)

The Mordell–Weil rank inputs are recorded PARI/GP algebraic descent intervals. The cubic-field computations use unconditional class-group certification where a class group enters a rank upper bound. The relative-index and cell sieves use exact arithmetic. The journal-style proofs and the scripts retain their separate validation status.
