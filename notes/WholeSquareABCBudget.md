# The ordinary abc budget of the six gaps

Use a positive sorted primitive full grid of integer roots and put \(h=\log Z\). There are three gaps \(D_{01},D_{12},D_{02}\) on each axis in the cube values, and each occurs on three lines. The two gap sums are \(D_{01}+D_{12}=D_{02}\), one per axis. In logarithmic form ordinary abc gives
\[
 \theta\log c \le \log\operatorname{rad}(abc)+K_\epsilon,\qquad
 \theta=(1+\epsilon)^{-1},
\]
for a primitive positive triple \(a+b=c\). The constant may be taken common for the twenty tests discussed here.

## Exact primitive triples and the cost of normalization

For one gap presentation \(A^3+D=B^3\), let \(g=\gcd(A,B)\) and write \(a=A/g,\ b=B/g,\ d=D/g^3\). The equality implies \(g^3\mid D\) and its quotient is the pairwise coprime triple \((a^3,d,b^3)\). In particular
\[
 3\theta\log b
 \ \le\ \log\operatorname{rad}(a)+\log\operatorname{rad}(b)
           +\log\operatorname{rad}(d)+K_\epsilon.
\]
Using the integers as radical bounds gives
\[
 3\theta(\log B-\log g)
 \ \le\ \log A+\log B+\log D-5\log g+K_\epsilon .
\]
Passing to the primitive triple costs \(3\theta\log g\) on the height side and gains \(5\log g\) on the crude radical side, a net improvement of \((5-3\theta)\log g\) in the slack. That crude estimate still follows from the integer gap bound \(d=(b-a)(b^2+ba+a^2)\ge b^2\), which gives \(abd\ge b^3\). An actual abc saving would have to use the normalized radicals themselves.

For either gap sum take \(s=\gcd(D_{01},D_{12})\) and \(d_{ij}=D_{ij}/s\). The normalized gap triple is pairwise coprime. Its abc test is
\[
 \theta(\log D_{02}-\log s)
 \ \le\ \sum_{ij\in\{01,12,02\}}\log\operatorname{rad}(d_{ij})+K_\epsilon .
\]
The crude radical bound loses \(3\log s\) on the right, and normalization costs \(\theta\log s\) on the left. The crude normalized comparison is automatic because \(d_{01}d_{12}d_{02}\ge d_{02}\). In both normalizations the actual radical must be formed after division, including at a prime whose depth survives the common factor. [Primitive triples and radical support in Lean](../lean/WholeSquareABCBudget.lean)

## A common recession profile for all twenty tests

Use slope in \(h\) and suppress bounded terms. The profile has all nine roots of size \(Z\), all six cube gaps of size \(Z^3\), and all eighteen \(g\)'s and both \(s\)'s of slope zero. Give the nine cell roots disjoint prime supports, each of squarefree mass \(h\). Give the six gaps disjoint prime supports, also disjoint from the cell supports, each of squarefree mass \(3h\). Fixed small primes may contribute bounded terms. At infinity these sizes are realized in the positive distinct real additive chamber, for example by scaling the value table with row offsets \((1,3,7)\) and column offsets \((0,10,30)\).

The growing supports use patterns allowed by the same full *local* cube equations. For a single-cell supporting type, take row offsets zero at the chosen row and \(1,2\) at the others. Take column offsets zero at the chosen column and \(4,8\) at the others. Perturb the common start by \(p^3\). For all primes splitting the cube roots of the fixed nonzero entries, away from the finite bad primes, the chosen cell has root depth one and every other cell and all gaps are units. For a single-gap supporting type, take zero offsets at both endpoints of the gap and offset one at the third. On the other axis use \(4,8,16\). Perturb the later endpoint by \(p\). There is exactly one gap of depth one, with all cells units. At primes splitting the residue cube roots and \(\zeta_3\), the three presentations use disjoint pairs, so their phase choices are independent. In each of three blocks of mass \(h\) for this gap designate a different presentation to have equal root residues. For that presentation the linear factor \(B-A\) takes the prime. For the other two the quadratic norm \(A^2+AB+B^2\) takes it. Each presentation therefore has the linear mass \(h\) and the quadratic mass \(2h\), as required by the comparably sized factors. This describes allowable local patterns and a common assignment of logarithmic masses. It supplies no sequence of global rational grids or finite-height counterexample.

For nonnegative weights on the tests, let \(W_e\) be the sum of the eighteen presentation weights and \(W_s\) the sum of the two gap-sum weights. The exact combined radical is the sum over primes of the mass \(\log p\) times the total weight of the tests in which that prime occurs. On this profile the two sides have slopes
\[
 3\theta(W_e+W_s)\qquad\text{and}\qquad 5W_e+9W_s,
\]
respectively. The slack is at least \(2W_e+6W_s\), even in the limiting calculation \(\theta=1\). With unit weights each cell radical occurs in four presentations, and each gap radical occurs in three presentations and one sum. The exact union mass is \(9h+18h=27h\). The total radical mass \(108h\) comes from weight four on that union, and the total height mass is \(60\theta h\). Dividing by four leaves \(15\theta h\) versus \(27h\). No reweighting can create a strict height margin in these normalized inequalities with this shared support accounting. The profile concerns their logarithmic relaxation, including the displayed local support and size constraints. It does not exclude other abc triples, stronger radical estimates for actual full grids, or a different global use of abc. [Checked counts and weighted recession](../lean/WholeSquareABCBudget.lean) · [A different conditional abc route](WholeSquareCyclotomicEffectivity.md#an-all-scale-height-criterion)

## S-units and the arrangement comparison

If all three terms of a primitive triple have support in a supplied finite \(S\), dividing by its largest term gives an effective two-variable \(S\)-unit equation. The gcd and the cubic factorization above leave variable primes in the normalized terms. The stronger fixed-core result needs support for just one Eisenstein factor, and its exact affine denominator still contains that factor's variable cube part. Neither reduction supplies a core-independent finite \(S\) or one of bounded primes for every grid. [Effective \(S\)-unit theorem in Calegari–Dimitrov–Tang](https://arxiv.org/html/2510.04156v1) · [One-phase fixed-core criterion](WholeSquareCorePhaseIntegrality.md)

The arrangement argument uses height \(h_{\rm val}=3h\) on the cube values. Its unconditional budget is \(\operatorname{radlog}(y)+B\le(7/2)h_{\rm val}\). The higher-dimensional truncated Vojta input would give \((4-\epsilon)h_{\rm val}\le\operatorname{radlog}(y)+B+O(1)\), yielding margin \(1/2-\epsilon\) only outside its proper exceptional locus. The exceptional set and the constant are unspecified. These twenty abc tests supply neither the arrangement lower bound nor control of that locus. Even an effective constant for ordinary abc would leave the recession calculation unchanged. [Arrangement height comparison](WholeSquareArrangementHeight.md#3-arithmetic-input-and-the-exceptional-locus)

Lean verifies the primitive reductions, disjoint radical support within a normalized cube triple, the elementary redundancy, and the common support counts and weighted inequality for all twenty tests. The logarithmic translation, local templates and comparison with Vojta are written arguments. No conjecture is a Lean axiom. [Lean](../lean/WholeSquareABCBudget.lean) · [Pinned audit](../evidence/WholeSquareABCBudget.kernel.log)
