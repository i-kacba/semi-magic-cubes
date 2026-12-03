# Two shifts of one primitive line and effective reconstruction

Let \((a,b,c)\) be a marked positive primitive row of a sorted additive grid, with \(a<b<c=X\). Write \(d\) for the physical row content, \(Z\) for the largest physical root, and \(H=b^3-a^3,\ K=c^3-a^3\). A column is treated by transposition. After dividing the entire grid by \(d\), the two other rows have starts \(s,t\) in
\[
\{T>0:T,\ T+H,\ T+K\text{ are rational cubes}\}.
\]
Their shifts from the marked row are \(s-a^3,t-a^3\). Subtracting these integers leaves the two denominators unchanged.

## Exact contribution of the difference

Put \(A=\operatorname{den}(s), B=\operatorname{den}(t), C=\operatorname{den}(t-s)\). The original width identity gives \(d^3=\operatorname{lcm}(A,B)\), since the width per translated row is the denominator of its first root. Rational subtraction and addition show that all three pairwise denominator lcms are equal. Hence
\[
d^3=\operatorname{lcm}\bigl(\gcd(A,B),C\bigr),
\qquad
Z^2<X^3\operatorname{lcm}\bigl(\gcd(A,B),C\bigr).
\]
At a prime where \(A,B\) have different depths, \(C\) has the larger depth. The equal-depth case can lose all the shared power. An upper bound \(A,B\le M\) gives \(Z<X^2 M\) through the same inequality. These statements apply in all three possible positions of the marked row. [Existing width reconstruction](../lean/WholeSquareSingleLineHeight.lean) · [Lean](../lean/WholeSquareTwoShiftEffectivity.lean)

For fixed \(a,b,c\), subtracting the \(j\)-th shifted cubes gives the same \(t-s\) at each of the three positions. This holds for every pair of points on the fixed shift curve. Thus the rational incidence condition is the product of two copies of \(C_{H,K}\) restricted to starts unequal to each other and to the mark. Positivity and the rational cube progression theorem already give disjoint rows for three different starts. The difference identity is automatic on the product. [Rational cube progressions and three-start equivalence](../lean/ThreeRationalTranslates.lean)

## An explicit bound with a fixed set of denominator primes

Suppose \(Q\ge1\) and every prime dividing \(d\) divides \(Q\). By the exact lcm formula this is equivalent to the two factors \(\gcd(A,B)\) and \(C\) having their primes in \(Q\). Let \(s_Q=1+\omega(Q)\), and let \(S\) consist of those primes and the real place. For either translated row \(x,y,z\), the rational numbers \(T=x^3\), \(Y=xyz\) are \(S\)-integral and satisfy
\[
F(T)=Y^3,\qquad F(T)=T(T+H)(T+K).
\]
This choice of the cubic product retains the denominator-prime support of the roots. \(F\) is monic and separable since \(0<H<K\). The coefficient magnitudes are bounded by \(X^6\) for \(X\ge3\), so the coefficient height in Bérczes–Evertse–Győry is at most \(6\log X\). In Theorem 2.1, equation (2.4), take \(m=n=3\), field \(\mathbb Q\), coefficient multiplier 1, and \(Q_S=\prod_{p\mid Q}p\le Q\). This gives
\[
h(T)\le N=(18s_Q)^{10206s_Q}Q^{243}X^{11664}.
\]
Here \(h\) is the absolute logarithmic height. Thus \(A,B\le 3^N\), and reconstruction yields the explicit bound
\[
\boxed{Z<X^2\,3^{(18s_Q)^{10206s_Q}Q^{243}X^{11664}}.}
\]
The proof in Lean takes the displayed denominator consequence of (2.4) as the named premise `BEGDenominator`. The support hypothesis has no bound on exponents or on the number of primes in \(Q\). A computable choice of \(Q\) depending only on \(X\) would make this a bound in \(X\) alone. [Bérczes–Evertse–Győry, Theorem 2.1](https://arxiv.org/html/1301.7168v1#S2) · [Lean transfer](../lean/WholeSquareTwoShiftEffectivity.lean)

## Why the exact difference leaves an uncontrolled component

At any prime \(p\), take \(q=p^{-n}\) with \(n\ge1\) and fix an integer \(\delta\). The two shifts \(q^3\) and \(q^3+\delta\) lift to complete rows over \(\mathbb Q_p\) for **every** marked integral triple. Indeed adding any \(p\)-integral offset to the cube of a nonintegral element preserves local cubeness. The root norm is exactly \(\lVert q\rVert_p=p^n\) in both rows because the integral offset has smaller norm than \(q^3\). Their difference is the same \(\delta\) at all three columns. Thus the entire denominator depth \(3n\) of each start can lie in the overlap, while the difference denominator is 1. This uses all six shifted roots at once, including at 3. Multiplication by \(p^n\) makes the selected row have depth at least \(n\) and the other six roots units, so local primitivity is compatible with every depth. One can choose \(\delta=7(X+1)^3\), a positive difference of two integral cubes independent of \(p,n\). [Local cube lifting](../lean/LocalCubeBases.lean) · [Checked joint local model](../lean/WholeSquareTwoShiftEffectivity.lean)

The same \(q\) can be chosen with negative valuations of arbitrary depths at any prescribed finite collection of primes. When two rational reference translates are already known, a finite set of additional congruence checks can also be preserved. Perturb both starts by \((\eta/\ell^n)^3\) for a new prime \(\ell\). Choose \(\eta\) highly divisible at the test primes and prime to \(\ell\), then take \(n\) large. Hensel at the two reference triples preserves their cubeness at the test primes. At \(\ell\), outside their denominators, both perturbed starts are cubes after every required integral offset by the nonintegral lifting lemma. The difference remains the original difference of the two reference starts. Simultaneous rational lifting remains the global condition.

The earlier bound \((RZ)^2<9X^4J^3S\) keeps the nonsplit overlap \(R\), full split part \(J\), and split overlap \(S\) of the row scale. Here \(\gcd(A,B)=(RS)^3\). The place-by-place selection of equal depths can therefore put a prime in the same overlap that survives the earlier height estimates. The transverse bound combines two marked line heights and two overlaps. Its hypotheses provide no upper bound from the height of one marked line. [Joint one-line and transverse comparison](WholeSquareOneLineHeight.md) · [Two-point terminal bounds](WholeSquareRungeTerminal.md)

## Scope of effectivity

For a given primitive marked line and a supplied second distinct positive start, an effective bound solely in \(X\) would give a finite decision procedure for a third positive start. Every further start completes the two known starts to nine distinct cubes. After ordering and clearing denominators the table has a primitive integer representative with the **same** marked primitive line. For a finite search, enumerate integer grids up to the purported bound and test whether a normalized table contains the two prescribed starts and a third. Equivalently, on each such table the root denominators in units of \(d\) divide \(d\le Z\), and the root numerators are at most \(Z\). [Three-start theorem](../lean/ThreeRationalTranslates.lean) · [Marked reconstruction](../lean/WholeSquareTwoShiftEffectivity.lean)

The existing `ShiftFiniteness` uses Faltings on a genus-two quotient. The genus-ten curve has four elliptic and three genus-two Jacobian factors. The existing rank audit excludes the strict Demjanenko–Manin rank inequality on the four-distinct-cube-class locus with two positive lifts, and excludes ordinary Chabauty on full-grid axes of good reduction at five. The quadratic Chabauty window there needs certified rank at most 15 in the stated distinct-factor regime and additional finite-index and height data. The rank conditions remain open uniformly for the fibers in this reduction. [Existing Faltings reduction](WholeSquareProjectiveUniform.md) · [Rank audit and its hypotheses](WholeSquareGenusTenDemjanenko.md) · [Explicit Demjanenko–Manin](https://arxiv.org/abs/1609.04615) · [Quadratic Chabauty](https://arxiv.org/abs/1601.00388)

For the explicit sextic \(V^2=U^6-2(H+K)U^3+L^2\) with \(L=K-H\), the elliptic involution \((U,V)\mapsto(\eta/U,LV/U^3)\) uses \(\eta^3=L^2\), as substitution shows. Here \(L\) is a noncube by Fermat at exponent three for the positive pair \(b,c\), so this involution is defined over a cubic extension. The rank-two bielliptic algorithm over \(\mathbb Q\) requires a bielliptic model over \(\mathbb Q\) and rank certification. The number-field extension of quadratic Chabauty uses Mordell–Weil ranks and \(p\)-adic height equations over the point field. None of these requirements follows from knowing \(X\) and two positive starts. [Rational bielliptic rank-two computations](https://arxiv.org/abs/2212.11635) · [Number-field method](https://arxiv.org/abs/1910.04653)

The missing input is a global effective bound for the union of supports of \(C\) and the shared part \(\gcd(A,B)\), or an effective rational-point estimate on the lifted pair with unrestricted denominators. [Pinned arithmetic and local model](../evidence/WholeSquareTwoShiftEffectivity.kernel.log)
