# Cube-free common levels and the six diagonal surfaces

Write the common sum of a positive primitive square as \(T=c k^3\), with \(c\) cube-free. The six original lines give points \([x:y:z:k]\) on
\[
 X_c\colon x^3+y^3+z^3=cw^3.
\]
Their affine coordinates after dividing by \(k\) agree at nine prescribed crossings. At \(k=1\) every line content and every crossing gcd of line denominators is one. The high-excess Hesse branch \(Q>Z^3\) gives \(c\in\{1,2\}\) under its extra hypothesis. The discussion here concerns all levels and all choices of contents. [Line denominators](WholeSquareLineSectionDenominators.md) · [Hesse scope](WholeSquareXiaoHesseFermat.md)

## Picard and Brauer groups as the level varies

For a noncube \(c>0\), let \(F=\mathbb Q(\zeta_3)\), \(\theta=\sqrt[3]c\), and \(L=F(\theta)\). The 27 geometric lines of \(X_c\) come from the three pairings of its four homogeneous coordinates. For example, one pairing has equations
\[
 x=-\zeta_3^i y,\qquad z=\zeta_3^j\theta w .
\]
The other two pairings exchange the roles of the first three coordinates. The splitting field is \(L\) and the permutation action of its \(S_3\) on the lines is the same for every noncube \(c\). Over \(F\) the three lines for fixed \(i\) form one orbit whose sum is a hyperplane section. This happens in all three pairings. Since the lines generate the rank-seven geometric Picard lattice, the invariants over \(F\) have rank one. The hyperplane class \(H\) is primitive since it has intersection number one with a line. Thus the invariants over \(F\) and over \(\mathbb Q\) are both \(\mathbb ZH\). [Uematsu, §3 and Proposition 3.1](https://arxiv.org/html/1412.0087)

Over \(F\) Manin's two independent classes modulo constants are the cubic symbols with first entry \(-c\) and second entries \((x+\zeta_3 y)/(x+y)\) and \((x+z)/(x+y)\). Conjugation changes the choice of primitive cube root of unity, so it negates the second class. For the first class, the product of its second entry with the conjugate is \((c w^3-z^3)/(x+y)^3\), a norm from \(L\), which cancels this sign. Hence the invariant group of the two classes is \(\mathbb Z/3\). The surface is geometrically rational, so its geometric Brauer group is zero. Hochschild–Serre injects the arithmetic quotient into the first cohomology of the Picard lattice. Restriction at the index-two subgroup has trivial kernel because \(H^1(C_2,\mathbb ZH)=0\), and the invariants in \(H^1(C_3,\operatorname{Pic}\overline X_c)\) have no obstruction in \(H^2(C_2,\mathbb ZH)=\mathbb Z/2\). The corestriction of the first generator has nonzero restriction, twice that generator. Thus \(\operatorname{Br}(X_c)/\operatorname{Br}(\mathbb Q)\cong\mathbb Z/3\). Its order has no dependence on the primes of \(c\). [Manin's generators as stated by Uematsu](https://arxiv.org/html/1412.0087#S1)

The arithmetic locations of the local tests still vary. At every \(p\ne3\) dividing a cube-free \(c\), the real cubic field \(\mathbb Q(\theta)\) is totally ramified locally, since \(v_p(\theta)=1/3\) or \(2/3\). The tame discriminant contribution is \(p^2\). In particular a bound on the possible discriminants of these fields would bound \(c\), with \(c\le9|\operatorname{disc}\mathbb Q(\theta)|\). The degree and Picard module alone leave this discriminant unbounded. The cube-free coefficient \(c=1\) gives one fixed surface.

## Integral adeles with the exact level and all nine crossings

For any distinct positive integer triple \((a,b,a+b)\) with
\[
 c=a^3+b^3+(a+b)^3
\]
cube-free, put its cyclic Latin arrangement on the six original lines. This gives a rational point of the incidence variety at level \(c\), with \(w=1\) on all six surfaces. Each line is primitive by cube-freeness. Local deformation gives **one integral adelic grid at the same level** with nine distinct roots in every completion and positive roots at infinity, orthogonal to the entire Brauer group of the product \(X_c^6\).

Here are the local and almost-everywhere steps. In cube values, the fixed-level incidence has four free affine parameters:
\[
 \begin{pmatrix}
 x&y&c-x-y\\
 u&v&c-u-v\\
 c-x-u&c-y-v&x+y+u+v-c
 \end{pmatrix}.
\]
Every fixed-level value table occurs in this chart. The nine coordinate forms have distinct nonempty linear supports with coefficients \(\pm1\), so their zero hyperplanes are distinct in every characteristic. Over an algebraic closure of characteristic different from three, valuation at each private hyperplane proves independence of the nine forms modulo cubes. Adjoining their roots gives a geometrically integral degree-\(3^9\) cover of this affine space, étale where the values are nonzero. Removing the pairwise value collisions leaves a smooth nonempty open. At all sufficiently large primes its integral model has a point by Lang–Weil and smooth Hensel lifting. The affine integral representative has \(w=1\) on every factor. [Chart, supports and seed in Lean](../lean/WholeSquareCubeFreeLevel.lean) · [Lang–Weil](https://doi.org/10.2307/2372655)

At the remaining finite places, perturb the Latin cube values by a small multiple of the fixed zero-margin matrix
\[
 M=\begin{pmatrix}1&2&-3\\4&7&-11\\-5&-9&14\end{pmatrix}.
\]
Each pair of entries has at most one collision parameter, because the nine coefficients are distinct. At every place the cube map has nonzero derivative at each original root, so a sufficiently small parameter yields distinct local roots arbitrarily close to all nine original ones. At a finite prime this keeps the roots integral and each line primitive. At infinity it keeps positivity. Reciprocity holds for the six projections of the rational Latin point. Local constancy preserves all their evaluations at the finitely many places of interest. Outside those places the chosen finite set of generators extends to integral models, with zero evaluations since \(\operatorname{Br}(\mathbb Z_p)=0\). The product \(X_c^6\) is geometrically rational and its geometric Picard group is the direct sum of those of the factors, with a product of rational base points. The resulting Brauer quotient is generated by pullbacks from the factors. Thus this same adele passes all six tests jointly. The same deformation also preserves any finite list of Brauer evaluations on the incidence variety whose classes extend near the Latin point. Ramified classes involving differences of coincident coordinates require their own argument. [Fixed-level deformation in Lean](../lean/WholeSquareCubeFreeLevel.lean) · [Earlier projective Brauer analysis](WholeSquareBrauerManin.md)

Each seed level also has arbitrarily many actual positive rational triples. Fix one coordinate of the seed and use the density of multiples of the positive nontorsion pair on the complementary Fermat section. The argument for avoiding any finite list of roots then supplies disjoint triples. These rational triples need not have the same least denominator, and their mere existence leaves the incidence and integrality conditions on one square undetermined. [Rational triples and disjointness](WholeSquareMatchedProjection.md#why-raw-point-counts-do-not-close-the-problem)

## How many independent levels this leaves

The binary family above gives \(\gg_\epsilon C^{2/3-\epsilon}\) different cube-free integers \(c\le C\). An elementary cube-free sieve proves the count of pairs. For \(1\le a,b\le X\) use
\[
 F(a,b)=(a+b)(2a^2+ab+2b^2).
\]
For \(p=2,3,5\), the pair \((1,2)\) has \(F=36\), giving a positive allowed residue proportion modulo each \(p^3\). At \(p\ge7\), whenever \(p\) does not divide both entries, the linear and quadratic factors cannot both vanish modulo \(p\), by evaluating the quadratic at \(b=-a\). For a unit \(b\) the roots of the quadratic in \(a\) are simple, as \((4a+b)^2+15b^2=8(2a^2+ab+2b^2)\); for \(p\mid b\) and \(p\nmid a\) the quadratic is a unit. Thus the prohibited residue fraction is at most \(p^{-2}+3p^{-3}\). For any finite cutoff the CRT gives a box density bounded below by the same positive Euler product.

The large-prime loss is also uniform. The both-divisible case contributes at most \(X^2\sum_{p>M}p^{-2}\) for cutoff \(M\). In the other cases, for each fixed \(b\) there are at most three deleted residue classes of \(a\) modulo \(p^3\). The relevant primes satisfy \(p\le(5X^2)^{1/3}\) for \(X\ge1\), since the individual factors are positive and bounded by \(2X,5X^2\). The loss is therefore \(O(X^2/M+X^{5/3})\). First choose a sufficiently large fixed \(M\) and then let \(X\) grow. This leaves \(\gg X^2\) pairs. Symmetry and omitting the diagonal leave the same order with \(a<b\). For a given \(c\), the divisor \(s=a+b\) determines \(ab\) by \(c=2s^3-3s ab\), hence determines the ordered pair. There are at most \(\tau(c)\) pairs, and \(F\le10X^3\), proving the claim about different levels. The sieve remains valid with any specified finite collection of primes \(p\ge7\) in \(c\) at depths one or two, by fixing \(a\equiv1, b\equiv-1+p^e\bmod p^3\) at the selected primes. The constants can then depend on those prescriptions. [Fibre bound and simple roots in Lean](../lean/WholeSquareCubeFreeLevel.lean) · [Related binary-form counts](https://arxiv.org/html/1612.00487)

On the other hand **all** full primitive grids at \(c\le C\), \(k\le c^\delta\), lie in the root box \(Z\le C^{1/3+\delta}\) by positivity. The existing all-box estimate \(O_\epsilon(Z^{4/3+\epsilon})\) gives at most
\[
 O_\epsilon\bigl(C^{4/9+(4/3)\delta+\epsilon}\bigr)
\]
such levels, with no restriction on the crossing gcds. For every fixed \(0\le\delta<1/6\), the exponent is strictly below the lower exponent for the adelic family after choosing the error exponents small enough. Therefore all but a proportion tending to zero of the constructed levels have an integral adelic incidence orthogonal to \(\operatorname{Br}(X_c^6)\) and have **no full primitive square at any** \(k\le c^\delta\). In particular there are infinitely many such failures of the projected Brauer tests at \(k=1\). This comparison gives no absolute upper bound on the exceptional levels admitting a square. [Height box bound in Lean](../lean/WholeSquareCubeFreeLevel.lean) · [Exact count transfer and determinant estimate](WholeSquareDeterminantCount.md)

## The ramification condition across all levels

On the projective root variety of the four homogeneous semimagic equations, take a nonzero pivot \(g_{00}\). Its fixed cyclic extension
\[
 z^3=T(g)/g_{00}^3
\]
specializes on a rational grid to the cube class of \(c\). It ramifies along the common-level-zero hyperplane in the projective space of cube values. Indeed the hyperplane meets the open of distinct nonzero values, by the same fixed-level chart at \(c=0\). The cubing cover is étale there, so the common-level-zero divisor retains simple order on the root variety. Removal of zero coordinates and collisions leaves this branch divisor in the interior. This precludes using finite étale Chevalley–Weil on that open to bound specialization ramification. It also gives a uniform local test of this limitation. For all sufficiently large primes the nonzero distinct open of the level-zero cover has a smooth point over \(\mathbb F_p\) by the same private-hyperplane argument. Lift its four value parameters and choose any \(T\in p\mathbb Z_p\) in the chart. The nine cubes lift with unit roots by Hensel. Thus an arbitrary sufficiently large prime can appear in the level with depth one or two while all local line denominators are units.

An absolute bound on the ramified prime support of the cubic fields, or equivalently on the support of the nontrivial common-level contacts modulo cubes, would handle the whole range of grids. The branch divisor, the varying-twist Brauer classes, and the denominator bound at small \(k\) leave that global support condition open. The chart and exact counting reductions are checked in Lean. Galois cohomology, Lang–Weil, the asymptotic sieve and the determinant estimate are written inputs. [Root variety](translated_pencil_review.md) · [Chevalley–Weil scope in the earlier arrangement analysis](WholeSquareArrangementCross.md)
