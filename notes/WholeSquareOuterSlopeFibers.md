# Effective height from four outer step ratios

Let \(g\) be a positive, pairwise distinct, primitive integer root grid whose cubes are additive. Sort each axis in increasing order and put \(Z=g_{22}\). Write \(s_i=(g_{i1}-g_{i0})/(g_{i2}-g_{i0})\) and \(t_j=(g_{1j}-g_{0j})/(g_{2j}-g_{0j})\). Let \(Q\) be the product of the four reduced denominators of \(s_0,s_2,t_0,t_2\), and \(N\) their least common multiple. Then

\[
16Z^2\le 59049^2 Q^{25},\qquad 4Z\le 59049 N^{24}.
\]

In particular bounding the four denominators by \(B\) gives \(Z\le(59049/4)B^{50}\). The Lean height proof starts from a sorted primitive full grid and applies to both ranks of the six linear relations. The corner projection gives at most 27 geometric corner points per slope tuple, with a unique rational centre whenever it exists. [Integer height proof](WholeSquareOuterSlopeCertifiedHeight.md) · [Full-grid Lean](../lean/WholeSquareOuterSlopeSharpGrid.lean) · [Fibre algebra](../lean/WholeSquareOuterSlopeFibers.lean)

If heights are given before sorting, use the usual rational height \(\max(|p|,q)\) for a reduced fraction \(p/q\). Permuting the three entries replaces the two primitive differences by a pair from \(\{\pm p,\pm q,\pm(q-p)\}\), preserving their gcd. Hence a bound \(B\) on all six original rational heights gives sorted denominator bound \(2B\).

## Exactly where the six equations lose rank

Put \((A,B,C,D)=(g_{00},g_{02},g_{20},g_{22})\) and \([X,Y]_r=(1-r)X+rY\). The four exterior midpoints are determined by \(s_0,s_2,t_0,t_2\) and the corners. The middle row and column predict \(g_{11}\) by

\[
\bigl[[A,C]_{t_0},[B,D]_{t_2}\bigr]_{s_1},
\qquad
\bigl[[A,B]_{s_0},[C,D]_{s_2}\bigr]_{t_1}.
\]

The four exterior equations and either centre equation are independent, since they solve successively for five different interior-to-edge coordinates. The sixth cuts a further corner equation exactly when these two linear forms differ. Thus the rank is 5 or 6. Rank 5 is equivalent to equality of their four coefficients, which in the interior domain \(0<s_i,t_j<1\) means that the six ratios come from one strictly positive table of weights \(a,b,c,d\) on the corners. Up to their common scale, the weights are unique. Explicitly, with \(m=a+b+c+d\),

\[
s_0=\frac b{a+b},\quad s_1=\frac{b+d}{m},\quad s_2=\frac d{c+d},
\qquad
t_0=\frac c{a+c},\quad t_1=\frac{c+d}{m},\quad t_2=\frac d{b+d}.
\]

For the converse, take the normalized weights to be the coefficients in the column prediction. Equality in the row prediction gives the other three displayed ratios by taking their marginals. Thus \((s_0,s_2,t_1)\) parametrizes all interior rank-five tuples. For example the weights \((1,2,2,1)\) give \((2/3,1/2,1/3)\) on both axes, so strict slope ordering alone allows rank loss at the coefficient level. This does not assert a grid realizes the tuple. If an axis has zero span its ratios are undefined. The statements here concern strictly ordered axes. [Centre coefficients and weight parametrization](../lean/WholeSquareOuterSlopeFibers.lean)

By the existing cell permutation, a rank-six plane can also be handled by the plane-curve exclusion for the common-sum model. A complex plane curve factor through a real point would give a real divisor of all restricted cubics by adjoining its conjugate if necessary. The argument below bypasses this rank-six assumption. [Cell permutation](../lean/AdditiveGrid.lean) · [Plane exclusion](plane_equation.md)

## The corner fibre is finite in both ranks

The known exterior roots give the following three homogeneous cubics in corner space \(\mathbb P^3\):

\[
\begin{aligned}
F_0 &=B^3-A^3-D^3+C^3,\\
F_h &=[A,B]_{s_0}^3-A^3-[C,D]_{s_2}^3+C^3,\\
F_v &=[A,C]_{t_0}^3-A^3-[B,D]_{t_2}^3+B^3.
\end{aligned}
\]

All actual sorted positive grids have \(s_2<s_0\) and \(t_2<t_0\). For example the secant slope for the first two points of the top and bottom rows is strictly smaller than the slope for the last two, by the translated-cube secant area formula. After clearing the positive denominators this is exactly \(s_2<s_0\). The vertical statement is its transpose. [Secant area](../lean/WholeSquareSecantArea.lean) · [Oriented ratio inequality](../lean/WholeSquareOuterSlopeFibers.lean)

Every positive-dimensional projective closed subset meets the hyperplane \(B=A\). On that hyperplane \(F_0=F_h=0\) forces

\[
D^3=C^3=[C,D]_{s_2}^3.
\]

Over \(\mathbb C\), if \(C,D\) have equal cubes and differ, a strict real convex combination has strictly smaller modulus. Thus \(D=C\). Write \(U=[A,C]_{t_0}\) and \(W=[A,C]_{t_2}\). The last equation on this line becomes \(U^3-W^3=0\). The linear forms \(U,W\) are independent since \(t_0\ne t_2\), so there are three simple points on the line. Both \(U,W\) are nonzero at all three points. Neither \(A\) nor \(C\) vanishes there because \(t_0^3\ne t_2^3\) and \((1-t_0)^3\ne(1-t_2)^3\).

At each of the three points, the differentials of \(F_0,F_h\), in the normal variables \(\beta=d(B-A)\) and \(\delta=d(D-C)\), are \(3A^2\beta-3C^2\delta\) and \(3s_0A^2\beta-3s_2C^2\delta\). They force both normal variables to vanish. The remaining differential of \(F_v\) along the projective line is nonzero at each simple root. Thus the full intersection is smooth of dimension zero at every point of \(B=A\), including the all-ones point. A positive-dimensional component is impossible, since it would meet \(B=A\). The three cubics therefore form a zero-dimensional complete intersection of degree 27. This argument concerns the complex fibre, which controls isolated rational roots even if the remaining complex points have no real representatives. [Phase collapse and differential certificates](../lean/WholeSquareOuterSlopeFibers.lean) · [Projective dimension theorem](https://stacks.math.columbia.edu/tag/0B2R) · [Intersection multiplicities](https://stacks.math.columbia.edu/tag/0B01)

## Integer height and finite enumeration

Take the primitive corner vector as \((A,A+u;C,C+v)\). Integer elimination and a prime-by-prime analysis give a nonzero polynomial in the four fractions' integer numerators and denominators that is divisible by \(u\). A positive-rational comparison bounds the largest primitive corner \(M\) by a multiple of \(u\). Normalizing the corners, clearing the whole grid and applying the transpose gives the two displayed bounds in Lean. [Modular elimination and height](WholeSquareOuterSlopeCertifiedHeight.md) · [Pinned transcript](../evidence/WholeSquareOuterSlopeSharpGrid.kernel.log)

For exact enumeration at a specified \(B\), list four reduced fractions in \((0,1)\) of denominator at most \(B\) with the two strict orderings. Solve the three zero-dimensional corner equations over \(\mathbb Q\). Recover the four exterior roots by interpolation and test the rational cube root of \(g_{10}^3+g_{01}^3-g_{00}^3\) for the centre. Retain the positive, pairwise distinct ordered grids and take primitive representatives. This is equivalent to the full equations within the specified four-slope range. One may optionally check the two remaining slope denominators for the six-slope range.

### Resultant comparison

Write the denominators of \(s_0,s_2,t_0,t_2\) as \(q_0,q_2,r_0,r_2\). Clear \(F_h,F_v\) by \((q_0q_2)^3,(r_0r_2)^3\) respectively. Before clearing, each coefficient has magnitude at most one. For example the coefficients of the cube of a convex linear blend are nonnegative and sum to one, and subtracting the endpoint cube leaves coefficients in \([-1,1]\). The two blends in \(F_h\), and likewise in \(F_v\), involve disjoint variable pairs. The integral \(F_0\) has coefficients of magnitude at most one.

Use the homogeneous resultant of these three integer cubics and \(L=U_A A+U_B B+U_C C+U_D D\), with independent indeterminates \(U_A,U_B,U_C,U_D\). Its universal multidegrees are \(9,9,9,27\), in the three cubic coefficient groups and the linear coefficient group. The specialized polynomial \(R\in\mathbb Z[U_A,U_B,U_C,U_D]\) is nonzero, since a generic hyperplane avoids a finite fibre. For a rational corner point with primitive integer representative \((A,B,C,D)\), the primitive linear polynomial \(L(A,B,C,D)\) divides \(R\) over \(\mathbb Z\). Indeed \(R\) vanishes on the entire hyperplane given by that linear factor, and the linear factor has content one. Order monomials lexicographically with \(U_D\) first. Its leading coefficient is \(D\) and divides the leading coefficient of \(R\). Thus the positive corner height \(M=D\) is at most \(\|R\|_1\). [Cox, Little and O’Shea, Resultants](https://link.springer.com/book/10.1007/b138611)

Here is an explicit coefficient constant for this elimination. In the universal system take the 120 monomials of degree seven in four variables. Assign each monomial to a divisor among \(A^3,B^3,C^3,D\), which is possible by degree. For every monomial, use the row of coefficients of its quotient times the corresponding form. The resulting square determinant is nonzero by specialization to those four pure powers. It vanishes at every tuple with a common projective zero, by evaluation on the degree-seven monomials. The universal primitive resultant therefore divides this determinant over \(\mathbb Z\). Each matrix entry is either zero or one coefficient variable, so the determinant has coefficient one-norm at most \(120!\).

For an integral polynomial \(P\) in several variables, the one-variable coefficient bounds from the roots, iterated over the variables, give \(\|P\|_1\le 2^{\sum_i\deg_i P}\mathcal M(P)\), where \(\mathcal M\) is the multiplicative Mahler measure. More explicitly the measure of the \(j\)-th coefficient in one variable is at most the corresponding binomial coefficient times \(\mathcal M(P)\), by integrating the pointwise one-variable estimate over the other variables. A nonzero integral polynomial has measure at least 1, by induction using its leading coefficient in one variable. Thus \(\mathcal M\) of the universal resultant is at most that of the determinant, in turn at most \(120!\). For the universal resultant the sum of the individual degrees is at most \(3\cdot20\cdot9+4\cdot27=648\). Substituting the bounded coefficients above now gives

\[
\|R\|_1\le 2^{648}120!\,(q_0q_2)^{27}(r_0r_2)^{27}
       =2^{648}120!\,Q^{27}.
\]

Let \(N=\operatorname{lcm}(q_0,q_2,r_0,r_2)\). Multiplying the normalized four corners and four exterior midpoints by \(N\) makes them integral. The ninth cube is the additive completion of three of these integral cubes, and a rational cube root of an integer is integral. Thus this representative of the whole grid is integral and has height \(NM\). Because \(N\le Q\), the resultant gives \(Z\le 2^{648}120! Q^{28}\). [Degree and height exponents](../lean/WholeSquareOuterSlopeFibers.lean)

## Remaining global step

On the rank-five coefficient locus one can use only \(s_0,s_2,t_1\) as inputs. If \(r_1\) is the denominator of \(t_1\), the four normalized weights have a common denominator \(q_0q_2r_1\). Each of the two opposite-column ratios \(t_0,t_2\) is one of its integer weights divided by an integer column sum. Thus \(r_0,r_2\le q_0q_2r_1\), giving \(16Z^2\le 81^2(q_0q_2)^{87}r_1^{58}\) on this locus.

On the entire fourfold four is the minimum number of algebraic parameters for generically finite fibres. The map given by the four outer slopes is defined on a nonempty open subset. Positive strictly sorted additive real cube-value grids give points in this open subset. For these real roots the strict secant comparison also follows from \(\frac{d^2}{dx^2}(x^3+d)^{1/3}=2dx/(x^3+d)^{5/3}>0\) for \(x,d>0\). Their fibres are finite by the corner calculation and the degree-three equation for the centre. The dimension theorem for fibres then gives image dimension four. Any map with at most three algebraically independent parameters has a positive-dimensional generic fibre over its image. This geometric dimension count leaves open whether arithmetic can bound rational points in such fibres. [Dimension of fibres](https://stacks.math.columbia.edu/tag/02FW) · [Dimension of the root model](translated_pencil_review.md#charts-and-all-singular-strata-2)

The estimate needs upper bounds on the reduced outer denominators. For example \(Q\le K Z^\alpha\) with common \(K\) and \(\alpha<2/25\) would give \(16Z^{2-25\alpha}\le 59049^2K^{25}\). The elementary upper bound \(q_i,r_j<Z\) only gives \(Q<Z^4\).

Lean checks interpolation, the weight identities, the strict slope ordering, the complex boundary collapse, the two differential implications and the integer exponent arithmetic. The projective hyperplane intersection, Jacobian criterion, complete intersection degree, resultant and coefficient-measure argument are written external mathematics. An existing kernel lemma checks the integral cube root recovery. [Integral cube recovery](../lean/WitnessEightCubeCertificate.lean)

Lean 4.33.1 in the original environment checked all 13 printed declarations with only the standard axioms. FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and source SHA-256 `81d6ca4294f92726b9de5f5cee4c6a58791b64e930a98cc87f82b36e33ead8f6`. [Pinned kernel transcript](../evidence/WholeSquareOuterSlopeFibers.kernel.log)
