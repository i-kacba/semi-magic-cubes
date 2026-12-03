# Fixed ordinary steps at the critical cusp

Let \(g\) be a sorted positive distinct integer root grid. Write \(X=g_{22}\), \(a=g_{21}-g_{20}>0\), \(b=g_{22}-g_{21}>0\) and \(E=a+b\). The first row has maximum at most the integer cap \(T\), obtained by rounding a real cap down. The extra condition for the two-row cusp is \(g_{12}\le T\). In a dyadic window \(Z\le X<2Z\) the earlier span bound gives \(EX^2<g_{02}^3-g_{00}^3\le T^3\). Thus fixed \(T\le A Z^{2/3}\) gives a finite menu of positive steps. The existing parallel-step finiteness fixes all three steps on a single column pair. The incident-step estimates need a perpendicular step or a critical cube-gap ratio. Here each of the two supplied steps is in the same row, and its cube gap is of order \(X^2\) for fixed steps. A fixed rational row fibre also requires the two normalized row ratios to remain fixed. [Cusp count](WholeSquareRarityCuspCount.md) · [Parallel steps](WholeSquareParallelNoSpan.md) · [Critical gap ratio](WholeSquareCriticalGapPolynomial.md) · [Fixed row fibre](WholeSquareFixedRowMordell.md)

## Eliminating the large root

Define the quadratics
\[
 P(X)=(X-b)^3-(X-a-b)^3,\qquad Q(X)=X^3-(X-b)^3,
 \qquad K=abE.
\]
Every row \((x,y,z)\) gives \(y^3-x^3=P(X)\), \(z^3-y^3=Q(X)\). Exactly
\[
 aQ(X)-bP(X)=K(3X-a-2b).
\]
Put \(L=a(z^3-y^3)-b(y^3-x^3)\). Over \(\mathbb Q\) the two gap equations are equivalent to \(F=0\) and \(X=(L+(a+2b)K)/(3K)\), where
\[
 F(x,y,z)=12K^2(y^3-x^3)-a\big(2L-(a+2b)K\big)^2-3a^3K^2.
\]
The highest homogeneous part is \(-4aL^2\), of degree six. The ternary cubic \(L=b x^3-(a+b)y^3+a z^3\) is smooth over \(\overline{\mathbb Q}\) because all three coefficients are nonzero. Its square has no linear or quadratic factor. The surface is not cylindrical over a curve. Its leading form depends on all three linear directions, since \(D_v(L^2)=0\) implies \(D_vL=0\) and then \(v=0\) by the three square monomials. [Elimination and inverse in Lean](../lean/WholeSquareRarityCuspSteps.lean)

To check geometric integrality, use the inverse to write the same coordinate ring over \(k=\overline{\mathbb Q}\) as
\[
 k[X,x,y,z]/(y^3-x^3-P(X),\ z^3-x^3-P(X)-Q(X)).
\]
It is free of rank nine over \(k[X,x]\) by the two monic cubic equations. In \(k(X)(x)\) the two functions \(x^3+P(X)\) and \(x^3+P(X)+Q(X)\) have simple zeros and disjoint supports of zeros, as \(P,Q,P+Q\) are nonzero. One can test valuations after adjoining the algebraic roots over \(k(X)\) and leaving \(x\) indeterminate. Their classes are independent modulo cubes, so Kummer theory gives a field of degree nine for the generic fibre, and freeness embeds the ring in that field. In particular no positive pair \(a,b\) is exceptional. [Kummer independence criterion](https://stacks.math.columbia.edu/tag/09I6)

## The physical rows avoid all rational lines

On a rational line contained in \(F=0\), the coordinate \(X\) reconstructed from \(L\) is polynomial in the line parameter. The gap equation with the genuine quadratic \(P\) and the two cubic root powers implies \(\deg X\le1\). Comparing the cubic terms in both gap equations shows that the three rational slopes have equal cubes and hence are equal. Their common slope is nonzero for a line. If the line contains a physical point, the first pair has constant positive ordinary step \(d=y-x\) along the line. The first cube gap then has a nonzero quadratic term in the parameter, forcing \(X\) to be nonconstant.

For the first pair on such a line and the corresponding bottom pair, four times the first gap is both \(3d(2x+d)^2+d^3\) and \(3a(2X-a-2b)^2+a^3\). The affine functions inside the squares have nonzero slope. Equality of the two polynomials therefore forces equality of their minimum values, so \(d=a\). Both starting roots are positive at a physical point. The gap with step \(a\) is strictly increasing with the positive starting root, which forces \(x=X-a-b\). Distinctness excludes this at either small row. These exclusions apply over the whole rational parameter line, without assuming that its other points are physical. [Line exclusion in Lean](../lean/WholeSquareRarityCuspSteps.lean)

## Uniform count and the two-row boundary

Let \(\beta=\tfrac12+\tfrac1{\sqrt6}\). The affine auxiliary polynomial of Cluckers–Dèbes–Hendel–Nguyen–Vermeulen, Proposition 2.1, cuts the integer points of \(F=0\) in the \(T\)-box by a curve of degree \(D\ll T^{1/\sqrt6}\log(2T)\) after dividing the defining polynomial by its content. The bound is uniform in \(a,b\). Bézout uses irreducibility of \(F\) and nondivisibility of the auxiliary polynomial. In the proof of their Proposition 3.1 the components of degrees \(2\) through \(\log T\) contribute \(O(D T^{1/2}\log(2T)^{O(1)})\) by Corollary 2.2. Components of larger degree contribute \(O(D^2\log(2T)^{O(1)})\) by Theorem 2.3, since \(T^{1/\deg C}\le e\) there. The physical points avoid the degree-one components. As \(2/\sqrt6<\beta\), there are \(O(T^\beta\log(2T)^{O(1)})\) possible first rows, uniformly in both steps. Choosing a cover of such rows does not require the auxiliary curves to be fixed as \(T\) grows. [Auxiliary polynomial and affine curve bounds](https://arxiv.org/html/2311.16871#S2) · [Component count in the proof of Proposition 3.1](https://arxiv.org/html/2311.16871#S3.SS1)

For each first row the positive first cube gap \(y^3-x^3\) is at most \(T^3\), and the height \(X\) is unique. The second row is described by a divisor of this gap, namely its first ordinary step. The first root of the second row is unique for that divisor by strict monotonicity of the cube gap with fixed step, and its last root is then forced. The bottom row is reconstructed from \(X,a,b\). The exact Lean inequality sums \(\tau(y^3-x^3)\) over the first-row cover, and allows any additional restriction on the grid, including primitivity, a height interval and the second-row cap. Consequently
\[
 N_Z(T;a,b)\ll_\epsilon T^{\beta+\epsilon},\qquad
 N_Z(AZ^{2/3})\ll_{A,\epsilon} Z^{1/3+2/(3\sqrt6)+\epsilon}.
\]
The second statement sums over every positive step pair in the menu. It improves \(8/9+\epsilon\) on the two-row cusp and holds on the first-row-only cusp as well. The same count applies in the transposed direction. [Divisor-weighted injection](../lean/WholeSquareRarityCuspSteps.lean) · [Earlier cusp count](WholeSquareRarityCuspCount.md)

There is an effective exclusion at the boundary of the leading constant. If \(g_{12}^3\le3EX^2\), put \(z=g_{02}\). The span is \(S_X=3EX^2-3E^2X+E^3\) and \(z^3>S_X>EX^2\). The second row starts with \(g_{10}^3=g_{12}^3-S_X\le3E^2X-E^3\). It also satisfies
\[
 g_{10}^3=g_{00}^3+g_{12}^3-z^3>3z^2,
\]
because \(g_{12}\ge z+1\). Thus \(E^2X^4<z^6<E^6X^3\), giving \(X<E^4\). In particular, if \(A^3\le3(a+b)\), the two-row window \(T\le A Z^{2/3}\) has this cutoff for the pair, including equality. This conclusion needs the second small row.
[Boundary cutoff in Lean](../lean/WholeSquareRarityCuspSteps.lean)

In fact \(g_{12}^3>6X^2\) on every grid. If \(g_{12}^3\le6X^2\), use \(X\ge9\) from the nine distinct positive roots. At \(E\ge3\), the span is at least \(X^3-(X-3)^3>6X^2\), a contradiction. At \(E=2\) and \(X\ge9\) the span exceeds \(4X^2\), and the previous bound gives \(z^2<4X\). Raising these bounds to powers two and three gives \(16X^4<z^6<64X^3\), again a contradiction. Thus the two-row stratum is empty for \(A^3\le6\) on either axis. [Distinct-root bound](../lean/WholeSquareSharpAxialGap.lean) · [Lean onset exclusion](../lean/WholeSquareRarityCuspSteps.lean)

## Growing steps and the remaining windows

For \(T\le2Z\), let \(W=\max(0,\lfloor(T^3-1)/Z^2\rfloor)\). If the two steps are multiples of \(D^3\), as for the inert part \(D\) of the common content of two small rows on a primitive grid, then at most \(\binom{\lfloor W/D^3\rfloor}{2}\) pairs can contribute. A binomial index less than two gives zero. The same bound with \(D=1\) covers the first-row-only cusp. It follows that
\[
 N_Z(T;D)\ll_\epsilon Z^\epsilon T^\beta
                \binom{\lfloor W/D^3\rfloor}{2}
       \ll_\epsilon Z^{-4+\epsilon}T^{6+\beta}D^{-6}.
\]
The bound sums over all heights at once. On a shorter interval of \(H\) heights, the earlier label count gives the same binomial factor with \(\min\{H,T^\beta\}\) in place of \(T^\beta\). The power bound is summable in \(D\), with an \(O(Y^{-5})\) factor for \(D\ge Y\). For the exact first-row content \(C\), count on \(F(Cx,Cy,Cz)\) in the box of size \(\lfloor T/C\rfloor\), saving a factor \(C^{-\beta}\) by the same degree and line exclusion. The old resultant gives \(C^3\mid abE(a^2+ab+b^2)\). For fixed steps there are only \(O_\epsilon(Z^\epsilon)\) choices of \(C\), including split-prime contents, since \(W\le8Z\). This gives a factor \(Y^{-\beta}\) for the union \(C\ge Y\) in the full-window fixed-step bound, before summing steps. These estimates apply across all residue classes. [Resultant and inert content](WholeSquareRarityCuspCount.md)

At \(T=Z^\theta\) the step bound is \(O_\epsilon(Z^{(6+\beta)\theta-4+\epsilon})\). For two small rows take the minimum with \(O_\epsilon(Z^{4\theta/3+\epsilon})\), the existing six-root rectangle bound. The new one wins up to \(\theta=4/(6+\beta-4/3)\approx0.7175\). Both are positive powers at the discrete onset \(\theta=2/3\). Dyadic caps up to a common \(T\) sum geometrically, and transposition gives the same estimate on the other axis. For comparable roots the old all-box bound \(O_\epsilon(Z^{4/3+\epsilon})\) still governs. [Rectangle bound and transposition](WholeSquareRarityCuspCount.md)

For \(A^3>3E\) the fixed-step count leaves possible isolated occupied windows at arbitrarily large height. The auxiliary intersection changes with \(T\); its degree grows like the displayed bound. The result gives neither a fixed finite collection of curves nor a bound for joint integral lifts at arbitrary height. A cutoff in this remaining bounded-step range needs an estimate on the two distinct lifted rows sharing the recovered height, strong enough to rule out even one such simultaneous lift in all sufficiently large dyadic windows. To conclude all-grid finiteness by this route the estimate must extend to the growing step menu, and the complementary interior still needs a simultaneous closure estimate on the actual root candidates. [Interior closure criterion](WholeSquareRarityCount.md)

Lean checks elimination in both directions, membership of the actual rows, the line exclusion, both boundary statements and the divisor-weighted injection. The Kummer argument, affine determinant estimates and divisor asymptotics are written inputs. [Lean](../lean/WholeSquareRarityCuspSteps.lean) · [Pinned audit](../evidence/WholeSquareRarityCuspSteps.kernel.log)
