# Saturation of the axial marked groups

On each physical strip, let \(d\) be the positive cube-free twist, \(D=d m^3\)
the integral gap, and \(P_0,P_1,P_2\) the actual rational marks. Write
\(q=3\widehat h\) for the quadratic height and put
\[
\ell=\tfrac13\max\{\log(4/3),\log(d/12)\},\qquad
M=\tfrac12\log D+\tfrac13\log3,\qquad T=M/\ell .
\]
The previous results give \(d\ge3\), \(q(X)\ge\ell>0\) on every nonidentity
rational point, and \(q(P_i)\le M\). One may replace \(M\) by any smaller
common upper bound for the three marked heights. Let \(L=\sum_i\mathbb ZP_i\)
and \(\Lambda=\operatorname{Sat}_{E_d(\mathbb Q)}L\). Saturation takes place
in the entire rational group, even when its rank exceeds the marked rank.

## Index for any logarithmic gap ratio

By Mordell–Weil and positivity, \(\Lambda\) is a free lattice of marked rank
\(r\). Choose \(r\) independent marks spanning \(L'\subseteq L\). Its Gram
determinant is the product of \([\Lambda:L']^2\) and the Gram determinant of a
basis of \(\Lambda\). Hadamard gives an upper bound given by the product of
the selected heights. The Hermite constants in ranks 1, 2, 3 are
\(1,\,2/\sqrt3,\,2^{1/3}\). Therefore
\[
I=[\Lambda:L]\le[\Lambda:L'],\qquad I^2\le
\begin{cases}
T & r=1,\\
(4/3)T^2 & r=2,\\
2T^3 & r=3 .
\end{cases}
\]
The rank-three Gram determinant is exactly the squared covolume of \(L\).
For \(\log D\le\rho\log d\), take
\(T\le((3/2)\rho\log16+\log3)/\log(4/3)\) and round the square roots down.
For each fixed \(\rho\) there is also a finite menu of overlattices. An
overlattice of index \(n\) lies in \(\tfrac1n L\) and is specified by its
subgroup of \((\mathbb Z/n)^r\). The Hermite constants and Hadamard are
mathematical inputs. The Lean module checks the index as a basis determinant
and the normalization of the two rank-three Gram inequalities separately.

## Sharp narrow window without a regulator input

Take a nonzero coset with representative \(V\) and positive \(n\) such that
\(nV=\sum a_iP_i\). Subtract marked multiples to center the coefficients
in \([-n/2,n/2]\). Set \(k_i=|a_i|\) and \(Q_i=\operatorname{sgn}(a_i)P_i\).
Every \(V-Q_i\) lies in the same nonzero coset. Bilinearity gives
\[
(2n-\textstyle\sum_i k_i)q(V)+\sum_i k_i q(V-Q_i)
  =\sum_i k_i q(P_i).
\]
All weights on the left are nonnegative, so \(2n\ell\le M\sum_i k_i\).
For two generators this is impossible at \(M<2\ell\), so any short pair
is saturated. A marked rank-two triple is saturated too, because an
independent pair already spans its saturation. Any two physical marks
in this window are independent: on a rank-one saturation their
coefficients along a generator would both have absolute value one, and
the marks are distinct up to sign. The earlier rank-one result excludes
three distinct physical marks of rank one at \(T<9\).

For three marks, if the doubled coset is nonzero, reduce the coefficients
of \(2V\) modulo the *same* \(n\). For each original coefficient \(a\),
its doubled centered coefficient \(b\) satisfies \(2|a|+|b|\le n\).
Applying the weighted inequality to both cosets gives
\(6n\ell\le3nM\). Thus at \(T<2\) the saturation quotient has exponent
at most two. The deduction uses the quadratic form and the height floor.

For a half \(2W=P+Q+R\), bilinearity gives
\[
q(W)+q(W-P)+q(W-Q)+q(W-R)=q(P)+q(Q)+q(R).
\]
For a nonzero coset all four terms on the left are at least \(\ell\).
Reducing coefficients modulo two, a support of size at most two costs
at most \(2M<4\ell\). The sole surviving parity is \(111\).
Rational halving is unique because the height floor excludes 2-torsion.
Thus \(I\) is 1 or 2. At rank three, \(I=2\) exactly when
\(P_0+P_1+P_2\) has a rational half. Independence ensures that the
half is outside \(L\). If the marked heights sum to less than \(4\ell\),
including at \(T<4/3\), the index is 1. For dependent marks, the
index-two criterion requires the half to lie outside \(L\).

The thresholds are sharp for abstract lattices. For \(T=4/3\) take
\(\Lambda=\mathbb Z^3+\mathbb Z(1,1,1)/2\), the coordinate vectors as
marks, and \(q(x)=\tfrac43\sum_i x_i^2\). The minimum is 1, attained
by \((1,1,1)/2\), and the index is 2. For \(T=2\) take the superlattice
of \(\mathbb Z^3\) with all even-weight half-parities and
\(q(x)=2\sum_i x_i^2\). Its minimum is 1 and its index is 4. In rank two
the same construction with parity \(11\) gives index 2 at \(T=2\).

## Physical cut and the remaining two-axis condition

If a half is outside the marked span, write \(S=\sum_i q(P_i)\).
Grouping the four terms in the half-identity in two pairs gives
\[
q(P_i\pm P_j)\ge4\ell-q(P_k),\qquad
2|\langle P_i,P_j\rangle|\le S-4\ell .
\]
In particular, for any choice of signs the sum of the three
pair-difference heights is at least \(12\ell-S\). This exceeds \(S\)
in the short window \(T<2\). The previous mixed height argument
requires small signed secant heights.

Let \(y_i\) be the upper root in the physical mark, \(h_i\) the gcd of
its integral root pair, and \(\gamma_i=m/h_i\) the full Fermat-coordinate
denominator. The exact pointwise caps give
\[
\frac43\log(d/12)\le 4\ell\le
\sum_i\log(y_i/h_i)+\log3 .
\]
Thus a strip with an outside half has
\(d\le12(3\prod_i(y_i/h_i))^{3/4}\le12\,3^{3/4} Z^{9/4}\), where
\(Z=g_{22}\). The coarse bound \(d\le12\,3^{3/4}Z^{9/4}\) applies to
every nonsaturated strip. A larger \(d\) makes the common cap
\(\log Z+\tfrac13\log3\) pass the strict \(4/3\) test. The two
outer-strip cuts keep the six pair contents and count the common
top root twice. In denominator form each cut gives
\[
\log\!\left(\prod_i\gamma_i\right)
  \ge\tfrac43\log(d/12)+3\log m-\sum_i\log y_i-\log3.
\]
Thus \(Q_s=\operatorname{lcm}_i\gamma_i\) satisfies
\(Q_s\ge3^{-1/3}12^{-4/9}D^{1/3}d^{1/9}/Z\). This gives a joint lower
cost if both axes have exceptional parity.

In the original window \(M(D)<2\ell(d)\), the logarithmic branch of the
floor is active and \(d>12\sqrt3\,D^{3/4}\). Combining this with the exact
half-coset cut gives
\[
D<3^{1/3}\prod_i(y_i/h_i),\qquad
\prod_i h_i<3^{1/3}Z^3/D .
\]
If \(D\ge\eta Z^3\) for a fixed \(\eta>0\), the three contents are all
bounded by \(3^{1/3}/\eta\), and \(\gamma_i=m/h_i\) is comparable to \(m\).
In this branch \(d\asymp_\eta Z^{9/4}\) and \(Q_s\asymp_\eta Z^{1/4}\).
The ratio \(\log D/\log d\) tends to \(4/3\) as \(Z\) grows in this branch.
If both outer gaps meet these hypotheses, all six contents are
bounded and the product of the outer denominators is
\(\asymp_\eta Z^{1/2}\). The simultaneous saturated rank-three branch
and a uniform upper bound for the product of the six denominators
remain open.

If a short physical triple has rank two, every marked pair is a basis
of its saturation. Its three pair determinants in a basis are therefore
\(\pm1\), the input to the existing signed-secant geometry. That argument
forces at least one of the two outer strips to have marked rank three
when both satisfy \(T<2\). If all six strips satisfy the window, the
bound of two signed unit relations among the six strips forces at
least four marked ranks to be three. The index tests still apply when
these saturated lattices lie inside rational groups of larger rank.

On \(Y^2=X^3-432D^2\), put \(t^3=4D\), so
\(\theta=3t^2\) and \(\theta^3=432D^2\). For \(s_i=y_i-x_i\) the
marked abscissa is \(X_i=12D/s_i=3t^3/s_i\). Standard elliptic
2-descent embeds \(E_D(\mathbb Q)/2E_D(\mathbb Q)\) into
\(\mathbb Q(t)^\times/\mathbb Q(t)^{\times2}\) by \(P\mapsto[X-\theta]\).
The field has degree 3 because \(d\ge3\) is cube-free. Removing the
square factor \((3t^3)^2\) from the product of the three images, the
sum has a rational half exactly when
\[
\frac{3(t-s_0)(t-s_1)(t-s_2)}{s_0s_1s_2}
   \text{ is a square in }\mathbb Q(t).
\]
Scaling from \(D\) to \(d\) multiplies the abscissa and \(\theta\) by a
common rational square. If both outer strips have index two, their
square conditions use the same nine roots in the respective cubic fields. The real
images are positive, since every \(s_i^3<D\). The norm condition is
already satisfied by the three curve equations. If the compositum
has degree nine, the product of the two quantities is a square there
exactly when both are squares in their own fields. Taking the norm to
either field cubes its own factor and contributes the rational square
norm of the other factor. For a rank-three short strip, its three
Kummer classes have rank three at index one and rank two at index
two. In the latter case the only relation is their product.
