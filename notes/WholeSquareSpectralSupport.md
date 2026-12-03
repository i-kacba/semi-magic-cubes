# Prime support of the six spectral cards

There is a qualitative finiteness criterion using the denominators of the
six cards and only a **cross-parity intersection** of their numerator
supports. It uses no rank bound and no primes from the numerators of
\(1+\rho\). The criterion also admits a version that only uses denominator
primes dividing a primitive gap in their own card.

## Statement

Let \(A_1\le A_2\le A_3\) and \(B_1\le B_2\le B_3\) be the cubed
primitive transversal scores of the even and odd permutations, sorted
within each parity. Put \(J=e_2(A)-e_2(B)\), where \(e_i\) is the
elementary symmetric polynomial. The two triples have the same sum and
product, and \(|J|=\Delta/G_T^6\ne0\), with \(G_T\) the transversal gcd
and \(\Delta\) the product of the horizontal and vertical axial
Vandermondes. The gaps on one side are \(u,v,u+v\), where \(u,v\) are
the adjacent differences. Write \(g=\gcd(u,v)>0\). For a nonzero gap
\(d\) the card is \(\rho_d=4J/d^2\) on the first side and
\(\rho_d=-4J/d^2\) on the second. A zero gap gives no card. [Physical invariant and strict layers](WholeSquareScoreDoubleBranch.md#minimum-over-all-markings-and-canonical-height) · [Card definitions](WholeSquareSpectralNorm.md#independent-parameters-and-a-fixed-spectral-curve)

For each grid define two sets of primes.

- \(D\) contains the primes that divide both \(d/g\) and the reduced
  denominator of \(\rho_d\) for at least one nonzero gap on either side.
- \(C\) contains the primes appearing in at least two reduced numerators
  on the even side and at least two on the odd side. Equivalently, on each
  parity take the lcm of the pairwise gcds of the absolute reduced
  numerators, then take the gcd of the two lcms and its prime support.

For any fixed finite set \(S\), there are finitely many eligible
primitive grids with \(C\cup D\subset S\). In particular one may
replace \(D\) by the union of all the denominator supports. The chart sign
is immaterial. The theorem includes negative cards in \((-1,0)\), the
positive opposite-parity cards, and either single tie.

## From card supports to primitive gap directions

Work at an odd prime \(p\). For one side let \(h\) be the minimum depth
of its nonzero gaps and write \(u=p^ha\), \(v=p^hb\) with
\(a,b\in\mathbb Z\), at least one a unit at \(p\). Write the opposite
side as \(p^{h'}a',p^{h'}b'\) in the same manner. The exact centered
quadratic identity, with \(Q(a,b)=a^2+ab+b^2\), is

\[
  3J=p^{2h'}Q(a',b')-p^{2h}Q(a,b).
\]

Suppose a nonzero primitive gap is divisible by \(p\). Its unscaled
gap has depth above \(h\). If its card denominator is a unit at \(p\),
then

\[
  0\le v_p(\rho_d)=v_p(J)-2v_p(d),\qquad v_p(J)>2h.
\]

One of \(a,b,a+b\) vanishes in \(\mathbb F_p\), so \(Q(a,b)\)
reduces to the square of a unit. If \(h'>h\), the quadratic identity would force
\(p^{2h+1}\mid p^{2h}Q(a,b)\), a contradiction. Thus \(h'\le h\).
At least two gaps on each side attain its local minimum, and both
corresponding card numerators therefore have positive depth. This
works at \(p=3\) because the proof only uses divisibility of \(3J\), without dividing by 3. Include 2 in \(S\).
The argument applies with sides exchanged. [Prime transfer in Lean](../lean/WholeSquareSpectralSupport.lean)

Every positive primitive gap is consequently an \(S\)-unit for the enlarged
set \(S\cup\{2\}\). Off a tie the two positive adjacent primitive gaps
and their sum yield a two-term \(S\)-unit equation after division by their
sum. There are finitely many ratios of the adjacent gaps to the outer
gap. On a tie the adjacent primitive gaps are \((0,1)\) or \((1,0)\).
Hence each side has finitely many centered directions. For example, from
the primitive adjacent gaps \(a,b\) one obtains the direction
\((- (2a+b)/3,(a-b)/3,(a+2b)/3)\). [Two-term unit equation](https://arxiv.org/abs/math/0409604)

The same transfer locates the remaining primes on the nine-root grid.
If \(p\) divides a primitive gap and lies outside \(D\cup\{2\}\),
then \(p\mid J\) and in particular \(p\mid\Delta\). If all nine roots
are units at \(p\), so is \(G_T\). At a collision on exactly one
axis, move the colliding pair into positions 1 and 2 by a cyclic
relabeling, and transpose if necessary. The even-score Vandermonde
modulo \(p\) is the opposite-axis Vandermonde times the cube of the
colliding row or column product times the cube of its difference from
the third row or column in the first position. All of these factors are
units at an exactly-one-axis collision. On the other hand, \(p\mid J\)
and the equal sums and products give identical characteristic
polynomials modulo \(p\), so the multisets of roots match there. A
primitive gap divisible by \(p\) gives a repeated root on one side,
and hence on the even side. This contradicts the unit even-score
Vandermonde.

Writing \(P_{\rm cell}\) for the product of the nine integer roots and
\(\Delta_h,\Delta_v\) for the two axial Vandermondes, an alternate
sufficient condition is to control the support of
\[
 \gcd(\Delta,P_{\rm cell})\,\gcd(\Delta_h,\Delta_v)
\]
together with \(D\). The assertion concerns primes needed for the
primitive gap directions, even when \(C\) contains other primes.
[Single-axis identity and cyclic relabeling](../lean/WholeSquareTwistMenuDescentSupport.lean) · [Axial identity](WholeSquareScoreDoubleBranch.md)

## Fixed gap directions give genus two or four

Fix two centered directions \(a=(a_i)\), \(b=(b_j)\) from the menus.
Write the cubed scores as \(M+\lambda a_i\) and \(M+\mu b_j\), with
\(M\) the common average and \(\lambda,\mu>0\) the gap scales. Set
\(t=\mu/\lambda\), \(m=M/\lambda\), and
\(H=e_2(a)-t^2e_2(b)\). We have \(J=\lambda^2H\ne0\). Equality of the
products gives an explicit recovery formula and the following evaluations.

\[
 m=\frac{e_3(b)t^3-e_3(a)}{H},\qquad
 H(m+a_i)=\prod_j(b_jt-a_i),\qquad
 H(m+b_jt)=\prod_i(b_jt-a_i).
\]

For two indices \(i,i'\) on the first side, division of the row
evaluations yields
\[
  \left(\frac{\sqrt[3]{A_i}}{\sqrt[3]{A_{i'}}}\right)^3
  =\frac{\prod_j(b_jt-a_i)}{\prod_j(b_jt-a_{i'})}.
\]
The common factor \(\lambda\) cancels. Once \(t\) is fixed, the recovery
formula fixes all six cubes to a common scale. Positive cube roots
then determine the projective score profile, and clearing
denominators and dividing by the gcd fixes the primitive score sextuple.
[Recovery and row cube in Lean](../lean/WholeSquareSpectralSupport.lean)

Every direction has nonzero entries. A zero centered coordinate would
give a nonconstant progression of three positive rational cubes, or
force the entire triple equal. The progression theorem rules out the
former, and the strict layers exclude the latter. The two sides
cannot both have ties by the double-tie exclusion for the ordered
scores. Choose a side with three distinct entries as the row side,
replacing \(t\) by \(1/t\) and switching the sign of \(J\) if
necessary. Two distinct entries on that side have the same sign.
[Cube progressions](../lean/CubeProgressions.lean) · [Strict ordering and double-tie exclusion](../lean/WholeSquareBalancedTrace.lean)

If \(b\) is distinct, each row polynomial has three simple zeros in
\(\mathbb Q\). A common zero of the two selected rows requires
\(a_i/a_{i'}=b_j/b_{j'}>0\) with \(j\ne j'\). There is only one
unordered same-sign pair on the \(b\) side. Its two possible ordered
ratios are distinct, since they are positive reciprocal numbers
different from one. There is at most one cancellation. The remaining
orders at the zeros and poles are \(\pm1\), and there is no ramification
at infinity because the degrees agree. If \(b\) has a tie, its two
different entries have opposite signs and multiplicities 2 and 1.
The same-sign row pair has no common zero. Its four remaining orders
are \(2,1,-2,-1\). In each case the orders are prime to 3, giving a
geometrically connected cubic cover. Each nonzero order here contributes 2 to the
Riemann–Hurwitz sum. Four such places give genus two, and six give
genus four. The physical points have nonzero denominators because the
scores and \(H\) are nonzero. Their ordinate is nonzero, so they are
smooth on the affine cover and give rational points on the completion.
[Ordered common-root test in Lean](../lean/WholeSquareSpectralSupport.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

Faltings gives finitely many \(t\) for each pair of directions, and hence
finitely many primitive profiles. The known genus-82 fibre over a fixed
projective score profile then gives finitely many eligible rational grids
up to scale. A positive projective rational grid has a unique primitive
integer representative. Faltings is used twice, so this argument gives
an existence bound on the largest root \(Z\) under the stated support
conditions. It supplies no numerical bound for \(Z\).
[Faltings](https://doi.org/10.1007/BF01388432) · [Complete transversal fibre](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre)

## Two selected cards and the contribution of \(1+\rho\)

For two distinct marked nonzero gaps of one parity write
\(d_1=g_0a,d_2=g_0b\) with \(\gcd(a,b)=1\), and let
\(U=4|J|/(g_0^2a^2b^2)\). Then
\(|\rho_1|=Ub^2\), \(|\rho_2|=Ua^2\). At any prime where both denominators
are units, \(v_p(U)\) is the minimum of the two numerator depths.
If both cards are in \((-1,0)\) then
\(0<U<1/\max(a,b)^2\). The denominator support of \(U\) is confined to
that of the two cards, but the exponents there can enter this
inequality. In particular this calculation gives no bound on
\(\max(a,b)\) from the support condition.

For all three nonzero gaps in one parity, put
\((d_1,d_2,d_3)=g(a,b,a+b)\) with \(\gcd(a,b)=1\), and let
\(W=4|J|/(g^2a^2b^2(a+b)^2)\). The three primitive gaps are pairwise
coprime. Outside the union of the three denominator supports,
\(W\) is integral at each prime, and the gcd of two reduced numerators
has depth \(v_p(W)+2v_p(\text{third primitive gap})\). This follows by
writing each card magnitude as \(W\) times the squared product of the
other two gaps. A finite support for these gcds on each side would
also bound the two gap directions. The intersection criterion above
uses the equal sums and the common invariant to weaken this condition.

For the shifted numerators, take \(p\ne2\) outside the three
denominator supports on a side with no ties. If \(p\) divides two
reduced numerators of \(1+\rho\), the two cards have depth zero and the
two gap depths are equal. Because at most one primitive gap is
nonunit, both marked gaps are units after removal of the local common
gap power. The third normalised gap must also be a unit, since the
rescaled invariant is now a unit and a nonunit gap would give a
denominator. In the residue field the marked squared gaps equal the
same signed rescaled invariant. For the pairs \((a,b)\), \((a,a+b)\),
\((b,a+b)\) this forces respectively \(a=b\), \(2a+b=0\), \(a+2b=0\).
If all three shifted numerators vanish they force \(p=3\).
Thus their shared primes measure these linear combinations at the
unit gaps. A prime of positive \(\rho\)-depth gives \(1+\rho\) a unit.
[Linear factors in Lean](../lean/WholeSquareSpectralSupport.lean)

For one selected card, a fixed finite support of the reduced denominator
and both reduced numerators \(\rho\) and \(1+\rho\) gives a finite exact
menu by the unit equation. It also gives good reduction outside the
enlarged support on adjoining 2 and 3. At such a good prime the two
cubic factors of \((1-x^3)(1+\rho-x^3)\) have unit constant terms,
are separable, and share no root. The monic sextic gives the smooth
hyperelliptic model there. Shafarevich applies to this full support
condition, which covers all bad primes of a model. For the two physical
negative cards alone the open
step is a global constraint on missing denominator primes at
primitive gaps and on common numerator primes, or a different
argument producing finite directions. In particular no bounded
denominator size, full-support condition, or counterexample on actual
nine-cube grids is deduced from the two-card support assumption.
[Shafarevich in Faltings's finiteness results](https://doi.org/10.1007/BF01388432)

The kernel checks the centered identities, the odd-prime transfer for
actual reduced rational numerators, the linear residue factors, the
scaled reconstruction, and the Kummer evaluations including the row
cube and the ordered common-root test. The unit theorem, branch and
genus arguments, the full grid lift, and the applications of Faltings
are written proofs. [Lean](../lean/WholeSquareSpectralSupport.lean) · [Kernel](../evidence/WholeSquareSpectralSupport.kernel.log)
