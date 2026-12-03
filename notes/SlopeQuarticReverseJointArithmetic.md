# Joint arithmetic of the six marked invariants

Write \(J_e=A_e/B_e\) in lowest terms, indexed by the three unordered row
pairs and the three unordered column pairs. The roots are the nine positive
integer roots of one additive cube grid. The ordinary row slopes use the
coordinates \(x=g_{i1}-g_{i0}\), \(y=g_{i2}-g_{i0}\), and column slopes use
the transposed coordinates. The formulas also work with the primitive
integer coordinates of each slope. [Homogeneous invariant](SlopeQuarticReverseArithmetic.md)

## What the six numerators control

Every compatible positive pair \(0<q<r<1,\ r^3<q\) satisfies
\[
  \frac9{1024}\le J(q,r)<1 .
\]
For the lower bound write \(F=\operatorname{mixed}(q,r)\).
Then \(-F/(qr)\ge \frac34(1-q)(1-r)\). If \(r\le1/2\), both
\(2q^2-3q+2\) and \(2r^2-3r+2\) are at least \(1\), whereas
\(q^3/r\le1/4\) and \(r^3/q<1\). If \(r>1/2\), the explicit expansion
of \(F/(qr)\) used in `mixed_upper` puts it below the chord joining
\(q=r^3\) and \(q=r\). The claimed upper bound for \(F/(qr)\) is
affine in \(q\) and holds at both endpoints. Finally
\(q^2-q+1,r^2-r+1\le1\), so squaring the estimate yields \(9/1024\)
after division by \(4d(q)d(r)\). The upper bound \(J<1\) is the
written branch-order argument from the preceding note.
[Checked real lower bound](../lean/SlopeQuarticReverseJointArithmetic.lean) · [Branch order](SlopeQuarticReverseArithmetic.md#the-real-window)

Thus on every primitive full grid
\[
  \prod_e A_e < \prod_e B_e \le (1024/9)^6\prod_e A_e,\qquad
  \min_e (B_e)_{\rm split}\le \min_e B_e
     \le (1024/9)\bigl(\prod_e A_e\bigr)^{1/6}.
\]
In particular a uniform numerator product cap \(B^6\) gives a reduced
denominator cap \(\lfloor1024 B/9\rfloor\) on at least one pair. This
feeds the existing finite-menu reduction through `finite_of_numerator_cap`. Its inputs are
`MarkedWindow`, `LevelFiniteness`, `PairFiniteness` and
`ShiftFiniteness`. The latter three use Faltings and the written genus
calculations. The product estimate already applies before taking the
split parts, so the real sizes of \(J_e\) change a numerator budget by
only an absolute factor. A uniform budget on the reduced numerator product
is still needed. The earlier nonsplit bound also gives the direct
comparison for the minima
\[
  \frac9{1024}\min_e (B_e)_{\rm split}
  \le \min_e A_e \le 576\min_e (B_e)_{\rm split}.
\]
Thus a uniform bound on the smallest numerator would suffice. The
product bound is a stronger sufficient numerical input.
[Finite-menu reduction](../lean/SlopeQuarticReverseArithmeticMenu.lean) · [Nonsplit bound](../lean/SlopeQuarticReverseArithmeticNonsplit.lean)

## What the slope determinants divide

For two lines write \(F_{ij}=\operatorname{numH}(x,y,u,v)\),
\(D_i=\operatorname{discH}(x,y)\), \(D_j=\operatorname{discH}(u,v)\).
Set \(a=xv,\ b=uy,\ t=yv,\ s=xu\), and
\[
 M(a,b,z)=2(a^2+ab+b^2)-3(a+b)z+2z^2,\qquad L(a,b)=(a+b)(a^2+b^2).
\]
The exact complementary numerator has the factorization
\[
  4D_iD_j-F_{ij}^2=(xv-uy)^2Q_{ij},\qquad
  Q_{ij}=4tsM(a,b,t)M(a,b,s)-L(a,b)^2 .
\]
For a compatible pair \(Q_{ij}>0\). If an integer \(c\) divides \(xv-uy\)
and is coprime to \(4D_iD_j\), then \(c^2\mid B_e-A_e\).
In particular \(B_e\ge c^2/(1-J_e)\). The analogous statement holds for
all six pairs at once. These divisibilities charge the complementary
numerators \(B_e-A_e\). They give lower estimates for \(B_e\).

The exact common-factor calculation locates the remaining cancellation.
Put \(L_e=4D_iD_j\), \(\delta_e=xv-uy\), and
\(L'_e=L_e/\gcd(\delta_e^2,L_e)\). Then
\[
 B_e=\frac{L_e}{\gcd(F_{ij}^2,L_e)}
     =\frac{L'_e}{\gcd(Q_{ij},L'_e)}.
\]
Indeed \(\gcd(F_{ij}^2,L_e)=\gcd(\delta_e^2Q_{ij},L_e)\), and
\(\gcd(a b,c)=\gcd(a,c)\gcd(b,c/\gcd(a,c))\).
A bound based on the determinant contribution therefore still needs a
large common divisor between \(Q_{ij}\) and \(L'_e\) for at least one pair,
unless \(L'_e\) itself is bounded. The cube equations do not make \(F\)
identically divisible by the slope determinant even as an algebraic
identity away from cube collisions. For example, take real rows of cubes
\((t,t+1/4,t+1)\); the slope \(q(t)\) is continuous on the real line.
It satisfies \(q(-1)<1/4<q(0)\), and \(q(t)\to1/4\) from above as
\(t\to+\infty\). For sufficiently large \(t_1>1\), the intermediate value
theorem gives \(t_2\in(-1,0)\) with \(q(t_2)=q(t_1)\). The choice can
avoid \(t_2=-1/4\) since \(q(-1/4)>1/4\). Take a third start
\(t_3>t_1+1\). This exact full grid has nine distinct nonzero values
and two equal slopes. At that pair \(F=-2\sqrt{D_iD_j}\ne0\),
as also follows by rescaling the two slope coordinates to coincide.
This written sign-changing example concerns polynomial divisibility from
the equations. The positive integer grid problem imposes arithmetic and
order conditions beyond this algebraic test.

The product of the three complementary invariants on one axis is
\[
 \prod_{i<j}(1-J_{ij})=
 \left(\frac{\prod_{i<j}(x_i y_j-x_j y_i)}
                  {8D_0D_1D_2}\right)^2\prod_{i<j}Q_{ij}.
\]
For the actual root differences the two determinant products are
`rowAffineProduct` and `colAffineProduct`. Their established joint
upper bound is \(4V_HV_V<(\det(g)\,\Delta_{11})^3\), where
\(\Delta_{11}\) is the outer mixed root difference. Substitution bounds
the unreduced complementary numerator product by
\((\det(g)\,\Delta_{11})^6\prod_e Q_e/16\). The factors here are
height-dependent. This bound supplies neither a lower bound for
\(\prod_e(1-J_e)\) nor an upper bound for the reduced numerator product
of the \(J_e\) themselves.
[Checked complementary product](../lean/SlopeQuarticReverseJointArithmetic.lean) · [Full-grid determinant bound](../lean/WholeSquareUncreditedGapNormBudget.lean)

## Exact common relations and their limits

On each axis, \(\prod_{i<j}J_{ij}=W^2\), where
\(W=-F_{01}F_{02}F_{12}/(8D_0D_1D_2)>0\).
The three quadratic coefficient vectors \((y_i^4,C_i,x_i^4)\) give
the additional relation
\[
 J_{01}+J_{02}+J_{12}-1-2W
 = \frac{\det(y_i^4,C_i,x_i^4)^2}{4D_0D_1D_2}.
\]
In affine coordinates the determinant is the slope Vandermonde times
\(2(e_1^2-e_2)-3(e_1e_2-e_3)+2(e_2^2-e_1e_3)\), where the \(e_i\)
are the elementary symmetric polynomials of the three slopes. This
shows how the same three differences enter the joint relation after
clearing denominators.

The two relations on an axis alone leave the reduced denominators
unbounded. For rational \(\varepsilon>0\) tending to zero, use
\(1/2-\varepsilon,1/2,1/2+\varepsilon\) as both triples of slopes.
All six marked invariants are rational and approach \(1\).
Each \(J_e\ne1\) by the compatible window, so
\(B_e\ge1/|1-J_e|\) and their minimum tends to infinity. These
rational slope triples illustrate the scope of the common relations.
The nine cubical equations have yet to be imposed on them.

The real-size obstruction also occurs with all nine cubical equations
imposed over \(\mathbb R\). For
\(g_{ij}(\varepsilon)^3=1+\varepsilon(A_i+B_j)\), take fixed
\(A=(0,16,64),B=(0,1,4)\). All nine values are positive and distinct
for \(\varepsilon>0\). A root slope is the ratio of the two cube gaps
times \((g_{i2}^2+g_{i2}g_{i0}+g_{i0}^2)/
(g_{i1}^2+g_{i1}g_{i0}+g_{i0}^2)\), so all six line slopes tend to
\(1/4\). All six \(J_e\) therefore tend to \(1\).
This gives a simultaneous real limit and leaves open the arithmetic
restriction on an actual primitive integer grid.

The absolute bound requires an additional global bound on some reduced
\(J_e\) numerator, or an arithmetic restriction on the six reduced fractions
beyond these complementary divisibilities and triangular identities.
The example over \(\mathbb R\), the rational slope limit, and the geometric
finite-menu input are written arguments.


The module was checked in the original environment with pinned Lean 4.33.1 and Formal
Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
[Source SHA-256 and kernel axiom output](../evidence/SlopeQuarticReverseJointArithmetic.kernel.log)
