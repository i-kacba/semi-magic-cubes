# Integral approximation near the constant cube grid

Let $g$ be a full sorted grid of positive integral roots with additive
cubes. Put $a=g_{00}$, $Z=g_{22}$, and write $U\le V$ for the two outer
cube spans after transposition if necessary. Thus $Z^3=a^3+U+V$.
The target is a positive lower bound for $UV/a^6$ at large primitive
heights.

## Both axes small

The positive adjacent mixed determinant $K$ is divisible by 36. Its
two-sided real evaluation and $16\Delta\le(UV)^3$ give the global floor
$$
 139968\,a^{16}<5(UV)^3 .
$$
This packages the existing determinant estimates into $UV\gg a^{16/3}$,
with loss $2/3$ from the required exponent. If $V<a^3$, then $Z^3<3a^3$,
so in this branch $a$ and $Z$ are comparable. All of these estimates
apply to the nine integral roots simultaneously.
[Mixed determinant](../lean/WholeSquareMixedMinor.lean) · [Integral floor](../lean/WholeSquareNarrowSpan.lean)

There is an exact congruence at the least root. Write $e_{ij}=g_{ij}-a$.
For any adjacent mixed difference $m$ the cube identity gives
$$
 m(e^3)=-3a\,m(e^2)-3a^2m(e).
$$
Hence $3a$ divides every mixed entry of $e^3$, and $9a^2$ divides
its mixed determinant. If either integer is nonzero, its elementary
size bound in the root width $Z-a$ gives only $Z-a\gg a^{1/3}$.
For example $|m(e^3)|\le 2(Z-a)^3$, so the determinant is at most
$8(Z-a)^6$ in absolute value. The nonzero mixed determinant of the
original roots already yields $Z-a\gg a^{2/3}$ by the span floor
in this branch. The residue identity alone supplies no stronger
modulus for the centred expression $5D-(\sum g_{ij})K$.
[Exact congruences](../lean/WholeSquareNarrowSpan.lean) · [Earlier centred bound and nonvanishing issue](WholeSquareCenteredRatio.md)

## A finite check for higher root monomials

At the constant grid write the normalized roots as
\[
 X_{ij}=(1+A_i+B_j)^{1/3},\qquad A_0=B_0=0 .
\]
For a fixed homogeneous integral polynomial of degree $d$ whose
restriction has Taylor order $r$, the size estimate near this grid is
$O(a^d ((U+V)/a^3)^r)$. If its value is a nonzero integer, improving the
balanced mixed-determinant exponent by this argument needs $r>3d$.

The jet calculation tests all homogeneous polynomials in degrees 2
and 3, and all polynomials alternating in the rows and columns in
degrees 2 through 6. The kernel of restriction to Taylor orders
through $3d$ is exactly the part of the cubic rectangle ideal in each
tested space. In particular every polynomial in these spaces with
order above $3d$ vanishes on the full cube grid.

The certificate uses finitely many integer directions in the four
offset coordinates. In each direction the coefficient of order $n$ is
multiplied by $3^n n!$, so all matrix entries are integers. For a
monomial with exponent $k$ at a cell of shift $s$, its scaled series
coefficients start at 1 and satisfy
$b_{n+1}=s(k-3n)b_n$. Products use binomial convolution. The alternating
spaces use signed monomial orbits. A monomial with a negative sign
in its stabilizer has zero projection. Projecting each rectangle
cubic times every monomial of degree $d-3$ spans the alternating ideal
piece. In the orbit basis the stabilizer orders are nonzero column
factors and leave its rank unchanged. The projected ideal is contained
in the jet kernel over $\mathbb Q$. Ranks over the single auxiliary
prime are lower bounds for the rational ranks of the integer matrices.
The sum of the two lower ranks is the dimension in every tested case,
which proves exactness over $\mathbb Q$. This is a finite polynomial
rank calculation, with no search over cube grids at any prime.
[Certificate](../evidence/WholeSquareNarrowSpanJets.py) · [Rank output](../evidence/WholeSquareNarrowSpanJets.compute.log)

At a fixed rational constant point, fixed rational linear forms in
integral monomials have a positive lower magnitude whenever they are
nonzero. A Subspace Theorem small-product test for such forms merely
forces an exact zero. The finite rank calculation covers the indicated
degrees and symmetries. It leaves unrestricted higher degrees
and order estimates tailored to an anisotropic branch open.

## One wide axis

If $V\ge a^3$, the largest cube is at most $3V$. The first root
$b=g_{20}$ on the last row satisfies $2b^3\ge Z^3$. The last row
contains three strictly increasing integral roots, so its root
span is at least two. Factoring its cube difference gives
$U>3Z^2$ and hence $UV>Z^5$.

Write the two adjacent horizontal cube gaps as $dp,dq$ with $d>0$.
For each row the positive integer
$q(g_{i1}-g_{i0})-p(g_{i2}-g_{i1})$ has magnitude at most
$U^3/(36d\,g_{i0}^5)$. This uses the exact sign and size of the
curvature vector. At the last row it gives $36b^5\le(p+q)U^2$.
Thus on the wide-axis branch
$$
 Z^{11}\le(p+q)(UV)^2 .
$$
Only the reduced weight sum of the short axis is needed, with
$d$ equal to its adjacent-gap gcd. A bound on $p+q$ gives
$UV\gg Z^{11/2}$. In the smaller range $(UV)^5\le C Z^{27}$ it
gives the explicit cutoff $Z\le(p+q)^5C^2$. The earlier tensor
curvature result gives $UV\gg a^{11/2}$ at bounded weight sums on
both axes and a comparable cutoff at bounded aspect. The one-axis estimate still has a loss of
at least $1/2$ compared to $a^6$ when $a$ is comparable with $Z$.
Consequently it does not cut off the entire range $CUV\le a^6$
or bound a spectral denominator there.
[Wide-axis floors and cutoff](../lean/WholeSquareNarrowSpan.lean) · [Earlier two-axis cutoff](../lean/WholeSquareTensorCurvatureCutoff.lean) · [Spectral range](WholeSquareSpectralSmithOverlap.md)

## Fixed algebraic directions on the wide axis

Let $\epsilon=U/a^3\le1$, $b_i=g_{i0}/a$ and
$h_i=g_{i2}-g_{i0}$. These are the three ordinary short-axis steps.
In the variables $\bar h_i=h_i/a$ the exact cube equation is
$\epsilon=\bar h_i(3b_i^2+3b_i\bar h_i+\bar h_i^2)$. It gives the
checked error
$$
 0\le \frac{\epsilon}{3b_i^2}-\bar h_i
    \le \frac4{27}\epsilon^2 .
$$
In particular $|h_i-b_i^{-2}h_0|\le(4/27)a\epsilon^2$ by
subtracting the nonnegative errors. Suppose fixed positive
algebraic numbers $\theta_1,\theta_2\ge1$ satisfy
$|b_i-\theta_i|\le B\epsilon$, and suppose
$1,\theta_1^{-2},\theta_2^{-2}$ are linearly independent over $\mathbb Q$.
The inequality $|b^{-2}-\theta^{-2}|\le2|b-\theta|$ for $b,\theta\ge1$
then gives
$$
 |h_i-\theta_i^{-2}h_0|
 \le \left(\frac4{27}+\frac{2B}{3}\right)\frac{U^2}{a^5},
 \qquad h_0\le\frac{U}{3a^2}.
$$
The three fixed independent forms
$h_0,h_1-\theta_1^{-2}h_0,h_2-\theta_2^{-2}h_0$ have product
$O_B(U^5/a^{12})$. Thus for every $\eta>0$ and fixed $L$,
the additional hypothesis $U\le L a^{12/5-\eta}$ puts the integer
step vectors in finitely many proper rational subspaces by the
archimedean Subspace Theorem. The norms of the step vectors are
at most $a$, so the power saving in $a$ gives the required saving
in their norm. On any unbounded-height sequence meeting these
assumptions, the aspect is bounded and the step vectors divided by
$h_0$ converge to $(1,\theta_1^{-2},\theta_2^{-2})$. That limit
lies in none of the proper rational subspaces. This proves
qualitative finiteness for the stated fixed directions and drift
bound. If $V$ is of order $a^3$, the product scale in this result
is $a^{27/5-\eta}$. The assumptions do not hold uniformly across
moving directions.

For a fixed rational direction, strict nonvanishing gives an
effective alternative. It suffices to approximate one other row
with $|b_i-\theta|\le B\epsilon$, where $\theta\ge1$ and
$\theta^{-2}=p/q$ is rational with $q>0$. Apply the same tangent
estimate to both adjacent short-axis gaps, each at most $U$.
At either starting column the normalized roots have changed by
at most $\epsilon/3$. Thus for both adjacent steps
\[
 |h_{ij}-(p/q)h_{0j}|\le
       (2B/3+16/27)\,U^2/a^5 .
\]
The two integer differences $qh_{ij}-ph_{0j}$ cannot both vanish
because the two-row secant determinant is strictly positive.
It follows that
\[
 a^5\le q(2B/3+16/27)U^2 .
\]
In the fixed wide-scale range this again gives a product floor
of order $a^{11/2}$ under the stated drift hypothesis. For the
constant direction $\theta=1$ the automatic drift is of order
$V/a^3$, so the bound only recovers a floor of order $a^5$ for $UV$.
[Nonproportionality of the two integer steps](../lean/WholeSquareNarrowSpan.lean)

Using a single step ratio with Roth gives the smaller threshold
$U\le L a^{7/3-\eta}$ because $h_0=O(U/a^2)$ and the ratio error
is $O(U/a^3)$. Taking the full degree-$d$ monomial basis of the
three step coordinates gives $N=\binom{d+2}{2}$ forms. The
symmetric power of the transformation between the two linear
bases is invertible. The sum of the exponents on the two error
forms in its monomial basis is $2dN/3$, so the resulting product
has the same exponent threshold as the three original forms.
[Checked tangent estimate](../lean/WholeSquareNarrowSpan.lean) · [Schmidt, norm-form equations](https://doi.org/10.2307/1970824)

The uniform lower bound $UV\gg a^6$ remains open. The checked
inequalities yield a numerical cutoff only under the stated
subcritical size and weight assumptions. The Subspace Theorem
application and the interpretation of the polynomial rank
certificate are written arguments.
[Lean](../lean/WholeSquareNarrowSpan.lean) · [Kernel audit](../evidence/WholeSquareNarrowSpan.kernel.log)
