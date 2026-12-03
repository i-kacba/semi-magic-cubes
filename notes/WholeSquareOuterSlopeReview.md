# Independent review of the outer-slope fibres

Fix four real slopes \(s_0,s_2,t_0,t_2\) in \((0,1)\). Use the
corner and interpolation conventions from the outer-slope reduction.
Write \(F_0,F_h,F_v\) for its three homogeneous cubics.
[Definitions](WholeSquareOuterSlopeFibers.md)

## Geometric count and boundary multiplicities

Assume \(s_0\ne s_2\) and \(t_0\ne t_2\). On \(B=A\), the
first two equations give \(D^3=C^3=[C,D]_{s_2}^3\). If \(D\ne C\),
the common modulus of \(C,D\) is positive and the strict convex
combination has smaller modulus. Thus \(D=C\), including the case
\(C=0\). On the resulting projective line the remaining cubic is
\([A,C]_{t_0}^3-[A,C]_{t_2}^3\). The two linear forms are independent.
They give three distinct points, with neither form vanishing. Neither
\(A\) nor \(C\) vanishes there, since \(t_0,t_2\) and \(1-t_0,1-t_2\)
are positive and distinct.

In the chart \(A=1\) take \(B-A,D-C,C\) as coordinates. At each
point the first two Jacobian rows have determinant
\(9(s_0-s_2)A^2C^2\) in the first two columns and zero in the
last. The last row has nonzero last entry because the projective
line cubic has a simple root. Thus all three points have local
length one in the full intersection. A positive-dimensional
projective component would meet \(B=A\) and contradict this local
calculation. Bézout gives total length 27; the count includes
multiplicities of the remaining points. Transposition gives another
three simple points on \(C=A\). Their only common point has
\(A=B=C=D\). Thus **at most 22 positive strictly ordered shapes**
remain, including when some of the other points have multiplicity
greater than one. The homogeneous interpolations introduce no divisions.
An ordered positive shape has \(A\ne0\) and lies off both hyperplanes,
and its four corners determine the full boundary. The centre, whenever
required, is uniquely determined over the reals by its cube value.

The unequal-slope hypotheses matter for the geometric claim. If both
pairs are equal, the line \(B=A,D=C\) is part of the fibre. Strictly
sorted positive cubical boundaries satisfy \(s_2<s_0, t_2<t_0\). For
example, horizontal translation of the roots by a positive cube gap
\(V\) is the map \(x\mapsto(x^3+V)^{1/3}\), strictly convex on
positive roots. It places the middle root at a strictly smaller
fraction of the far segment. The omitted parameters therefore have
no such ordered shape.
The Jacobian and projective intersection implications use the usual
Jacobian criterion and Bézout over \(\mathbb C\).
[Existing local certificates](../lean/WholeSquareOuterSlopeFibers.lean) · [Projective intersection](https://stacks.math.columbia.edu/tag/0B1N)

## The real positive fibre can contain two regular shapes

For \(0<A<B<C<D\) and \(A^3+D^3=B^3+C^3\), set
\(H=B^3-A^3\), \(V=C^3-A^3\). Start with the same near slope \(r\)
on each axis and translate the near middle roots by the opposite
cube gaps. The two far slopes are
\[
 f(r)=\frac{([A,B]_r^3+V)^{1/3}-C}{D-C},\qquad
 g(r)=\frac{([A,C]_r^3+H)^{1/3}-B}{D-B}.
\]
Both take values 0 and 1 at the endpoints. At both endpoints the
ratio \(f'/g'\) is
\[
 \frac{(B-A)(D-B)B^2}{(C-A)(D-C)C^2}>1.
\]
To prove the strict inequality, let \(N(X,Y)=X^2+XY+Y^2\).
Factoring the equal cube differences shows the displayed ratio is
the ratio of \(N(A,C)N(C,D)/C^2\) to \(N(A,B)N(B,D)/B^2\).
The difference of these normalized products is
\[
 (C-B)\left(1-\frac{AD}{BC}\right)
 \left((B+C)\left(1+\frac{AD}{BC}\right)+A+D\right)>0,
\]
since \((BC)^3-(AD)^3=(B^3-A^3)(C^3-A^3)>0\). The difference
\(f-g\) is positive near zero and negative near one. At an interior
zero the shape and its transpose have the same four slopes.
[Endpoint comparison and transposition](../lean/WholeSquareOuterSlopeReview.lean)

For an example with no coincident cells and stable under changing
the slopes, take \((A,B,C)=(1,2,3)\) and \(D=34^{1/3}\). The
exact rational interval check brackets a zero of \(f-g\) between
\(317543/1310720\) and \(39693/163840\). Throughout this bracket
the nine real roots have
the strict order \(A<P<R<E<B<S<C<Q<D\), where
\((P,Q)\) are the horizontal middle roots, \((R,S)\) are the
vertical middle roots, and \(E^3=P^3+R^3-A^3\).

For regularity, allow independent near slopes \(s,t\), and vary
\(B,C\) with \(A=1\). Put \(P=[A,B]_s, R=[A,C]_t\),
\(Q^3=P^3+C^3-A^3\), \(S^3=R^3+B^3-A^3\), and
\(f=(Q-C)/(D-C)\), \(g=(S-B)/(D-B)\). Differentiating the cube
identities and the two quotients gives
\[
\begin{aligned}
(D-C)f_B &= sP^2/Q^2-fB^2/D^2, &
(D-C)f_C &= C^2/Q^2-1-f(C^2/D^2-1),\\
(D-B)g_B &= B^2/S^2-1-g(B^2/D^2-1), &
(D-B)g_C &= tR^2/S^2-gC^2/D^2.
\end{aligned}
\]
The interval check bounds \(10^8(f_Bg_C-f_Cg_B)\) between
\(-15005\) and \(-14994\) on the whole bracket. All bounds use rational outward rounding,
with cuberoot endpoints compared by cubing. The intermediate value
and inverse function theorems are external to this certificate.
They give open slope neighbourhoods on both disjoint branches.
Their intersection contains rational slope tuples whose two axis
pairs differ. Thus even rational slope labels admit at least two
strictly ordered, distinct real shapes that are not transposes.
The corners on these branches are algebraic for rational slopes.
The argument supplies no pair of distinct rational corner shapes
for the same rational tuple.
[Exact interval computation](../evidence/WholeSquareOuterSlopeReview.py) · [Output](../evidence/WholeSquareOuterSlopeReview.calculation.log)

## Height recovered from the discarded complex points

The two discarded conjugate pairs can improve the existing
resultant height estimate by one exponent. Use its notation
\(Q_{\mathrm{den}}\) for the product of the four slope denominators
and \(\mathcal R\) for the integral resultant in the four
hyperplane coefficients. The existing estimate is
\(\|\mathcal R\|_1\le 2^{648}120!\,Q_{\mathrm{den}}^{27}\).

On \(B=A\), put \(u=t_0,v=t_2\),
\(N=\operatorname{lcm}(\operatorname{den}u,\operatorname{den}v)\),
and \(u=x/N,v=y/N\) with \(\gcd(x,y,N)=1\). For a nonreal
cube root of unity \(\zeta\), the boundary root \(\gamma=C/A\)
obeys
\[
 w=u-\zeta v=\frac{\zeta-1}{\gamma-1}.
\]
The minimal polynomial of \(w\), before making it primitive,
has coefficient list \(N^2,-N(2x+y),x^2+xy+y^2\). Its content
divides \(N\). Indeed, at \(p^k\Vert N\), content at depth above
\(k\) requires \(2x+y\equiv0\pmod p\), so \(p\nmid x\) and
the norm is congruent to \(3x^2\) modulo \(p\). At \(p=3\), write
\(y=-2x+3j\). The norm has valuation one by the identity
\(x^2+xy+y^2=3x^2+9(j^2-xj)\). No prime outside \(N\) divides
the leading coefficient. The primitive leading coefficient is
therefore at least \(N\). The usual absolute multiplicative height
satisfies \(H(w)^2\ge N\) and
\(H(w)\le 2\sqrt3\,H(\gamma)\).

Let \(p_\gamma\) be the primitive quadratic of \(\gamma\).
Homogenize \(p_\gamma(-X)\), and substitute
\(X=U_A+U_B\), \(Y=U_C+U_D\) for its two variables.
This gives a primitive integral quadratic \(T\) in the four
hyperplane coefficients. The two conjugate linear factors of \(T\)
are exactly the hyperplanes that contain the nonreal boundary
points. Consequently \(T\) divides \(\mathcal R\) over \(\mathbb Z\)
by vanishing and Gauss's lemma. It is primitive because setting
\(U_B=U_D=0\) recovers the primitive binary polynomial.
Writing \(\mathcal M\) for multiplicative Mahler measure, the
coefficient-measure inequality and specialization to
\(p_\gamma(-X)\) give
\[
 \mathcal M(T)\ge 2^{-8}\|T\|_1
   \ge 2^{-8}\mathcal M(p_\gamma) = 2^{-8}H(\gamma)^2
   \ge \frac{N}{12\cdot2^8}.
\]
The transposed quadratic has the corresponding bound for the
horizontal lcm. The quadratics have disjoint linear factors
over \(\mathbb C\), and neither contains the primitive linear
factor associated to a positive rational corner point. These three
factors divide \(\mathcal R\) together. The Mahler measure of the
linear factor is at least the largest primitive corner coordinate
\(M\): integrate in \(U_D\) first, using the one-variable measure
of \(M U_D+c\) at each value of the other variables. Thus if
\(N_h,N_v\) are the two lcms and
\(C_0=2^{648}120!\,(12\cdot2^8)^2\),
\[
 M N_hN_v\le C_0 Q_{\mathrm{den}}^{27}.
\]
One integral realization uses the scale \(\operatorname{lcm}(N_h,N_v)\)
on the primitive corner coordinates. The same integral-cube
argument for the centre and the identity \(\operatorname{lcm}(N_h,N_v)
\gcd(N_h,N_v)=N_hN_v\) give
\(Z\gcd(N_h,N_v)\le C_0 Q_{\mathrm{den}}^{27}\) for a full primitive grid.
This improvement uses the complex boundary factors and the existing
resultant norm estimate. Neither the finite real count nor regular
local inversion yields an upper bound on \(Q_{\mathrm{den}}\)
in terms of \(Z\). The new sufficient power saving would be
\(Q_{\mathrm{den}}\ll Z^{\alpha}\) with \(\alpha<1/27\).
The height argument uses algebraic number heights, Gauss's lemma
and Mahler measure as written external inputs.
[Integral quadratic content](../lean/WholeSquareOuterSlopeReview.lean) · [Original resultant estimate and integral reconstruction](WholeSquareOuterSlopeFibers.md)
