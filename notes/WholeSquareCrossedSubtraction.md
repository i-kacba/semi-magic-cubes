# No common base-point subtraction at the four taxicab crossings

In the chart normalized by the common maximal root, subtracting the base point on the two elliptic sections of a crossing gives different proposed corner roots. The equality divisor in the positive chart is `x=y`. On a positive rational crossing, this diagonal would give a strict arithmetic progression of three cubes. There is also a fixed-edge obstruction to lifting the elliptic operation even if one reads only its proposed edge coordinate. [Lean declarations](../lean/WholeSquareCrossedSubtraction.lean)

## Relation to the earlier descents

`WholeSquareBiaxialDescent` rules out gluing tangent doubles after independent strip rescalings. `WholeSquareCornerDescent` uses a different, idempotent gcd reduction with an additional closure requirement. `WitnessCornerTangent`, `WitnessParametricCorner` and `WitnessCrossAttachments` construct or test selected chord and secant families for the missing cube. `common_sum_incidence` excludes generic closure from multiplications on two sections. Here the anchor is the existing maximal-root point on each section, and the operations are translation by its negative and the signed third-point involution. The comparison uses the two directions of the *same* crossing. [Doubling obstruction](WholeSquareBiaxialDescent.md) · [Integral reduction](WholeSquareCornerDescent.md) · [Tangent family](WitnessCornerTangent.md) · [Parametric corners](WitnessParametricCorner.md) · [Mixed chords](WitnessCrossAttachments.md) · [Generic four-cycle](common_sum_incidence.md)

## Exact corner discrepancies

At one crossing use `0<x,y<1`, `w>0`, and `x³+y³=1+w³`. On `Eₓ : Y³−W³=1−x³`, the flex origin is `(1:1:0)`, the marked point is `Bₓ=(1,x)`, and the crossing gives `P=(y,w)`. The inverse of `(Y,W)` is `(-W,-Y)`, since those two points and the origin lie on the line `W−Y=constant`. The chord used for `P−Bₓ` is through `P` and `−Bₓ=(-x,-1)`. It has slope `m=(1+w)/(x+y)` and intercept `mx−1`. Its third point is `Bₓ−P`. Reflecting that point in the elliptic group gives `P−Bₓ`. [Flex chord group law](https://doi.org/10.1007/978-0-387-09494-6)

The crossing gives `w<x,y`. The identity

\[
 (1+w-x)^3-y^3=-3(1+w)(x-w)(1-x)
\]

then gives `x+y>1+w`, so `0<m<1` and the chord cubic has nonzero leading coefficient. If its third point is `(Sₓ,Tₓ)`, Vieta gives

\[
 S_x=\frac{3m^2(mx-1)}{1-m^3}+x-y,\qquad T_x=mS_x+mx-1.
\]

Lean factors the chord cubic using its two known roots and verifies that the output satisfies the difference equation. The perpendicular direction exchanges `x,y` and has the same slope. The subtracted points have respective corner coordinates `−Sₓ,−Sᵧ`, and the involuted points have `Tₓ,Tᵧ`. Consequently

\[
 (-S_x)-(-S_y)=\frac{(2+m^3)(y-x)}{1-m^3},\qquad
 T_x-T_y=\frac{3m(x-y)}{1-m^3}.
\]

These are the regular-locus tests. Over the positive chart the two factors multiplying the coordinate difference are nonzero. The diagonal there would require `w³+1=2x³` with `0<w<x<1`, excluded for rational cubes by `CubeProgressions.no_positive_rational_cube_progression`. Thus neither operation can supply a common corner even at one positive rational crossing. In each direction `Sₓ,Tₓ<0`, so the involution leaves the positive chart and mixing it with subtraction gives opposite signs at the proposed corner. The theorem on all four crossings needs only the local positive crossing hypotheses. [Chord factorization, discrepancies and exclusion](../lean/WholeSquareCrossedSubtraction.lean)

The two ordered compositions on a single cubic surface also differ. At `(x,y,w)=(3/4,5/6,1/12)`, from `9³+10³=12³+1³`, Lean checks the three necessary regularity conditions and the differing first coordinates of `horizontal∘vertical` and `vertical∘horizontal`. This is a specialization of the two rational maps on the smooth irreducible cubic surface, so it certifies generic noncommutation. [Exact rational specialization](../lean/WholeSquareCrossedSubtraction.lean)

## The branch divisor also obstructs an edge-only lift

Fix any distinct rational `0<x₀<x₁<1`, put `dᵢ=1−xᵢ³`, and let `C` be the projective curve of simultaneous crossing roots for one moving `y`. Its projections `πᵢ:C→Eᵢ`, where `Eᵢ` has equation `Y³−Wᵢ³=dᵢD³`, have degree three. Over the algebraic closure, `πᵢ` adjoins a cube root of `y³−d₁₋ᵢ`. This function has nine simple zeros. The three values of `y` are nonzero and the corresponding three values of `wᵢ` at each are nonzero, so `y` is a local coordinate at these points. At infinity each pole has order three. The branch locus therefore consists of exactly nine points and Riemann–Hurwitz gives genus ten. The branch locus on `Eᵢ` is a union of three line sections `Y=αD`. With the flex origin each line section has group sum zero, so the nine-point sum is zero. [Full shift curve](three_rational_translates.md) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Elliptic line sections](https://doi.org/10.1007/978-0-387-09494-6)

Suppose a rational map `C→C` lifts `P↦P−Bᵢ` on `Eᵢ`. Degrees of compositions force the lift to have degree one, so it is an automorphism and the elliptic map must permute the branch locus. Translating that zero sum would give `9Bᵢ=0`. The same sum test works for `P↦Bᵢ−P`, for `P↦P+Bᵢ`, and for reflection `P↦2Bᵢ−P` about the new origin. Each has a nonzero rational translation term. For the last reflection, `2Bᵢ≠0` because `Bᵢ=(1,xᵢ)` differs from its inverse. [Abstract nine-point group lemma](../lean/WholeSquareCrossedSubtraction.lean)

There is no rational nonidentity 3-torsion on `Eᵢ`. Its rational flexes must satisfy `Y W D=0` by the Hessian criterion. The gap `dᵢ` is a noncube by Fermat at exponent three. Thus the rational flex must be the origin at infinity, as checked by the coordinate lemma. The relation `9Bᵢ=0` then contradicts `Bᵢ≠0` in the rational group. The Lean group proof takes the injection of rational into geometric points as an explicit hypothesis. This avoids applying the no-3-torsion assertion to the geometric group. [Rational flex and group implications](../lean/WholeSquareCrossedSubtraction.lean)

Reading only a new `y` from each translated elliptic output cannot make a family-rational action on the fixed edge either. An identity of those two coordinate functions would retain their rational ordinates and hence give the forbidden lift `C→C`. Each of the two functions `C→P¹` has degree nine. Their coincidence divisor, when testing a fixed edge shape, has degree eighteen by pullback of the diagonal. It bounds the number of coincidences on that fibre. Individual coincidences remain a separate condition from an identity of rational functions.

The same obstruction applies to mixing the two variables on `C×C`. Suppose a rational map `F:C×C→C` has one elliptic projection of the form `πᵢ(F(P,Q))=[n]πᵢ(P)+[m]πᵢ(Q)+B` with fixed integers `n,m` and rational `B`. If `m≠0`, restrict to the generic first input. The resulting map on the genus-ten curve has degree `m²`, so Riemann–Hurwitz forces `m=±1`. It must permute the branch points on the elliptic quotient, hence `9([n]πᵢ(P)+B)=0`. A nonzero `n` would make the nonconstant map `[9n]πᵢ(P)` constant. Therefore `n=0` and `B=0`. Interchanging the inputs covers `m=0,n≠0`. The only nonconstant projections of this affine-linear type are thus one input or its inverse. Inversion sends both positive affine coordinates to negative ones. Using two such nonconstant outputs and retaining distinct positive moving leaves leaves only a column permutation, which preserves projective height. These deductions concern the stated affine-linear quotient operations with one edge fixed. A map that changes both edge shapes through a different correspondence remains outside the test.

The Lean verification uses rational coordinate algebra, Fermat and the no-cube-progression theorem, the finite branch-sum implication, and the exact noncommuting specialization. The smooth projective geometry, Hessian flex criterion, chord group-law interpretation, degree, and branch-divisor arguments are external. [Lean, axiom audit and hashes](../evidence/WholeSquareCrossedSubtraction.kernel.log)
