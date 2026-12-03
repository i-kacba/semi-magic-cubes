# Which marked points lift to rectangles and which adjacent marks can coexist?

Write \(m=b+c-a-d\), \(n=b^2+c^2-a^2-d^2\), and \(P=(b-a)(c-a)(d-b)(d-c)\) in a positive additive rectangle of cubes. Its scale-invariant slope is \(z=n/m^2\). In a full grid an odd number of the nine slopes have reduced denominator divisible by three. When all edge products have fourth-power class 9 or 27, adjoining slope residues sometimes determine all nine labels. The existence of a complete grid remains open. [Rectangle identity](../lean/CubeRectangle.lean) · [Arithmetic checks](../evidence/edge_product_grid_checks.py)

## Lean verification status

The pinned Lean 4.33.1 kernel checks the statements listed below. The declarations lie in `OMA.SemiMagicCubes`, under `EdgeGluing`, `SmoothClassDescent`, `QuarticClassDescent` and `SupportedGridShapes`. From `.oma/formal-conjectures` use the temporary `LEAN_PATH` procedure in the README, compiling `EdgeProductGluing`, `SmoothClassDescent` and `QuarticClassDescent` in that order. For `SupportedGridShapes`, also provide checked oleans for `ResearchClaims`, `SixGapProduct` and `EdgeProductThreeTree` with their imports. Each file prints the axioms of its principal results. [Gluing](../lean/EdgeProductGluing.lean) · [Smooth-class reductions](../lean/SmoothClassDescent.lean) · [Quartic descent](../lean/QuarticClassDescent.lean)

| Result | Kernel status |
| --- | --- |
| Actual positive strip and grid | `strip_slopes` checks the enclosing slope, square discriminant and strict inequality. `grid_three_slopes` gives a strictly increasing chain of three actual slopes. `strip_quartic` and `strip_relative_scale` relate the roots to the plane quartic. |
| Smooth fourth-power classes | `smooth_rectangle_classes` proves that every 2,3-supported positive rational cube rectangle has class 9 or 27. `smooth9_example` and `smooth27_example` realize each class. `supported_grid_classes` applies the classification at every rectangle of an ordered grid. `exclusion_twelve`, `exclusion_twenty_seven` and `exclusion_one_hundred_eight` supply the three global descent inputs. `full_bounds_remaining` identifies the four outstanding unmarked assertions for the original `SmoothDescentBounds`. |
| Supported integer grids | `integer_classes` and `supported_shape` connect rational support to `ThreeAdicTree.restrictedRectangleShape` on an actual `SortedRootGrid`. `cross_square_class` determines the square class of each five-cell cross. `supported_counts` gives the exact list of possible pairs of face and cross counts. `six_gap_norm`, `six_gap_inert_even` and `control_gap_squareclass_exclusion` give a restriction on the cube gaps alone. |
| Ranks and marked cosets | `smooth_ranks_one` uses the rank upper bounds and `ShortTwistTorsion`. `marked_smooth_cosets` uses `KummerInput`. These arithmetic hypotheses about the surviving curves remain open in Lean. |
| Exact positive slope interval | `rectangle_threshold` proves its necessary strict inequality. `real_endpoint` identifies the displayed endpoint. `lift_window`, `rational_auxiliary_lift` and `realizes_square_coordinate` check the positive real interval and rational reconstruction. `section_double_x`, `section_double_nonintegral`, `section_one_four_x` and `double_coordinate_squares` check the section arithmetic. `slope_criterion_from_geometry` gives infinitely many distinct normalized coordinates at every permitted rational slope given `IntegralAuxiliaryTorsion` (the required Nagell–Lutz consequence) and `NontorsionDoubleDensity` (the required real elliptic group density). `prescribed_mark_lift` recovers the specified marked point. |
| Concrete examples and independence | `smooth9_example`, `smooth27_example`, `smooth_example_marks` and `repeated_strip_example` check the exact roots, products and coordinates. `reduction11` and `reduction47` check the multiplications in mathlib’s elliptic point groups, including the nonzero order-three residues. `good_group_orders` gives the cardinalities 12 and 48 for the two actual point groups. `independent_mod_torsion` requires `GoodReductions` (the two specialization homomorphisms) and `TorsionExponentFour`. |
| Enclosing exclusions | `primitive_clearing_form` ties coprime integer mixed differences to two actual adjacent slopes. `clearing_unit_congruences`, `clearing_ramified_congruences`, `enclosing_class9_residues` and `enclosing_class27_residues` prove the two residue tests at every relative scale. `enclosing_class9_impossible` and `enclosing_class27_impossible` specialize them to equal slopes. `unequal_unit_example` and `unequal_ramified_example` give actual unequal-slope strips. |
| Grid restrictions at three | `slope_edge_three`, `pole_iff_three_dvd_den`, `odd_number_of_poles`, `elementary_mixed_tie` and `diagonal_minimum_and_unique_pole` apply without any product-class assumption. Given that each product has class 9 or 27, `four_seams_force_outer9` and `four_ramified_seams_force_all9` determine the labels under the stated slope-residue hypotheses. |
| Elliptic exclusions and finiteness | The separate elliptic arguments `enclosing_class9_exclusion` and `enclosing_class27_exclusion` take `NoNonzeroOrdinate (-28)` and `NoNonzeroOrdinate (-236742948)` as hypotheses. `smooth_quartic` verifies the complex Jacobian criterion. `relative_scales_finite` uses `PlaneQuarticFiniteness` for the plane genus formula and Faltings. |
| Nine separately realized marks | `nine_separate_rectangles` assembles nine prescribed admissible marks given auxiliary density, including a square total product. `nine_different_marks` uses `UnboundedMarkedSlopes 9`, the remaining real-component supply claim for the smooth marked coset. |

## Residues on a strip and on the full grid

Write the two adjacent slopes as \(P/C,Q/C\) with integer numerators and common nonzero denominator. Rescale the two positive mixed differences to coprime integers \(A,B\). An enclosing edge product of class \(D\) requires a nonzero rational \(T\) with

\[
 S=C^2(A+B)^4+3(PA^2+QB^2)^2=12DC^2T^4.
\]

- If \(3\nmid C\) and \(P+Q\ne0\bmod3\), then \(S\) is a unit at three when \(A+B\ne0\bmod3\). Otherwise \(A,B\) are both units, and \(S=3\bmod9\). Neither valuation is \(3\bmod4\), the valuation required by \(D=9\).
- If \(3\mid C\) and \(P=Q\ne0\bmod3\), then \(PA^2+QB^2\) is always a unit and \(S=3\bmod9\). For \(D=27\) the right-hand side is \((18CT^2)^2\), which has even valuation.

The first family includes the actual positive strip with rows \((45,162,412)\), \((213,240,430)\). Its adjacent slopes are \(74/50,225/50\), and its enclosing slope is \(783/625\). All three are integral at three. The second family includes the strip \((40,236,1361)\), \((514,530,1385)\). Its adjacent slopes are \(779/675,1475/675\), and its enclosing slope is \(16391/16875\). All three have a pole. The equal-slope results follow by taking \((P,Q,C)=(1,1,1)\) or \((47,47,24)\). [Kernel certificates](../lean/EdgeProductGluing.lean)

For any one rectangle set \(\mu=v_3(m)\), \(\nu=v_3(z)\). The identity \(12P=m^4(1+3z^2)\) gives \(v_3(P)=4\mu-1\) when \(\nu\ge0\), and \(v_3(P)=4\mu+2\nu\) when \(\nu<0\). In particular a class-27 slope is integral at three, while a class-9 slope has a pole of odd order. For arbitrary classes, the edge product has odd valuation exactly when the slope is integral. Across all nine rectangles each of the eighteen root increments occurs twice, so the number of integral slopes is even and the number of poles is odd.

If all four elementary slopes are integral, at least two of their mixed differences have the same valuation. Whenever two integral children have different mixed valuations, the enclosing mixed valuation equals their minimum and their enclosing slope is integral. If the two valuations differ across each of the four seams, all eight proper slopes are integral and the outside is the unique pole. The minima in the two horizontal pairs must then be equal, since unequal minima would also make the outside integral. The seam inequalities place those two minima at diagonally opposite elementary rectangles, strictly below the other two. The positive strip with no poles above shows why a full-grid hypothesis matters. [Kernel certificates](../lean/EdgeProductGluing.lean)

Suppose now that **every product has class 9 or 27**. Write the four elementary slopes with a common denominator \(C\). If \(3\nmid C\) and the two numerators on every horizontal or vertical seam have nonzero sum modulo three, the four elementary rectangles and the four side strips all have class 27. The outside must have class 9. If \(3\mid C\) and the four elementary numerators are all congruent to the same nonzero residue, all eight proper rectangles have class 9. Pole parity forces the ninth to have class 9 as well. These implications require neither rank calculations nor a choice of relative scales. Whether a rational full grid attains either labeling remains open. By `supported_grid_classes`, support on 2 and 3 already suffices for the class hypothesis in both implications. [Grid restrictions](../lean/EdgeProductGluing.lean) · [Support theorem](../lean/QuarticClassDescent.lean)

## Elementary global descent for the three remaining quartics

For each \(c\in\{12,27,108\}\) and every nonzero rational \(s\), the equation \(u^4+cs^4=v^2\) has no rational affine point. Divide by \(s^4\) to normalize to \(s=1\). The case \(u=0\) would make \(c\) a rational square. Clearing denominators in any remaining point gives a primitive solution \(z^2=a^4+cb^4\) with \(a,b,z>0\) and \(\gcd(a,b)=1\). Congruences force \(a,z\) odd, \(b\) even, and \(3\nmid a\). The factors \(r=(z+a^2)/2\) and \(s'=(z-a^2)/2\) are positive and coprime. The nearby coefficient \(c=15\) does admit an affine point, \((u,v)=(7/4,79/16)\), as checked by `global_control`.

- For \(c=4k\), \(k\in\{3,27\}\), the product \(rs'=kb^4\) puts \(k\) entirely in one factor. Since \(r-s'=a^2\) and \(3\nmid a\), reduction modulo three gives \(r=x^4,\ s'=ky^4\). Thus \(a^2=x^4-ky^4\). Now \((x^2+a)/2\) and \((x^2-a)/2\) are positive coprime factors of \(4k(y/2)^4\) with sum \(x^2\). Putting 4 and \(k\) in separate factors would give the odd square \(x^2=4U^4+kV^4\), impossible modulo four. The other allocation gives \(x^2=U^4+4kV^4\) with \(U,V>0\) coprime and \(x<z\).
- For \(c=27\), \(rs'=108(b/2)^4\). The same reduction modulo three leaves two allocations. If \((r,s')=(x^4,108y^4)\), splitting the coprime factors \((x^2+a)/2,(x^2-a)/2\) of \(27y^4\) gives \(x^2=U^4+27V^4\). If \((r,s')=(4x^4,27y^4)\), the coprime odd factors \(2x^2+a,2x^2-a\) instead give \((2x)^2=U^4+27V^4\). In each case \(U,V\) are positive and coprime. The new ordinate, respectively \(x\) or \(2x\), is strictly less than \(z=r+s'\).

Strong induction on the positive integer ordinate closes all three cases. `three_unmarked_bounds` combines these exclusions with `three_quartics_iff_bounds` to prove that every rational affine point on \(Y^2=X^3-108DX\) has \(Y=0\) for \(D\in\{1,4,36\}\). The previous reductions and the even 2-adic valuation of the edge product then leave exactly \(D=9,27\) among the sixteen 2,3-supported fourth-power classes of positive rational cube rectangles. The displayed rectangles below realize both. For an entire supported grid the square product forces an even number of class-27 rectangles. The larger unmarked `SmoothDescentBounds` still requires the four assertions for \(D=2,6,18,216\), all of odd 2-adic valuation. [Quartic descent](../lean/QuarticClassDescent.lean) · [Earlier reductions](../lean/SmoothClassDescent.lean) · [Inert valuation and class parity](../lean/EdgeProductGluing.lean)

## From the 25 face masks to five-cell and six-gap obstructions

Assume a sorted positive integer grid with distinct roots and additive cubes. For each of its nine rectangles assume only \(P=2^i3^j t^4\), with \(0\le i,j<4\) and \(t\in\mathbb Q\). The global descent gives class 9 or 27. For either coefficient \(D\), the fourth power of the reduced denominator of \(t\) divides \(D\), so the denominator is 1. Applying `restrictedRectangleShape` now gives the 25 masks for the actual rational class-27 predicate. [Support and denominator proof](../lean/SupportedGridShapes.lean) · [Tree classification](../lean/EdgeProductThreeTree.lean)

For a row \(i\) and column \(j\), let \(X_{ij}\) be the product of their six positive root differences, three from each line. It depends on five cells. For a rectangle indexed by a row pair \(p\) and column pair \(q\), give it weight 1 if both pairs omit their selected index or both contain it. Give the other four rectangles weight 3. If \(P_{pq}=3^{e_{pq}}t_{pq}^4\), put \(E=\sum_{p,q}w_{pq}e_{pq}\). Then \(X_{ij}^2=3^E z^4\) for some rational \(z\). To see the cancellation, write \(B\) for the product of the four weight-3 faces, and \(O\) for the product of the row and column differences opposite the selected cell. Expanding the eighteen shared edges gives

\[
  \left(\prod_{p,q}P_{pq}^{w_{pq}}\right)O^4=X_{ij}^2 B^4.
\]

Thus \(E\equiv0\pmod4\) makes \(X_{ij}\) a square, and \(E\equiv2\pmod4\) makes it three times a square. For the empty mask, \(E=34\) at every cross. Across the 25 masks, counting the nine crosses gives the following necessary pairs. [Square-class and count proofs](../lean/SupportedGridShapes.lean)

| Number of class-27 rectangles | Number of square crosses |
| ---: | ---: |
| 0 | 0 |
| 4 | 0 |
| 6 | 3 |
| 8 | 4 |

Consequently one square cross already rules out both the empty mask and all nine four-mark masks. Five square crosses rule out every supported completion. The five entries on the first row and column of the certified eight-cube example have \(X_{00}=5540547750545915037225732358285056\). Neither \(X_{00}\) nor \(3X_{00}\) is a square. Those five entries alone exclude every supported completion. [Five-cell exclusion](../lean/SupportedGridShapes.lean) · [Eight-cube control](../lean/ResearchClaims.lean)

Let \(\Delta\) be the product of the six axial **cube** gaps. Multiplying \(X_{00}\) by the six factors \(x^2+xy+y^2\) from the difference-of-cubes formula gives \(\Delta\). Each factor is an Eisenstein norm. A square and three times a square are also norms, so \(\Delta=a^2+ab+b^2\) for rational \(a,b\). In particular \(v_p(\Delta)\) is even for every prime \(p\equiv2\pmod3\), including 2. The eight-cube control has \(v_{11}(\Delta)=1\). This excludes any supported candidate whose gap product is in the same rational square class, including any common rational rescaling of its six gaps. This test allows arbitrary starting cubes. [Gap-product proof](../lean/SupportedGridShapes.lean) · [Definition of the six gaps](../lean/SixGapProduct.lean)

The resulting exclusions concern prescribed crosses or gaps. Which of the 25 masks a complete rational cube grid can realize remains open. The local all-9 controls and the nine separately lifted marks do not determine a rational grid with these shared roots. [Local controls](edge_product_descent.md) · [Separate rational marks and hypotheses](../lean/EdgeProductGluing.lean)

## The two smooth twists have rank one

The following rank and coset arguments concern the two surviving curves. Their Lean versions take the rank bounds, torsion and descent hypotheses listed in the verification table.

Dividing the marked coordinates by 9 and 27 gives the curves \(E_9:Y^2=X^3-12X\) and \(E_{27}:Y^2=X^3-36X\), with \(X=-(m/t)^2/3\) and \(Y=mn/(3t^3)\). The two-isogeny bounds in the descent table give rank at most one on each. The points \((-2,4)\) on \(E_9\) and \(G=(-3,9)\) on \(E_{27}\) have infinite order by the torsion argument for negative quartic twists. Thus both ranks are exactly one. On \(E_9\), the rational two-torsion has order two. Its point \(T=(0,0)\) has descent class \(-3\), and \((-2,4)\) supplies the independent class \(-2\). On \(E_{27}\), the four rational two-torsion points have classes \(1,-1,6,-6\), and \(G\) has class \(-3\). In each case these images already realize the full cardinality of \(E(\mathbb Q)/2E(\mathbb Q)\). The marked class therefore consists exactly of \(T+2E_9(\mathbb Q)\) or \(G+2E_{27}(\mathbb Q)\), respectively, before imposing the positive-slope condition. No generator saturation is needed. [Two-isogeny formula and torsion proof](edge_product_descent.md)

## Exact one-rectangle lifting theorem

Put

\[
 c_* = \frac{2-2^{2/3}}{(2-2^{1/3})^2}=0.7533070166\ldots.
\]

**The slopes of positive rational cube rectangles with four distinct roots are exactly the rationals \(z>c_*\). Each occurs in infinitely many rectangles up to scaling and transposition.**

Normalize \(m=1\). Write the roots as \((a,a+r+1,a+s+1,a+r+s+1)\), where \(r,s>0\) are the two upper root increments. The identities for \(n\) and \(P\) become

\[
 a=\tfrac12(z-1+2rs),\qquad 12r(r+1)s(s+1)=1+3z^2.
\]

Conversely these two equations give the cube-sum identity, because the polynomial \(m^4+3n^2-12P\) equals \(-4m(a^3+d^3-b^3-c^3)\) for arbitrary roots. Put \(w=rs\). At fixed \(w\), the minimum of \(r(r+1)s(s+1)\) is \(w(1+\sqrt w)^2\), attained at \(r=s\). At fixed \(z\), this bounds \(w\) above by the unique \(w_{\max}\) attaining equality. Positive \(a\) is possible precisely when \(w_{\max}>(1-z)/2\). For \(0<z<1\), substituting \(w_0=(1-z)/2\) in the displayed equations gives the equivalent inequality \(6w_0(1+\sqrt{w_0})<1\). At equality the symmetric limiting rectangle has roots proportional to \((0,1,1,\sqrt[3]2)\), giving the stated \(c_*\). The inequality holds for all \(z\ge1\) as well. The threshold exceeds \(3/4\), since \(6(1/8)(1+\sqrt{1/8})>1\).

For the rational converse use

\[
 K=4z^2+4/3,\quad F_z:y^2=x(x+1)(x+K),\quad S=(-4/3,4z/3).
\]

Write \(z=A/B\) in lowest terms. Multiplying \(x,y\) by \(9B^2,27B^3\) gives an integral model \(Y^2=X(X+9B^2)(X+36A^2+12B^2)\). The coefficient of \(X^2\) is divisible by three, so an integral translation gives a short integral Weierstrass equation. Duplication gives \(X(2S)=(9A^2-B^2)^2/(4A^2)\). If \(A\ge2\), a prime divisor of \(A\) survives in the denominator, proving infinite order by Nagell–Lutz. The remaining slope above \(c_*\) with \(A=1\) is 1. Here \(X(4S)=121/400\), giving the same conclusion.

The nonzero even multiples of \(S\) are dense in the identity component of \(F_z(\mathbb R)\), a circle with affine \(x>0\). At every such double the three coordinates \(x,x+1,x+K\) are rational squares by the duplication formula translated to each root. Hence \(U=\sqrt{1+x}\) and \(V=\sqrt{1+K/x}\) can be chosen positive rational. Taking \(r=(U-1)/2,s=(V-1)/2\) gives \(16r(r+1)s(s+1)=K\) as required. The real maximum of \(rs\) occurs at \(U=V\), or \(x=\sqrt K\). For \(z>c_*\), an open interval around this value gives \(a>0\). Omitting the symmetric point gives infinitely many four-distinct rectangles there. Transposition only exchanges \(x\) with \(K/x\).

In particular every rational point of either smooth marked coset with \(Y>0,X<0\) and \(z=3Y/(-3X)^{3/2}>c_*\) lifts to infinitely many actual positive rectangles. Take \(m/t=\sqrt{-3X}\) in the reconstruction. Each coset is dense on its real component and has \(z\to\infty\) as \(X\to 0^-\). Thus either rank-one curve supplies infinitely many *distinct* actual marks. Even nine distinct marks from actual rectangles can coexist on \(E_9\) while satisfying the square-product identity if the shared grid entries are omitted.

For example, \((8289411,21578755,27755286,31366390)\) gives \(P=9\cdot5645640^4\), \(z=47/24\) and \((X,Y)=(-48/49,1128/343)\). The taxicab rectangle \((1,9,10,12)\) gives \(P=27\cdot2^4\), \(z=1\) and \((X,Y)=(-3,9)\). The rational point \((-3,3)\) on \(E_9\) has \(z=1/3\) and fails positivity. [Exact integer checks](../evidence/edge_product_grid_checks.py)

## Two independent marked points on one twist in a genuine strip

The positive root rows \((119,168,668)\), \((378,385,705)\) have identical columnwise cube differences. Their adjacent rectangles have \((m,n,P)=(42,8722,8029\cdot7^4)\) and \((180,69200,8029\cdot20^4)\). The resulting points are \(Q=(-108,9612)\), \(R=(-243,14013)\) on \(Y^2=X^3-108\cdot8029X\).

At the good prime 11 the group has order 12 and \(4Q=4R=(4,1)\). At 47 it has order 48 and \(16Q=(28,32)=-16R\). These are nonzero points of order three. Dependence modulo torsion would yield coprime integers \(u,v\) with \(uQ+vR\) torsion. Rational torsion on this curve is 2-primary, so both projections kill it. The reductions require both \(u+v=0\) and \(u-v=0\) in \(\mathbb F_3\), contradicting coprimality. The class \(8029\) therefore refutes forced dependence for repeated general twists even when the rectangles share an entire side. [Exact reductions](../evidence/edge_product_grid_checks.py)

## Adjacent rectangles impose a genus-three gluing condition

Let two edge-sharing rectangles fill a larger rectangle, with mixed differences \(m_1,m_2>0\) and slopes \(z_1,z_2\). Both mixed differences add across the shared edge, so the enclosing slope is

\[
 z_3=\frac{z_1m_1^2+z_2m_2^2}{(m_1+m_2)^2}.
\]

It is strictly smaller than \(\max(z_1,z_2)\). Starting at the outside of a full grid, splitting once into strips and once into adjacent rectangles forces at least three different slopes. For three specified slopes, the scale ratio \(m_1/m_2\) solves a quadratic whose discriminant divided by four is \(z_3(z_1+z_2)-z_1z_2\), necessarily a rational square.

For prescribed \(z_1,z_2,D\) the permissible relative scales \([h:k]=[m_1:m_2]\) occur on the plane quartic

\[
 (h+k)^4+3(z_1h^2+z_2k^2)^2=12D t^4.
\]

Its binary quartic has four distinct roots. The two factors \((h+k)^2\pm\sqrt{-3}(z_1h^2+z_2k^2)\) share no root, and each has nonzero discriminant since \(z_1+z_2>0\). The plane quartic is therefore smooth of genus three. Faltings's theorem gives finiteness of the possible relative scales for every fixed pair of slopes and every finite set of enclosing classes. The proof gives no uniform bound as the slopes vary.

Two choices of equal child slopes give explicit exclusions at every relative scale. Put \(z_1=z_2=z\), \(U=h+k,V=h-k\). The quartic becomes

\[
 48Dt^4=(4+3z^2)U^4+6z^2U^2V^2+3z^2V^4.
\]

If \(V\ne0\), write \(s=t/V\) and \(v=(4+3z^2)(U/V)^2+3z^2\). Completing the square gives \(v^2=H s^4-12z^2\), where \(H=48D(4+3z^2)\). Hence \((Hs^2,Hsv)\) is a point of nonzero ordinate on \(y^2=x^3-576Dz^2(4+3z^2)x\). The negative twist has only two-primary rational torsion and all torsion points have zero ordinate, by the preceding torsion proof. [Torsion argument](edge_product_descent.md)

- For \(z=1,D=9\), removing fourth powers gives \(y^2=x^3-28x\). Its two-isogeny partner scales to \(y^2=x^3+7x\). The real and modulo-256 tests bound the two descent images by \(\{1,-7\}\) and \(\{1,7\}\), so the rank is zero. For equal scales \(V=0\), the normalized fourth power would be \((1+3(z/2)^2)/(12D)=7/432\). Its valuation at 7 is one. Thus two adjacent rectangles with the marked slope of \((1,9,10,12)\) cannot have an enclosing product in class 9.
- For \(z=47/24,D=27\), scaling gives \(y^2=x^3-236742948x\). PARI's unconditional two-descent routine returns rank bounds \([0,0]\) with the third field equal to 2. For equal scales the same fourth-power test has valuation one at 13. Thus an enclosing product in class 27 is impossible for this pair of slope-\(47/24\) rectangles. The PARI upper bound is used only for this second exclusion. [PARI ellrank documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

Run `python3 -B edge_product_grid_checks.py` for the integer examples, finite group reductions and the first rank-zero certificate. Running with `--pari` and `cypari2` also checks the second rank-zero result. [Verification script](../evidence/edge_product_grid_checks.py)

