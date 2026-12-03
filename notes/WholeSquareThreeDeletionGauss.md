# The three deletion forms and a fourth canonical form

For a prime divisor of the root fourfold with moving column shape, the three row-deletion forms belong to a four-coordinate canonical system. Its map is the Gauss map of a hypersurface in a fixed fourth power of an elliptic curve, after a cubic shape extension. Finite connected stabilizer of that hypersurface implies general type downstairs. A physical nonsplit family with three dominant deletions has all four forms proportional. Its smooth model still has general type by an independent ramification calculation. Thus even the enlarged degree-one canonical system can lose all three dimensions of the map. [Earlier deletion and multisection reduction](WholeSquarePhysicalDivisors.md) · [Earlier slope threshold](WholeSquareRationalRowDivisors.md#the-missing-inequality-for-a-nonsplit-multisection)

## The four forms

Work in characteristic zero and let `D` be a geometrically prime threefold meeting the positive distinct chamber. Sort columns at a physical point and let their offsets be `0,d,e`. Write `λ=e/d`, `t_i=x_{i0}³/d`, `p_i=x_{i0}x_{i1}x_{i2}/d`, where the row index is `i=0,1,2`. These readings are independent of projective scale and satisfy `p_i³=t_i(t_i+1)(t_i+λ)`. On a chosen component `D^*` of the extension adjoining `k³=λ(λ−1)`, put
$$
 E:\ v^3=u(u+1),\quad
 Q=(λ-1,k),\quad
 P_i=(u_i,v_i)=\left(\frac{(λ-1)t_i}{t_i+λ},
                       \frac{k p_i}{t_i+λ}\right).
$$
Use the branch point `O=(0,0)` as origin on `E`. Its phase automorphism is `σ(u,v)=(u,ζv)`. These four marks are the weighted row and shape readings. Here they give an absolute generically finite map to the closure `S` of the image in `A=E_Q×E_0×E_1×E_2`. Indeed `Q` recovers the shape and the scale extension, and each `u_i` recovers the corresponding start by the inverse Möbius map. Once `λ,t_0,t_1,t_2` are fixed there are finitely many projective root phases. Thus `S` is a hypersurface of `A`. When the extension has degree three, its deck action rotates all four marks by `σ`. [Weighted reads in the earlier product](WholeSquareFullEllipticProduct.md#the-covers-and-their-inverses) · [Polynomial identities and recovery](../lean/WholeSquareThreeDeletionGauss.lean)

Let `η_Q,η_i` be the pullbacks of `du/v²` from the four factors of `A`. The form `η_Q∧η_j∧η_k` is a nonzero constant multiple of the canonical form pulled back by deleting the remaining row, whenever the deletion is dominant. To see the normalization, the two-strip residue form in the root chart with pivot `x_j0=1` is the wedge of the differentials of `(1/t_j, λ/t_j,t_k/t_j)` divided by the product of the squares of its other five roots, up to a nonzero constant. The change to `(λ,t_j,t_k)` contributes `t_j^(-4)` in the numerator, and the denominator is `p_j²p_k²/t_j⁴`. In the four-elliptic chart,
$$
 η_Q=\frac{dλ}{k^2},\qquad
 η_i=\frac{k\,dt_i}{p_i^2}\pmod {dλ},\qquad
 η_Q\wedge η_j\wedge η_k
   =\frac{dλ\wedge dt_j\wedge dt_k}{p_j^2p_k^2}.
$$
The three deletion forms are therefore the three coordinate wedges containing `η_Q`. The fourth canonical section is `η_0∧η_1∧η_2`, which uses all three rows. [Two-strip crepant model](WholeSquarePhysicalDivisors.md#a-crepant-target-for-every-divisor) · [Scalar checks](../lean/WholeSquareThreeDeletionGauss.lean)

All four forms are regular on a smooth projective model of `D^*` because the map to the abelian variety extends there. The diagonal phase multiplies each invariant one-form by `ζ`, so the wedges of three are invariant. If a form descends through a field extension with ramification index `r`, its order upstairs at a prime over a smooth prime downstairs of order `n` is `rn+r−1`. Regularity upstairs forces `n≥0`. Thus all four are regular canonical sections on every smooth model of `D`. If the cubic class splits in the function field, the construction works directly there. The first-canonical descent uses integrality of `n`; the corresponding assertion for a pluriform must account for the full pluricanonical ramification term. [Extension to an abelian target](translated_pencil.md#2-invariants-valued-in-curves-are-constant) · [Tame ramification](https://stacks.math.columbia.edu/tag/0EXT) · [Integral-order check](../lean/WholeSquareThreeDeletionGauss.lean)

The four wedge coordinates are the rank-three tangent minors of `S⊂A`, up to the conventional signs. Their ratios are the translated tangent hyperplane, namely the Gauss map of `S`. Put `s=dim Stab⁰(S)`. Its Gauss map factors through the quotient by this stabilizer, and the quotient hypersurface has finite stabilizer. The abelian Gauss-map theorem gives image dimension `3−s`. In particular,
$$
 \kappa(D)\ge 3-s,\qquad s=0\Longrightarrow D\text{ is of general type}.
$$
For the three original ramification divisors, take a common smooth model `Z` of `D` resolving the shape pencil and the deletions. The divisor of each nonzero deletion form is linearly equivalent to `K_Z`. If `F` is a shape fibre, the relative class is `K_{Z/P¹}∼R_i+2F` for every dominant deletion. A positive weighted sum of the three `R_i` just changes the multiple of `K_Z`. The improvement above comes from the rational map of the sections, with one additional coordinate. [Weissauer, nondegeneracy of the abelian Gauss map](https://arxiv.org/abs/1110.0095)

## A physical family with constant canonical map in these coordinates

Let `T=(-1,0)∈E`, a nonzero fixed point of the phase. Take
$$
 S_T:\quad P_0+P_1+P_2=[3]Q+T .
$$
This is a smooth translate of an abelian threefold and is stable under the diagonal `σ`. It projects isomorphically to each triple `(Q,P_j,P_k)`. Every prime component of a generic root lift, descended to the root fourfold, has three dominant deletions. The wedges on `S_T` are all nonzero and proportional by `η_0+η_1+η_2=3η_Q). In particular all three deletion forms give the same divisor on a common smooth model, and the fourth form supplies no additional independent section.

The family meets the positive distinct chamber. The real map `u:E(ℝ)→P¹(ℝ)` is a homeomorphism since each finite real value of `u` gives a unique real `v`, and the point at infinity is unique. Parametrize the real elliptic group by a circle of length one, oriented to move to positive `u` from `O`. Its three phase-fixed points are the three torsion marks dividing the circle into thirds. The positive arc `u>0` is `(0,1/3)` and the angle of `T` is `−1/3` modulo one. Choose the angle of `Q` as `1/9+ε` and the angles of the three `P_i` as `ε/2, ε, 3ε/2`, with small positive `ε`. Their sum is `[3]Q+T`. We have `0<u_i<u(Q)`, and `t_i=λu_i/(u(Q)-u_i)` are strictly increasing positive starts tending to zero. The first column gap is one and the second tends to a strictly positive value. For small `ε` the width of the starts is less than either gap. The real positive cube roots then give nine distinct values, and their products give exactly the chosen real elliptic marks by uniqueness of the real cube root. The root and marked covers are étale over this nonzero chart with the three shape marks removed. A component through the constructed point therefore gives a threefold dominating `S_T`.

The lifts are nonsplit over every generic retained pair. Over the geometric generic shape, the missing-row graph `P_i=Q` is `P_j+P_k=[2]Q+T` in the two elliptic factors. It projects onto both factors. Its generic point avoids the one-coordinate branch divisors of the two independent retained curve covers `C_λ²→E²`. It remains a simple pole of `t_i` on this cover, because `u` is unramified at the generic `Q` and the sum map is smooth. Adjoining the missing row on `C_λ` requires a cube root of `t_i`, so every lifted component has degree at least three over the retained product. The descended prime family therefore has the stated nonsplit property on all three pairs. [Ordering inequalities](../lean/WholeSquareThreeDeletionGauss.lean) · [The generic shape curve](WholeSquarePhysicalDivisors.md#the-generic-degree-one-test)

## The branch divisors in the four-elliptic coordinates

Put `U=u(Q)`, `g_i=U-u_i`, and `H_{i,a}={P_i=σ^a Q}` on `A`. On the marked field the two within-row cube ratios to the last cell and the cube of the last cell in gap units are
$$
 \frac{t_i}{t_i+λ}=\frac{u_i}{U},\qquad
 \frac{t_i+1}{t_i+λ}=\frac{u_i+1}{U+1},\qquad
 t_i+λ=\frac{λU}{g_i}.
$$
The first two ratios have divisors divisible by three on `A`, since `u,u+1` have triple divisors at the three branch points on `E`. Their projective cube-root extensions are obtained from étale covers of `A`. The other two projective ratios needed for the nine roots are the last-cell ratios, with cubes `g_0/g_i` for `i=1,2`. Thus on a smooth model over any marked image `S`, the ramification index in the root field is three exactly where the three orders of the `g_i` are unequal modulo three. On `A` one has the Cartier divisor identity
$$
 \operatorname{div}(g_i)=\sum_{a=0}^2 H_{i,a}
              -3\bigl(\{Q=\infty\}+\{P_i=\infty\}\bigr).
$$
The graph components come from the three phases of the same `u`-coordinate; their generic orders are simple. This formula can be pulled back to a smooth model of `S), since a physical lift avoids containment in a graph or pole. Actual contact orders on that model, including coincidences of phases and of rows, determine the residue test. [Tame Kummer index](https://stacks.math.columbia.edu/tag/0EXT) · [Readout identities](../lean/WholeSquareThreeDeletionGauss.lean)

For the diagnostic translate `S_T`, the graphs `H_{0,0},H_{1,0},H_{2,1}` restrict to distinct smooth divisors, each distinct from all other graph divisors. Use coordinates `(Q,P_0,P_1)` on `S_T`. Their equations are the zero fibres of `P_0-Q`, `P_1-Q` and `([3]-σ)Q-P_0-P_1+T`. Their joint map to `E³` is a translated isogeny, since the sum has nonzero linear part `1−σ` on `Q`. Therefore the three branches are simple normal crossings and their sum is ample. Each chosen divisor gives a private simple order in the projective row scales. [Independence of the three branch directions](../lean/WholeSquareThreeDeletionGauss.lean)

Their contribution survives the phase quotient in this family. Let `V=S_T/⟨σ⟩), and descend one quarter of their sum to a rational divisor `B` on `V`. It is ample. The quotient has trivial canonical class since `σ` acts by determinant one in dimension three. The descended root field contains the cube roots of the projective value ratios used below. On a smooth graph of `D→V`, the relative canonical coefficient at a valuation of index `e'` over a valuation `v` of `V` is
$$
 e'\bigl(A_V(v)-v(B)\bigr)-1.
$$
Lift `v` to a valuation `w` of `S_T` with index `r`. Quasi-étale pullback gives `A_V(v)-v(B)=(A_{S_T}(w)-w(π^*B))/r`, where `π:S_T→V` is the quotient. The SNC estimate is `w(π^*B)≤A_{S_T}(w)/4`. For `r=1`, this suffices at exceptional places, where `A_{S_T}≥2`. At primes downstairs, the positive-weight branches have index three in the root field. If `r=3`, the centre on `S_T` is phase-fixed and `A_{S_T}(w)≥3). For `A_{S_T}(w)≥4` the SNC bound pays the factor three. The only possible equality `A_{S_T}(w)=3` is the radial exceptional valuation of the blowup of the smooth fixed point. This follows by the discrepancy-two blowup formula and the lower bound two for subsequent exceptional valuations. [Resolution and discrepancies, Kollár–Kovács](https://doi.org/10.1017/CBO9781139547895) · [Numerical quotient bound](../lean/WholeSquareThreeDeletionGauss.lean)

At that radial valuation, the orders on `V` of `(u,u+1)` at a fixed elliptic coordinate are `(1,0),(0,1),(-1,-1)` for the marks `0,-1,∞`, respectively. Upstairs the orders are triple these, since each factor projection from `S_T` is smooth. The equation of `S_T` forbids all three `P_i=Q), as `T≠0`. Thus at least one within-row cube ratio has nonzero order modulo three downstairs. This forces `e'≥3` at each remaining radial valuation. The coefficient is nonnegative for every valuation. Hence the smooth root divisor dominates the pullback of `K_V+B` up to effective rational linear equivalence and is of general type. In fact the graph isogeny has degree three, so the sum of the three graphs has cube `6·3=18` on `S_T`. Since the phase quotient has degree three, `B³=18/(4³·3)=3/32`. The canonical volume is at least `(3/32)·[k(D):k(V)]`. The example detects a failure of the four-section method inside the physical nonsplit class, even where an independent pluricanonical argument succeeds. [Torsion order test](../lean/WholeSquareThreeDeletionGauss.lean)

## The uniform remaining estimate

For positive-dimensional stabilizer of the marked image, the algebra generated by the four displayed sections has at most order `m^(3−s)` growth in degree `m`. Any proof by these maps must find additional pluricanonical sections supplying the lost dimensions. On a common smooth graph with `f:Z^*→S̃` the generically finite map to a resolution of the marked image and `τ:Z^*→Z` the shape extension, the exact bigness test is
$$
 \operatorname{vol}\bigl(f^* K_{\widetilde S}+R_f-R_τ\bigr)>0 .
$$
Here the divisorial branch for `R_f` is measured by the three row orders, and the index-three valuations for the shape extension lie over phase-fixed points on the marked image. Simply adding the three deletion divisors preserves their common class. The diagnostic calculation pays the phase quotient using three independent simple graph divisors and the within-row residue test at the radial valuations. The corresponding bounds for arbitrary positive-stabilizer images and their singularities remain open. Applying the same criterion after transposition restricts a possible exception to positive stabilizer in both axial images. This leaves a narrower geometric class in dimension three, with the same conditional rational nondensity requirement. [Slope equivalent](WholeSquareRationalRowDivisors.md#the-missing-inequality-for-a-nonsplit-multisection)

Lean verifies the weighted elliptic and inverse-ratio identities, the differential scalar factors, descent of integral orders, the three distinct torsion residue pairs, independence of the branch directions, the quotient margin and the chamber inequalities. Extension to abelian targets, the residue differential formula, Gauss nondegeneracy, the real elliptic group parametrization, Kummer branch divisors and log discrepancies are written geometric inputs. [Lean](../lean/WholeSquareThreeDeletionGauss.lean) · [Pinned axiom audit](../evidence/WholeSquareThreeDeletionGauss.kernel.log)
