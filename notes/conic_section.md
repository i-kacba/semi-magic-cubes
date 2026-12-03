# Smooth real conics through a positive distinct grid

This formalizes the smooth-conic case of [conic_exclusion.md](conic_exclusion.md), including the local plane-section step that [ConicGridRigidity.lean](../lean/ConicGridRigidity.lean) took as its premise. Lean 4.33.1 checks all of it with standard axioms only. [Kernel output](../evidence/conic_section_lean.log)

## Statements

| File | Declarations |
| --- | --- |
| [ConicSectionLines.lean](../lean/ConicSectionLines.lean) | `line_classification`: a rank-two quadruple of real binary linear forms lies on `a³+b³=c³+d³` exactly when `a=c, b=d` or `a=d, b=c` or `a=-b, c=-d`. Zero and proportional forms are allowed. `no_rankTwo_line_through_positive`: no such line passes through a point with `a, b > 0`, `a ≠ c`, `a ≠ d`. |
| [ConicSectionPlane.lean](../lean/ConicSectionPlane.lean) | Veronese model `X = (s², st, t²)`, conic `X₀X₂ = X₁²`, dual form `Gver`. `plane_ideal`: if the conic lies in the surface, the section cubic equals `q · resid` with an explicit linear form. `exists_cubeF_ne_of_rank3`: at rank three the section cubic is nonzero (the surface contains no plane). `residual_lines`: the residual line is one of the three real lines. `dual_diag` and `planeSection_of_rank3`: at rank three, `PlaneSection Gver` holds and all four triple determinants are nonzero. `not_rank2`: rank two is impossible at a positive distinct point. `intersection_cases`: every intersection is either rank three with `PlaneSection`, or rank one. |
| [ConicSectionGlobal.lean](../lean/ConicSectionGlobal.lean) | `no_real_conic`: suppose the nine root coordinates are binary quadratics in the parametrization, every point of the conic is semi-magic, two of the coordinates are not proportional, and the values at `(s₀ : t₀)` are positive and distinct. Then we have a contradiction. A rank-one intersection propagates through adjacent intersections until all nine forms are proportional. Then `no_conic_of_planeSections` applies. |
| [ConicSectionNormal.lean](../lean/ConicSectionNormal.lean) | `no_real_conic_of_equation`: the same contradiction for a conic `XᵀAX = 0` with `A` symmetric and `det A ≠ 0`, written in arbitrary coordinates of its plane, with the nine root coordinates as linear forms on that plane. The rational parametrization through `P` is constructed explicitly. |

## Remaining inputs

- Singular conics (line pairs, double lines, conics without a smooth real point) are covered by [conic_projective.md](conic_projective.md). [plane_equation.md](plane_equation.md) derives the coordinate data from an actual plane of `ℝ⁹` and its equation.
- The original existence problem remains open. These results exclude only smooth real conics of solutions through a positive distinct point.
