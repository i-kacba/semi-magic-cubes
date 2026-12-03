# Plane curves given by an equation

[PlaneEquation.lean](../lean/PlaneEquation.lean) connects an actual plane of `P⁸` and an actual plane equation to the coordinate hypotheses of [conic_projective.md](conic_projective.md) and [plane_cubic.md](plane_cubic.md), then applies those theorems. Lean 4.33.1 checks it with standard axioms only. [Kernel output](../evidence/plane_equation_lean.log)

## Setting

- **Root space.** `ℝ⁹ = Fin 3 → Fin 3 → ℝ`, square layout. `rcA i j = Σₖ x_{ik}³ − Σₖ x_{kj}³` is the row-minus-column cubic, a polynomial on `ℝ⁹`.
- **Plane.** A plane of `P⁸` is a 3-dimensional subspace `W ⊆ ℝ⁹`. A basis `b` of `W` gives the linear injection `frame b : ℝ³ → ℝ⁹`. More generally, any linear injection `φ` can be used.
- **Restriction.** `restrict φ p` is the polynomial `p ∘ φ` in the three plane coordinates (`eval_restrict`).
- **Equation.** A plane curve is a homogeneous `G ∈ ℝ[X₀, X₁, X₂]` of any degree `d`. `G = 0` is allowed and stands for the whole plane.
- **Containment (`Contained φ G`).** Every `restrict φ (rcA i j)` lies in the principal ideal `(G)`. This is containment of the scheme `G = 0` in the cube variety. Containment of the real zero set of `G` is weaker and is not used. For example, `X₁² + X₂² = 0` has only one real point (`conjugate_pair_real_locus`).

## Statements

- **`no_plane_curve`.** Take a linear injection `φ`, a homogeneous `G` of any degree with `Contained φ G`, and `P ∈ ℝ³` with `G(P) = 0`. Then the nine coordinates of `φ P` are not all positive and pairwise distinct.
- **`no_plane_curve_subspace`.** The same for a subspace `W` with a basis `b` and a point `v ∈ W` with `G(b-coordinates of v) = 0`. The positivity and distinctness conditions are on `v` itself.
- **Basis change.**
  - `restrict_comp`: restricting along `φ ∘ M` is restricting along `φ`, then substituting `M`.
  - `contained_comp_iff` and `contained_frame_change`: `Contained φ G ↔ Contained (φ ∘ M) (subst M G)` for invertible `M`. For two bases of `W`, `M` is the transition map.
  - `subst_hom`: substitution keeps the degree of `G`.
  - `point_comp`: the point `M⁻¹ P` is the same point of `ℝ⁹` and lies on the substituted curve exactly when `P` lies on `G`.
  - So the hypothesis is a property of `W` and the curve, not of the basis.

## Reduction by degree

`comp_mul` takes homogeneous components of `rcA|_W = G·H`; the restricted cubic is homogeneous of degree 3 (`restrict_hom`).

| Degree of `G` | Restricted cubic | Theorem used |
| --- | --- | --- |
| `G = 0` (the plane) | `0` | `no_plane_cubic_of_mem` |
| `d ≥ 4` | `0` | `no_plane_cubic_of_mem` |
| `d = 3` | `c_{ij} · G` | `no_plane_cubic_of_mem` |
| `d = 2` | `G · ℓ_{ij}` with `ℓ_{ij}` linear; `G = XᵀAX` with `A` symmetric (`eval_deg2`, `eval_deg1`) | `no_plane_quadric` |
| `d = 1` | `0` on the line `G = 0`; the direction `g × P` of the line is not proportional to `P` | moment rigidity of `ConicSingular.lean` (`moments_of_line`, `line_core`, `cramer_ab`) |
| `d = 0` | `G(P) = 0` forces `G = 0` | — |

`emb_of_injective` turns injectivity of `φ` into the hypothesis that three root forms are independent.

## Consequence

No plane curve in `P⁸` lies scheme-theoretically in the cube variety and passes through a point whose nine root coordinates are positive and pairwise distinct, whatever its degree or reducibility. This includes the plane itself.

This is all that is proved here. Curves spanning a `P³` or more, and isolated solutions, are not addressed, and the original existence problem remains open.
