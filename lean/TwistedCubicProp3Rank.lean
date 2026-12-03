import TwistedCubicProp3Elim
import TwistedCubicProp3Vertical

/-!
# Proposition 3: the linear system in the real parts

For each pattern, `M_<pat> y` is the `3 × 3` matrix of the three linear row equations in
`x = (x₁, x₂, x₃)`: `L_<pat>` states `rowL = lin (M m) x` for each row (`ring` identities).

`rank2_<pat>`: for `y₁, y₂, y₃ > 0`, the three cross products of rows of `M` (the columns of
`adj M`) do not all vanish, so `rank M ≥ 2`. This holds for 21 patterns. For `131`, `223`, `300`
and `333` the rank-one locus contains positive points and is not treated. The proofs are
factor-splitting certificates from Singular, as in `TwistedCubicProp3Vertical`.

With `TwistedCubicProp3Elim.par_of_cross_ne`, an admissible solution of such a pattern has
`x = t · c` for a nonzero column `c` of `adj M` (`reduce_<pat>`).
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp3

set_option linter.unusedVariables false

noncomputable section

/-- The vector `(a, b, c)`. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

/-- The linear system of pattern `100`. -/
def M_100 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_100 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_100 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_100 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_100 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_100, vec3] <;> ring

/-- The linear system of pattern `101`. -/
def M_101 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_101 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_101 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_101 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_101 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_101, vec3] <;> ring

/-- The linear system of pattern `103`. -/
def M_103 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_103 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_103 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_103 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_103 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_103, vec3] <;> ring

/-- The linear system of pattern `121`. -/
def M_121 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_121 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_121 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_121 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_121 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_121, vec3] <;> ring

/-- The linear system of pattern `123`. -/
def M_123 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_123 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_123 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_123 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_123 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_123, vec3] <;> ring

/-- The linear system of pattern `130`. -/
def M_130 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_130 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_130 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_130 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_130 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_130, vec3] <;> ring

/-- The linear system of pattern `131`. -/
def M_131 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_131 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_131 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_131 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_131 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_131, vec3] <;> ring

/-- The linear system of pattern `133`. -/
def M_133 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_133 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_133 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_133 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_133 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_133, vec3] <;> ring

/-- The linear system of pattern `200`. -/
def M_200 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_200 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_200 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_200 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_200 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_200, vec3] <;> ring

/-- The linear system of pattern `203`. -/
def M_203 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_203 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_203 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_203 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_203 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_203, vec3] <;> ring

/-- The linear system of pattern `220`. -/
def M_220 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_220 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_220 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_220 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_220 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_220, vec3] <;> ring

/-- The linear system of pattern `221`. -/
def M_221 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_221 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_221 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_221 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_221 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_221, vec3] <;> ring

/-- The linear system of pattern `223`. -/
def M_223 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_223 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_223 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_223 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_223 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_223, vec3] <;> ring

/-- The linear system of pattern `230`. -/
def M_230 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_230 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_230 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_230 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_230 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_230, vec3] <;> ring

/-- The linear system of pattern `231`. -/
def M_231 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_231 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_231 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_231 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_231 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_231, vec3] <;> ring

/-- The linear system of pattern `233`. -/
def M_233 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((1 : ℝ) * y2 + (-1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_233 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_233 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_233 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_233 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_233, vec3] <;> ring

/-- The linear system of pattern `300`. -/
def M_300 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_300 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_300 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_300 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_300 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_300, vec3] <;> ring

/-- The linear system of pattern `301`. -/
def M_301 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_301 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_301 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_301 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_301 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_301, vec3] <;> ring

/-- The linear system of pattern `303`. -/
def M_303 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_303 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_303 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_303 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_303 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_303, vec3] <;> ring

/-- The linear system of pattern `320`. -/
def M_320 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_320 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_320 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_320 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_320 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_320, vec3] <;> ring

/-- The linear system of pattern `321`. -/
def M_321 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_321 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_321 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_321 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_321 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_321, vec3] <;> ring

/-- The linear system of pattern `323`. -/
def M_323 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((-2 : ℝ) * y2 + (2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_323 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_323 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 2) = lin (M_323 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_323 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_323, vec3] <;> ring

/-- The linear system of pattern `330`. -/
def M_330 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (2 : ℝ) * y3 + (-2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (1 : ℝ))

theorem L_330 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_330 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_330 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 0) = lin (M_330 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_330, vec3] <;> ring

/-- The linear system of pattern `331`. -/
def M_331 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((-1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((-2 : ℝ) * y1 + (2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((1 : ℝ) * y1 + (-1 : ℝ))

theorem L_331 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_331 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_331 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 3) (pts x1 y1 x2 y2 x3 y3 1) = lin (M_331 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_331, vec3] <;> ring

/-- The linear system of pattern `333`. -/
def M_333 (y1 y2 y3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => ((-1 : ℝ) * y2 + (1 : ℝ) * y3)
  | 0, 1 => ((-1 : ℝ) * y1 + (1 : ℝ) * y3)
  | 0, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ) * y2)
  | 1, 0 => ((2 : ℝ) * y2 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 1, 1 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 1, 2 => ((-1 : ℝ) * y2 + (-1 : ℝ))
  | 2, 0 => ((1 : ℝ) * y3 + (-1 : ℝ))
  | 2, 1 => ((2 : ℝ) * y1 + (-2 : ℝ) * y3 + (2 : ℝ))
  | 2, 2 => ((-1 : ℝ) * y1 + (-1 : ℝ))

theorem L_333 (x1 y1 x2 y2 x3 y3 : ℝ) :
    rowL (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_333 y1 y2 y3 0) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_333 y1 y2 y3 1) (vec3 x1 x2 x3) ∧
    rowL (pts x1 y1 x2 y2 x3 y3 2) (pts x1 y1 x2 y2 x3 y3 0) (pts x1 y1 x2 y2 x3 y3 1) (pts x1 y1 x2 y2 x3 y3 3) = lin (M_333 y1 y2 y3 2) (vec3 x1 x2 x3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowL, pts, lin, M_333, vec3] <;> ring

/-- Pattern `100`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_100 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_100 y1 y2 y3 1) (M_100 y1 y2 y3 2) = 0 ∧ cross (M_100 y1 y2 y3 2) (M_100 y1 y2 y3 0) = 0 ∧
      cross (M_100 y1 y2 y3 0) (M_100 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_100]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (-4 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (-6 : ℝ) * y2 * y3 ^ 2 + (14 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_100 y1 y2 y3 0) (cross (M_100 y1 y2 y3 1) (M_100 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_100]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((7 / 15 : ℝ)) * e00 + ((19 / 60 : ℝ)) * e01 + ((1 / 5 : ℝ) * y1 + (-9 / 20 : ℝ)) * e02 + ((7 / 15 : ℝ)) * e10 + ((19 / 20 : ℝ) * y1 + (-83 / 60 : ℝ)) * e11 + ((-3 / 4 : ℝ) * y1 + (5 / 4 : ℝ)) * e12 + ((-17 / 20 : ℝ) * y1 + (17 / 20 : ℝ)) * e20 + ((11 / 20 : ℝ) * y1 + (-4 / 5 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `101`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_101 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_101 y1 y2 y3 1) (M_101 y1 y2 y3 2) = 0 ∧ cross (M_101 y1 y2 y3 2) (M_101 y1 y2 y3 0) = 0 ∧
      cross (M_101 y1 y2 y3 0) (M_101 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_101]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (14 : ℝ) * y1 * y2 * y3 + (6 : ℝ) * y1 * y3 ^ 2 + (-4 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (-6 : ℝ) * y2 * y3 ^ 2 + (-4 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_101 y1 y2 y3 0) (cross (M_101 y1 y2 y3 1) (M_101 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_101]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((-5 / 3 : ℝ)) * e00 + ((5 / 6 : ℝ)) * e01 + ((1 / 2 : ℝ)) * e02 + ((-5 / 3 : ℝ)) * e10 + ((-5 / 4 : ℝ) * y1 + (17 / 6 : ℝ)) * e11 + ((5 / 4 : ℝ) * y1 + (-3 / 2 : ℝ)) * e12 + ((5 / 4 : ℝ) * y1 + (-1 / 2 : ℝ)) * e20 + ((-5 / 4 : ℝ) * y1 + (1 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `103`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_103 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_103 y1 y2 y3 1) (M_103 y1 y2 y3 2) = 0 ∧ cross (M_103 y1 y2 y3 2) (M_103 y1 y2 y3 0) = 0 ∧
      cross (M_103 y1 y2 y3 0) (M_103 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_103]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (-14 : ℝ) * y1 * y2 * y3 + (14 : ℝ) * y1 * y2 + (-6 : ℝ) * y1 * y3 ^ 2 + (14 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (-14 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (-6 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_103 y1 y2 y3 0) (cross (M_103 y1 y2 y3 1) (M_103 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_103]; ring
  have hz1 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) ^ 1 * ((3 : ℝ) * y2 + (3 : ℝ) * y3 + (-2 : ℝ)) ^ 1 = 0 := by linear_combination ((-1 : ℝ)) * e21 + ((-1 : ℝ)) * e22
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hz5 : ((3 : ℝ) * y1 + (5 : ℝ) * y3 ^ 2) = 0 := by linear_combination ((2 : ℝ)) * e12 + ((5 / 2 : ℝ)) * e22 + ((1 : ℝ) * y1 + (-7 / 2 : ℝ) * y3 + (-3 / 2 : ℝ)) * hf4
    have hpos : (0 : ℝ) < ((3 : ℝ) * y1 + (5 : ℝ) * y3 ^ 2) := by positivity
    linarith
  · have hf6 : ((3 : ℝ) * y2 + (3 : ℝ) * y3 + (-2 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hz7 : ((1 : ℝ) * y3 + (1 : ℝ)) ^ 1 * ((3 : ℝ) * y3 + (-5 : ℝ)) ^ 1 = 0 := by linear_combination ((-3 : ℝ)) * e12 + ((9 / 2 : ℝ) * y3 + (3 / 2 : ℝ)) * e22 + ((3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-9 / 2 : ℝ) * y3 ^ 2 + (-2 : ℝ) * y3 + (5 / 2 : ℝ)) * hf6
    rcases mul_eq_zero.mp hz7 with hp8 | hf9
    · have hf10 : ((1 : ℝ) * y3 + (1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp8
      have hpos : (0 : ℝ) < ((1 : ℝ) * y3 + (1 : ℝ)) := by positivity
      linarith
    · have hf11 : ((3 : ℝ) * y3 + (-5 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf9
      have hz12 : ((1 : ℝ) * y2 + (1 : ℝ)) = 0 := by linear_combination ((1 / 3 : ℝ)) * hf6 + ((-1 / 3 : ℝ)) * hf11
      have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ)) := by positivity
      linarith

/-- Pattern `121`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_121 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_121 y1 y2 y3 1) (M_121 y1 y2 y3 2) = 0 ∧ cross (M_121 y1 y2 y3 2) (M_121 y1 y2 y3 0) = 0 ∧
      cross (M_121 y1 y2 y3 0) (M_121 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-2 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_121]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (6 : ℝ) * y1 * y3 ^ 2 + (14 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (-4 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (-6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_121 y1 y2 y3 0) (cross (M_121 y1 y2 y3 1) (M_121 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_121]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((217 / 60 : ℝ)) * e00 + ((-133 / 30 : ℝ)) * e01 + ((-7 / 5 : ℝ) * y1 + (23 / 20 : ℝ)) * e02 + ((49 / 30 : ℝ)) * e10 + ((119 / 20 : ℝ) * y1 + (-1 / 60 : ℝ)) * e11 + ((-77 / 20 : ℝ) * y1 + (18 / 5 : ℝ)) * e12 + ((-133 / 20 : ℝ) * y1 + (13 / 20 : ℝ)) * e20 + ((21 / 4 : ℝ) * y1 + (-19 / 4 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `123`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_123 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_123 y1 y2 y3 1) (M_123 y1 y2 y3 2) = 0 ∧ cross (M_123 y1 y2 y3 2) (M_123 y1 y2 y3 0) = 0 ∧
      cross (M_123 y1 y2 y3 0) (M_123 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-2 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_123]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (4 : ℝ) * y1 * y2 * y3 + (-14 : ℝ) * y1 * y2 + (-6 : ℝ) * y1 * y3 ^ 2 + (-4 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_123 y1 y2 y3 0) (cross (M_123 y1 y2 y3 1) (M_123 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_123]; ring
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ)) = 0 := by linear_combination ((7 / 6 : ℝ)) * e01 + ((-5 / 6 : ℝ)) * e02 + ((1 / 3 : ℝ)) * e11 + ((1 / 3 : ℝ)) * e12 + ((-1 : ℝ)) * e20 + ((-1 / 2 : ℝ)) * e22
  have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ)) := by positivity
  linarith

/-- Pattern `130`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_130 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_130 y1 y2 y3 1) (M_130 y1 y2 y3 2) = 0 ∧ cross (M_130 y1 y2 y3 2) (M_130 y1 y2 y3 0) = 0 ∧
      cross (M_130 y1 y2 y3 0) (M_130 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (2 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_130]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (6 : ℝ) * y1 * y2 * y3 + (-14 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (-4 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (-6 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_130 y1 y2 y3 0) (cross (M_130 y1 y2 y3 1) (M_130 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_130]; ring
  have hz1 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := by linear_combination ((-3 / 2 : ℝ)) * e11 + ((1 / 2 : ℝ)) * e12 + ((-3 / 2 : ℝ)) * e20 + ((1 / 2 : ℝ)) * e22
  have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
  linarith

/-- Pattern `133`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_133 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_133 y1 y2 y3 1) (M_133 y1 y2 y3 2) = 0 ∧ cross (M_133 y1 y2 y3 2) (M_133 y1 y2 y3 0) = 0 ∧
      cross (M_133 y1 y2 y3 0) (M_133 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (2 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_133]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (6 : ℝ) * y1 * y3 ^ 2 + (-14 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (4 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_133 y1 y2 y3 0) (cross (M_133 y1 y2 y3 1) (M_133 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_133]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((217 / 60 : ℝ)) * e00 + ((-133 / 30 : ℝ)) * e01 + ((7 / 5 : ℝ) * y1 + (23 / 20 : ℝ)) * e02 + ((-49 / 30 : ℝ)) * e10 + ((119 / 20 : ℝ) * y1 + (1 / 60 : ℝ)) * e11 + ((-77 / 20 : ℝ) * y1 + (-18 / 5 : ℝ)) * e12 + ((-133 / 20 : ℝ) * y1 + (-13 / 20 : ℝ)) * e20 + ((21 / 4 : ℝ) * y1 + (19 / 4 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `200`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_200 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_200 y1 y2 y3 1) (M_200 y1 y2 y3 2) = 0 ∧ cross (M_200 y1 y2 y3 2) (M_200 y1 y2 y3 0) = 0 ∧
      cross (M_200 y1 y2 y3 0) (M_200 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (2 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_200]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (-6 : ℝ) * y1 * y3 ^ 2 + (14 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (-4 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_200 y1 y2 y3 0) (cross (M_200 y1 y2 y3 1) (M_200 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_200]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((217 / 60 : ℝ)) * e00 + ((-133 / 30 : ℝ)) * e01 + ((-7 / 5 : ℝ) * y1 + (23 / 20 : ℝ)) * e02 + ((49 / 30 : ℝ)) * e10 + ((119 / 20 : ℝ) * y1 + (-1 / 60 : ℝ)) * e11 + ((-77 / 20 : ℝ) * y1 + (18 / 5 : ℝ)) * e12 + ((-133 / 20 : ℝ) * y1 + (13 / 20 : ℝ)) * e20 + ((21 / 4 : ℝ) * y1 + (-19 / 4 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `203`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_203 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_203 y1 y2 y3 1) (M_203 y1 y2 y3 2) = 0 ∧ cross (M_203 y1 y2 y3 2) (M_203 y1 y2 y3 0) = 0 ∧
      cross (M_203 y1 y2 y3 0) (M_203 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (2 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_203]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (6 : ℝ) * y1 * y2 * y3 + (-14 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (4 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (-6 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_203 y1 y2 y3 0) (cross (M_203 y1 y2 y3 1) (M_203 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_203]; ring
  have hz1 : ((1 : ℝ) * y1 + (1 : ℝ) * y2) = 0 := by linear_combination ((-3 / 2 : ℝ)) * e11 + ((1 / 2 : ℝ)) * e12 + ((-3 / 2 : ℝ)) * e20 + ((1 / 2 : ℝ)) * e22
  have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ) * y2) := by positivity
  linarith

/-- Pattern `220`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_220 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_220 y1 y2 y3 1) (M_220 y1 y2 y3 2) = 0 ∧ cross (M_220 y1 y2 y3 2) (M_220 y1 y2 y3 0) = 0 ∧
      cross (M_220 y1 y2 y3 0) (M_220 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_220]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (14 : ℝ) * y1 * y2 * y3 + (-6 : ℝ) * y1 * y3 ^ 2 + (-4 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (-4 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_220 y1 y2 y3 0) (cross (M_220 y1 y2 y3 1) (M_220 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_220]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((-5 / 3 : ℝ)) * e00 + ((5 / 6 : ℝ)) * e01 + ((1 / 2 : ℝ)) * e02 + ((-5 / 3 : ℝ)) * e10 + ((-5 / 4 : ℝ) * y1 + (17 / 6 : ℝ)) * e11 + ((5 / 4 : ℝ) * y1 + (-3 / 2 : ℝ)) * e12 + ((5 / 4 : ℝ) * y1 + (-1 / 2 : ℝ)) * e20 + ((-5 / 4 : ℝ) * y1 + (1 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `221`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_221 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_221 y1 y2 y3 1) (M_221 y1 y2 y3 2) = 0 ∧ cross (M_221 y1 y2 y3 2) (M_221 y1 y2 y3 0) = 0 ∧
      cross (M_221 y1 y2 y3 0) (M_221 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_221]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (-4 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (14 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (-6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_221 y1 y2 y3 0) (cross (M_221 y1 y2 y3 1) (M_221 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_221]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((7 / 15 : ℝ)) * e00 + ((19 / 60 : ℝ)) * e01 + ((1 / 5 : ℝ) * y1 + (-9 / 20 : ℝ)) * e02 + ((7 / 15 : ℝ)) * e10 + ((19 / 20 : ℝ) * y1 + (-83 / 60 : ℝ)) * e11 + ((-3 / 4 : ℝ) * y1 + (5 / 4 : ℝ)) * e12 + ((-17 / 20 : ℝ) * y1 + (17 / 20 : ℝ)) * e20 + ((11 / 20 : ℝ) * y1 + (-4 / 5 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `230`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_230 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_230 y1 y2 y3 1) (M_230 y1 y2 y3 2) = 0 ∧ cross (M_230 y1 y2 y3 2) (M_230 y1 y2 y3 0) = 0 ∧
      cross (M_230 y1 y2 y3 0) (M_230 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_230]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-14 : ℝ) * y1 * y2 * y3 + (14 : ℝ) * y1 * y2 + (6 : ℝ) * y1 * y3 ^ 2 + (-14 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (-6 : ℝ) * y2 * y3 ^ 2 + (14 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (-6 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_230 y1 y2 y3 0) (cross (M_230 y1 y2 y3 1) (M_230 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_230]; ring
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) ^ 1 * ((3 : ℝ) * y2 + (-3 : ℝ) * y3 + (2 : ℝ)) ^ 1 = 0 := by linear_combination ((1 : ℝ)) * e21 + ((1 : ℝ)) * e22
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ) * y3) := by positivity
    linarith
  · have hf5 : ((3 : ℝ) * y2 + (-3 : ℝ) * y3 + (2 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hz6 : ((1 : ℝ) * y1 + (1 : ℝ)) = 0 := by linear_combination ((3 / 2 : ℝ)) * e22 + ((-1 : ℝ) * y1 + (-3 / 2 : ℝ) * y3 + (1 / 2 : ℝ)) * hf5
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ)) := by positivity
    linarith

/-- Pattern `231`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_231 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_231 y1 y2 y3 1) (M_231 y1 y2 y3 2) = 0 ∧ cross (M_231 y1 y2 y3 2) (M_231 y1 y2 y3 0) = 0 ∧
      cross (M_231 y1 y2 y3 0) (M_231 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_231]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (4 : ℝ) * y1 * y2 * y3 + (-14 : ℝ) * y1 * y2 + (6 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (-6 : ℝ) * y2 * y3 ^ 2 + (-4 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_231 y1 y2 y3 0) (cross (M_231 y1 y2 y3 1) (M_231 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_231]; ring
  have hz1 : ((1 : ℝ) * y1 + (1 : ℝ)) ^ 1 = 0 := by linear_combination ((7 / 12 : ℝ)) * e01 + ((-1 / 4 : ℝ)) * e02 + ((-5 / 12 : ℝ)) * e11 + ((1 / 12 : ℝ)) * e12 + ((-1 / 4 : ℝ)) * e20 + ((1 / 3 : ℝ)) * e22
  have hf2 : ((1 : ℝ) * y1 + (1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hz1
  have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ)) := by positivity
  linarith

/-- Pattern `233`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_233 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_233 y1 y2 y3 1) (M_233 y1 y2 y3 2) = 0 ∧ cross (M_233 y1 y2 y3 2) (M_233 y1 y2 y3 0) = 0 ∧
      cross (M_233 y1 y2 y3 0) (M_233 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_233]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (4 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (-14 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_233 y1 y2 y3 0) (cross (M_233 y1 y2 y3 1) (M_233 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_233]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((7 / 15 : ℝ)) * e00 + ((19 / 60 : ℝ)) * e01 + ((-1 / 5 : ℝ) * y1 + (-9 / 20 : ℝ)) * e02 + ((-7 / 15 : ℝ)) * e10 + ((19 / 20 : ℝ) * y1 + (83 / 60 : ℝ)) * e11 + ((-3 / 4 : ℝ) * y1 + (-5 / 4 : ℝ)) * e12 + ((-17 / 20 : ℝ) * y1 + (-17 / 20 : ℝ)) * e20 + ((11 / 20 : ℝ) * y1 + (4 / 5 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `301`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_301 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_301 y1 y2 y3 1) (M_301 y1 y2 y3 2) = 0 ∧ cross (M_301 y1 y2 y3 2) (M_301 y1 y2 y3 0) = 0 ∧
      cross (M_301 y1 y2 y3 0) (M_301 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-2 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_301]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (-14 : ℝ) * y1 * y2 + (-6 : ℝ) * y1 * y3 ^ 2 + (4 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_301 y1 y2 y3 0) (cross (M_301 y1 y2 y3 1) (M_301 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_301]; ring
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ)) = 0 := by linear_combination ((-7 / 6 : ℝ)) * e01 + ((5 / 6 : ℝ)) * e02 + ((1 / 3 : ℝ)) * e11 + ((1 / 3 : ℝ)) * e12 + ((1 : ℝ)) * e20 + ((1 / 2 : ℝ)) * e22
  have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ)) := by positivity
  linarith

/-- Pattern `303`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_303 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_303 y1 y2 y3 1) (M_303 y1 y2 y3 2) = 0 ∧ cross (M_303 y1 y2 y3 2) (M_303 y1 y2 y3 0) = 0 ∧
      cross (M_303 y1 y2 y3 0) (M_303 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-2 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_303]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (4 : ℝ) * y1 * y2 * y3 + (6 : ℝ) * y1 * y3 ^ 2 + (-14 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (-4 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_303 y1 y2 y3 0) (cross (M_303 y1 y2 y3 1) (M_303 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_303]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((-217 / 60 : ℝ)) * e00 + ((133 / 30 : ℝ)) * e01 + ((-7 / 5 : ℝ) * y1 + (-23 / 20 : ℝ)) * e02 + ((49 / 30 : ℝ)) * e10 + ((-119 / 20 : ℝ) * y1 + (-1 / 60 : ℝ)) * e11 + ((77 / 20 : ℝ) * y1 + (18 / 5 : ℝ)) * e12 + ((-133 / 20 : ℝ) * y1 + (-13 / 20 : ℝ)) * e20 + ((21 / 4 : ℝ) * y1 + (19 / 4 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `320`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_320 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_320 y1 y2 y3 1) (M_320 y1 y2 y3 2) = 0 ∧ cross (M_320 y1 y2 y3 2) (M_320 y1 y2 y3 0) = 0 ∧
      cross (M_320 y1 y2 y3 0) (M_320 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_320]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-4 : ℝ) * y1 * y2 * y3 + (-14 : ℝ) * y1 * y2 + (6 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (-6 : ℝ) * y2 * y3 ^ 2 + (4 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_320 y1 y2 y3 0) (cross (M_320 y1 y2 y3 1) (M_320 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_320]; ring
  have hz1 : ((1 : ℝ) * y1 + (1 : ℝ)) ^ 1 = 0 := by linear_combination ((-7 / 12 : ℝ)) * e01 + ((1 / 4 : ℝ)) * e02 + ((5 / 12 : ℝ)) * e11 + ((-1 / 12 : ℝ)) * e12 + ((-1 / 4 : ℝ)) * e20 + ((1 / 3 : ℝ)) * e22
  have hf2 : ((1 : ℝ) * y1 + (1 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hz1
  have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ)) := by positivity
  linarith

/-- Pattern `321`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_321 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_321 y1 y2 y3 1) (M_321 y1 y2 y3 2) = 0 ∧ cross (M_321 y1 y2 y3 2) (M_321 y1 y2 y3 0) = 0 ∧
      cross (M_321 y1 y2 y3 0) (M_321 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (3 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (-4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_321]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (14 : ℝ) * y1 * y2 * y3 + (14 : ℝ) * y1 * y2 + (-6 : ℝ) * y1 * y3 ^ 2 + (-14 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (-6 : ℝ) * y2 * y3 ^ 2 + (-14 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_321 y1 y2 y3 0) (cross (M_321 y1 y2 y3 1) (M_321 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_321]; ring
  have hz1 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) ^ 1 * ((3 : ℝ) * y2 + (-3 : ℝ) * y3 + (-2 : ℝ)) ^ 1 = 0 := by linear_combination ((1 : ℝ)) * e21 + ((1 : ℝ)) * e22
  rcases mul_eq_zero.mp hz1 with hp2 | hf3
  · have hf4 : ((1 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hp2
    have hpos : (0 : ℝ) < ((1 : ℝ) * y2 + (1 : ℝ) * y3) := by positivity
    linarith
  · have hf5 : ((3 : ℝ) * y2 + (-3 : ℝ) * y3 + (-2 : ℝ)) = 0 := (pow_eq_zero_iff (n := 1) (by norm_num)).mp hf3
    have hz6 : ((1 : ℝ) * y1 + (1 : ℝ)) = 0 := by linear_combination ((3 / 2 : ℝ)) * e22 + ((1 : ℝ) * y1 + (-3 / 2 : ℝ) * y3 + (-1 / 2 : ℝ)) * hf5
    have hpos : (0 : ℝ) < ((1 : ℝ) * y1 + (1 : ℝ)) := by positivity
    linarith

/-- Pattern `323`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_323 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_323 y1 y2 y3 1) (M_323 y1 y2 y3 2) = 0 ∧ cross (M_323 y1 y2 y3 2) (M_323 y1 y2 y3 0) = 0 ∧
      cross (M_323 y1 y2 y3 0) (M_323 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e20 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e21 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (3 : ℝ) * y2 ^ 2 + (-3 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have e22 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (3 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_323]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-14 : ℝ) * y1 * y2 * y3 + (6 : ℝ) * y1 * y3 ^ 2 + (4 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (-4 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_323 y1 y2 y3 0) (cross (M_323 y1 y2 y3 1) (M_323 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_323]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((5 / 3 : ℝ)) * e00 + ((-5 / 6 : ℝ)) * e01 + ((-1 / 2 : ℝ)) * e02 + ((-5 / 3 : ℝ)) * e10 + ((5 / 4 : ℝ) * y1 + (17 / 6 : ℝ)) * e11 + ((-5 / 4 : ℝ) * y1 + (-3 / 2 : ℝ)) * e12 + ((5 / 4 : ℝ) * y1 + (1 / 2 : ℝ)) * e20 + ((-5 / 4 : ℝ) * y1 + (-1 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `330`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_330 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_330 y1 y2 y3 1) (M_330 y1 y2 y3 2) = 0 ∧ cross (M_330 y1 y2 y3 2) (M_330 y1 y2 y3 0) = 0 ∧
      cross (M_330 y1 y2 y3 0) (M_330 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e01 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (3 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e02 : ((4 : ℝ) * y1 * y2 + (-4 : ℝ) * y1 * y3 + (4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (-4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (6 : ℝ) * y3 + (-3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e10 : ((-3 : ℝ) * y1 ^ 2 + (-2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e11 : ((1 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e12 : ((2 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 * y3 + (-1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (3 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_330]; ring
  have edet : ((-6 : ℝ) * y1 ^ 2 * y2 + (6 : ℝ) * y1 ^ 2 * y3 + (-6 : ℝ) * y1 ^ 2 + (-6 : ℝ) * y1 * y2 ^ 2 + (4 : ℝ) * y1 * y2 * y3 + (-4 : ℝ) * y1 * y3 + (6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (-14 : ℝ) * y2 * y3 + (6 : ℝ) * y2 + (6 : ℝ) * y3 ^ 2 + (-6 : ℝ) * y3) = 0 := by
    have h : lin (M_330 y1 y2 y3 0) (cross (M_330 y1 y2 y3 1) (M_330 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_330]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((-7 / 15 : ℝ)) * e00 + ((-19 / 60 : ℝ)) * e01 + ((-1 / 5 : ℝ) * y1 + (9 / 20 : ℝ)) * e02 + ((-7 / 15 : ℝ)) * e10 + ((-19 / 20 : ℝ) * y1 + (83 / 60 : ℝ)) * e11 + ((3 / 4 : ℝ) * y1 + (-5 / 4 : ℝ)) * e12 + ((-17 / 20 : ℝ) * y1 + (17 / 20 : ℝ)) * e20 + ((11 / 20 : ℝ) * y1 + (-4 / 5 : ℝ)) * e22
  exact one_ne_zero hz

/-- Pattern `331`: `rank M ≥ 2` for positive `y`. -/
theorem rank2_331 {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    ¬ (cross (M_331 y1 y2 y3 1) (M_331 y1 y2 y3 2) = 0 ∧ cross (M_331 y1 y2 y3 2) (M_331 y1 y2 y3 0) = 0 ∧
      cross (M_331 y1 y2 y3 0) (M_331 y1 y2 y3 1) = 0) := by
  rintro ⟨c0, c1, c2⟩
  have e00 : ((-2 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e01 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (1 : ℝ) * y2 * y3 + (3 : ℝ) * y2 + (-1 : ℝ) * y3 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e02 : ((-4 : ℝ) * y1 * y2 + (4 : ℝ) * y1 * y3 + (-4 : ℝ) * y1 + (4 : ℝ) * y2 * y3 + (4 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (3 : ℝ)) = 0 := by
    have h := congrFun c0 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e10 : ((3 : ℝ) * y1 ^ 2 + (2 : ℝ) * y1 * y2 + (-3 : ℝ) * y1 * y3 + (-3 : ℝ) * y1 + (-2 : ℝ) * y2 * y3 + (-2 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e11 : ((-1 : ℝ) * y1 * y2 + (-1 : ℝ) * y1 + (-1 : ℝ) * y2 * y3 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c1 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e12 : ((-2 : ℝ) * y1 * y2 + (3 : ℝ) * y1 * y3 + (1 : ℝ) * y1 + (2 : ℝ) * y2 * y3 + (2 : ℝ) * y2 + (-3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c1 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e20 : ((1 : ℝ) * y1 * y2 + (1 : ℝ) * y1 * y3 + (-1 : ℝ) * y2 + (-1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 0
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e21 : ((-2 : ℝ) * y1 * y2 + (2 : ℝ) * y1 * y3 + (-2 : ℝ) * y1 + (-3 : ℝ) * y2 ^ 2 + (3 : ℝ) * y2 * y3 + (-3 : ℝ) * y2 + (1 : ℝ) * y3) = 0 := by
    have h := congrFun c2 1
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have e22 : ((2 : ℝ) * y1 * y2 + (-2 : ℝ) * y1 * y3 + (2 : ℝ) * y1 + (-3 : ℝ) * y2 * y3 + (1 : ℝ) * y2 + (3 : ℝ) * y3 ^ 2 + (-3 : ℝ) * y3) = 0 := by
    have h := congrFun c2 2
    simp only [Pi.zero_apply] at h
    rw [← h]; simp only [cross, M_331]; ring
  have edet : ((6 : ℝ) * y1 ^ 2 * y2 + (-6 : ℝ) * y1 ^ 2 * y3 + (6 : ℝ) * y1 ^ 2 + (6 : ℝ) * y1 * y2 ^ 2 + (-14 : ℝ) * y1 * y2 * y3 + (6 : ℝ) * y1 * y3 ^ 2 + (-4 : ℝ) * y1 * y3 + (-6 : ℝ) * y1 + (-6 : ℝ) * y2 ^ 2 * y3 + (-6 : ℝ) * y2 ^ 2 + (6 : ℝ) * y2 * y3 ^ 2 + (4 : ℝ) * y2 * y3 + (-6 : ℝ) * y2 + (6 : ℝ) * y3) = 0 := by
    have h : lin (M_331 y1 y2 y3 0) (cross (M_331 y1 y2 y3 1) (M_331 y1 y2 y3 2)) = 0 := by
      rw [c0]; simp [lin]
    rw [← h]; simp only [lin, cross, M_331]; ring
  have hz : (1 : ℝ) = 0 := by linear_combination ((5 / 3 : ℝ)) * e00 + ((-5 / 6 : ℝ)) * e01 + ((-1 / 2 : ℝ)) * e02 + ((5 / 3 : ℝ)) * e10 + ((5 / 4 : ℝ) * y1 + (-17 / 6 : ℝ)) * e11 + ((-5 / 4 : ℝ) * y1 + (3 / 2 : ℝ)) * e12 + ((5 / 4 : ℝ) * y1 + (-1 / 2 : ℝ)) * e20 + ((-5 / 4 : ℝ) * y1 + (1 : ℝ)) * e22
  exact one_ne_zero hz

/-- **Remaining input for pattern `100`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_100 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 0) y1 (t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 1) y2 (t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 0) y1 (t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 1) y2 (t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 2) y3) 1 0 0

/-- **Reduction for pattern `100`.** `Rest_100` implies that pattern `100` has no admissible
solution: `x = 0` is excluded by `vert_100`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_100 (hR : Rest_100) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 0 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_100 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_100 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_100 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_100 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_100 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_100 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_100 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_100 y1 y2 y3 i) (M_100 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_100 y1 y2 y3 1) (M_100 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_100 y1 y2 y3 2) (M_100 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_100 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `101`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_101 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 0) y1 (t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 1) y2 (t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 0) y1 (t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 1) y2 (t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 2) y3) 1 0 1

/-- **Reduction for pattern `101`.** `Rest_101` implies that pattern `101` has no admissible
solution: `x = 0` is excluded by `vert_101`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_101 (hR : Rest_101) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 0 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_101 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_101 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_101 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_101 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_101 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_101 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_101 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_101 y1 y2 y3 i) (M_101 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_101 y1 y2 y3 1) (M_101 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_101 y1 y2 y3 2) (M_101 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_101 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `103`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_103 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 0) y1 (t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 1) y2 (t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 0) y1 (t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 1) y2 (t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 2) y3) 1 0 3

/-- **Reduction for pattern `103`.** `Rest_103` implies that pattern `103` has no admissible
solution: `x = 0` is excluded by `vert_103`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_103 (hR : Rest_103) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 0 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_103 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_103 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_103 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_103 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_103 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_103 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_103 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_103 y1 y2 y3 i) (M_103 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_103 y1 y2 y3 1) (M_103 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_103 y1 y2 y3 2) (M_103 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_103 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `121`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_121 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 0) y1 (t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 1) y2 (t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 0) y1 (t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 1) y2 (t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 2) y3) 1 2 1

/-- **Reduction for pattern `121`.** `Rest_121` implies that pattern `121` has no admissible
solution: `x = 0` is excluded by `vert_121`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_121 (hR : Rest_121) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 2 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_121 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_121 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_121 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_121 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_121 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_121 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_121 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_121 y1 y2 y3 i) (M_121 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_121 y1 y2 y3 1) (M_121 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_121 y1 y2 y3 2) (M_121 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_121 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `123`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_123 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 0) y1 (t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 1) y2 (t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 0) y1 (t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 1) y2 (t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 2) y3) 1 2 3

/-- **Reduction for pattern `123`.** `Rest_123` implies that pattern `123` has no admissible
solution: `x = 0` is excluded by `vert_123`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_123 (hR : Rest_123) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 2 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_123 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_123 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_123 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_123 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_123 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_123 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_123 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_123 y1 y2 y3 i) (M_123 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_123 y1 y2 y3 1) (M_123 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_123 y1 y2 y3 2) (M_123 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_123 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `130`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_130 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 0) y1 (t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 1) y2 (t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 0) y1 (t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 1) y2 (t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 2) y3) 1 3 0

/-- **Reduction for pattern `130`.** `Rest_130` implies that pattern `130` has no admissible
solution: `x = 0` is excluded by `vert_130`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_130 (hR : Rest_130) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 3 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_130 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_130 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_130 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_130 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_130 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_130 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_130 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_130 y1 y2 y3 i) (M_130 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_130 y1 y2 y3 1) (M_130 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_130 y1 y2 y3 2) (M_130 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_130 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `133`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_133 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 0) y1 (t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 1) y2 (t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 0) y1 (t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 1) y2 (t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 2) y3) 1 3 3

/-- **Reduction for pattern `133`.** `Rest_133` implies that pattern `133` has no admissible
solution: `x = 0` is excluded by `vert_133`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_133 (hR : Rest_133) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 1 3 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_133 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_133 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_133 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 1).mp (h.1)).1
    rw [show oth 0 1 = (2, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_133 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_133 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_133 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_133 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_133 y1 y2 y3 i) (M_133 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_133 y1 y2 y3 1) (M_133 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_133 y1 y2 y3 2) (M_133 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_133 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `200`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_200 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 0) y1 (t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 1) y2 (t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 0) y1 (t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 1) y2 (t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 2) y3) 2 0 0

/-- **Reduction for pattern `200`.** `Rest_200` implies that pattern `200` has no admissible
solution: `x = 0` is excluded by `vert_200`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_200 (hR : Rest_200) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 0 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_200 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_200 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_200 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_200 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_200 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_200 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_200 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_200 y1 y2 y3 i) (M_200 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_200 y1 y2 y3 1) (M_200 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_200 y1 y2 y3 2) (M_200 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_200 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `203`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_203 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 0) y1 (t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 1) y2 (t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 0) y1 (t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 1) y2 (t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 2) y3) 2 0 3

/-- **Reduction for pattern `203`.** `Rest_203` implies that pattern `203` has no admissible
solution: `x = 0` is excluded by `vert_203`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_203 (hR : Rest_203) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 0 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_203 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_203 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_203 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_203 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_203 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_203 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_203 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_203 y1 y2 y3 i) (M_203 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_203 y1 y2 y3 1) (M_203 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_203 y1 y2 y3 2) (M_203 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_203 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `220`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_220 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 0) y1 (t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 1) y2 (t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 0) y1 (t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 1) y2 (t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 2) y3) 2 2 0

/-- **Reduction for pattern `220`.** `Rest_220` implies that pattern `220` has no admissible
solution: `x = 0` is excluded by `vert_220`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_220 (hR : Rest_220) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 2 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_220 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_220 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_220 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_220 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_220 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_220 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_220 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_220 y1 y2 y3 i) (M_220 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_220 y1 y2 y3 1) (M_220 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_220 y1 y2 y3 2) (M_220 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_220 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `221`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_221 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 0) y1 (t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 1) y2 (t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 0) y1 (t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 1) y2 (t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 2) y3) 2 2 1

/-- **Reduction for pattern `221`.** `Rest_221` implies that pattern `221` has no admissible
solution: `x = 0` is excluded by `vert_221`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_221 (hR : Rest_221) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 2 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_221 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_221 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_221 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_221 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_221 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_221 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_221 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_221 y1 y2 y3 i) (M_221 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_221 y1 y2 y3 1) (M_221 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_221 y1 y2 y3 2) (M_221 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_221 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `230`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_230 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 0) y1 (t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 1) y2 (t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 0) y1 (t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 1) y2 (t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 2) y3) 2 3 0

/-- **Reduction for pattern `230`.** `Rest_230` implies that pattern `230` has no admissible
solution: `x = 0` is excluded by `vert_230`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_230 (hR : Rest_230) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 3 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_230 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_230 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_230 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_230 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_230 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_230 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_230 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_230 y1 y2 y3 i) (M_230 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_230 y1 y2 y3 1) (M_230 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_230 y1 y2 y3 2) (M_230 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_230 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `231`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_231 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 0) y1 (t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 1) y2 (t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 0) y1 (t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 1) y2 (t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 2) y3) 2 3 1

/-- **Reduction for pattern `231`.** `Rest_231` implies that pattern `231` has no admissible
solution: `x = 0` is excluded by `vert_231`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_231 (hR : Rest_231) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 3 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_231 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_231 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_231 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_231 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_231 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_231 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_231 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_231 y1 y2 y3 i) (M_231 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_231 y1 y2 y3 1) (M_231 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_231 y1 y2 y3 2) (M_231 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_231 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `233`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_233 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 0) y1 (t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 1) y2 (t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 0) y1 (t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 1) y2 (t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 2) y3) 2 3 3

/-- **Reduction for pattern `233`.** `Rest_233` implies that pattern `233` has no admissible
solution: `x = 0` is excluded by `vert_233`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_233 (hR : Rest_233) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 2 3 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_233 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_233 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_233 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 2).mp (h.1)).1
    rw [show oth 0 2 = (1, 3) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_233 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_233 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_233 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_233 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_233 y1 y2 y3 i) (M_233 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_233 y1 y2 y3 1) (M_233 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_233 y1 y2 y3 2) (M_233 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_233 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `301`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_301 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 0) y1 (t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 1) y2 (t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 0) y1 (t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 1) y2 (t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 2) y3) 3 0 1

/-- **Reduction for pattern `301`.** `Rest_301` implies that pattern `301` has no admissible
solution: `x = 0` is excluded by `vert_301`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_301 (hR : Rest_301) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 0 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_301 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_301 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_301 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_301 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_301 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_301 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_301 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_301 y1 y2 y3 i) (M_301 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_301 y1 y2 y3 1) (M_301 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_301 y1 y2 y3 2) (M_301 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_301 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `303`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_303 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 0) y1 (t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 1) y2 (t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 0) y1 (t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 1) y2 (t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 2) y3) 3 0 3

/-- **Reduction for pattern `303`.** `Rest_303` implies that pattern `303` has no admissible
solution: `x = 0` is excluded by `vert_303`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_303 (hR : Rest_303) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 0 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_303 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_303 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_303 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_303 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 0).mp (h.2.1)).1
    rw [show oth 1 0 = (2, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_303 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_303 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_303 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_303 y1 y2 y3 i) (M_303 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_303 y1 y2 y3 1) (M_303 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_303 y1 y2 y3 2) (M_303 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_303 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `320`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_320 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 0) y1 (t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 1) y2 (t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 0) y1 (t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 1) y2 (t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 2) y3) 3 2 0

/-- **Reduction for pattern `320`.** `Rest_320` implies that pattern `320` has no admissible
solution: `x = 0` is excluded by `vert_320`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_320 (hR : Rest_320) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 2 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_320 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_320 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_320 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_320 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_320 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_320 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_320 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_320 y1 y2 y3 i) (M_320 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_320 y1 y2 y3 1) (M_320 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_320 y1 y2 y3 2) (M_320 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_320 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `321`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_321 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 0) y1 (t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 1) y2 (t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 0) y1 (t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 1) y2 (t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 2) y3) 3 2 1

/-- **Reduction for pattern `321`.** `Rest_321` implies that pattern `321` has no admissible
solution: `x = 0` is excluded by `vert_321`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_321 (hR : Rest_321) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 2 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_321 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_321 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_321 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_321 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_321 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_321 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_321 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_321 y1 y2 y3 i) (M_321 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_321 y1 y2 y3 1) (M_321 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_321 y1 y2 y3 2) (M_321 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_321 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `323`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_323 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 0) y1 (t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 1) y2 (t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 0) y1 (t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 1) y2 (t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 2) y3) 3 2 3

/-- **Reduction for pattern `323`.** `Rest_323` implies that pattern `323` has no admissible
solution: `x = 0` is excluded by `vert_323`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_323 (hR : Rest_323) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 2 3 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_323 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_323 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_323 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_323 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 2).mp (h.2.1)).1
    rw [show oth 1 2 = (0, 3) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_323 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 3).mp (h.2.2)).1
    rw [show oth 2 3 = (0, 1) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_323 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_323 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_323 y1 y2 y3 i) (M_323 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_323 y1 y2 y3 1) (M_323 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_323 y1 y2 y3 2) (M_323 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_323 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `330`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_330 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 0) y1 (t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 1) y2 (t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 0) y1 (t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 1) y2 (t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 2) y3) 3 3 0

/-- **Reduction for pattern `330`.** `Rest_330` implies that pattern `330` has no admissible
solution: `x = 0` is excluded by `vert_330`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_330 (hR : Rest_330) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 3 0 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_330 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_330 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_330 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_330 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_330 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 0).mp (h.2.2)).1
    rw [show oth 2 0 = (1, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_330 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_330 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_330 y1 y2 y3 i) (M_330 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_330 y1 y2 y3 1) (M_330 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_330 y1 y2 y3 2) (M_330 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_330 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

/-- **Remaining input for pattern `331`**: no admissible solution has `x = t (Mᵢ × Mⱼ)` with
`t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is not yet certified. -/
def Rest_331 : Prop :=
  ∀ y1 y2 y3 t : ℝ, ∀ i j : Fin 3, cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) ≠ 0 → t ≠ 0 →
    Adm (pts (t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 0) y1 (t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 1) y2 (t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 2) y3) →
    ¬ Sys (pts (t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 0) y1 (t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 1) y2 (t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 2) y3) 3 3 1

/-- **Reduction for pattern `331`.** `Rest_331` implies that pattern `331` has no admissible
solution: `x = 0` is excluded by `vert_331`, and otherwise `rank M ≥ 2` gives `x = t c`. -/
theorem noSol_331 (hR : Rest_331) {x1 y1 x2 y2 x3 y3 : ℝ} (hA : Adm (pts x1 y1 x2 y2 x3 y3)) :
    ¬ Sys (pts x1 y1 x2 y2 x3 y3) 3 3 1 := by
  intro h
  by_cases hx : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    exact vert_331 hA h
  have hy1 : 0 < y1 := by simpa [pts] using hA.1 1
  have hy2 : 0 < y2 := by simpa [pts] using hA.1 2
  have hy3 : 0 < y3 := by simpa [pts] using hA.1 3
  obtain ⟨E0, E1, E2⟩ := L_331 x1 y1 x2 y2 x3 y3
  have l0 : lin (M_331 y1 y2 y3 0) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 0 3).mp (h.1)).1
    rw [show oth 0 3 = (1, 2) from rfl] at r
    rw [← E0]; exact r
  have l1 : lin (M_331 y1 y2 y3 1) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 1 3).mp (h.2.1)).1
    rw [show oth 1 3 = (0, 2) from rfl] at r
    rw [← E1]; exact r
  have l2 : lin (M_331 y1 y2 y3 2) (vec3 x1 x2 x3) = 0 := by
    have r := ((Row_iff hA.1 2 1).mp (h.2.2)).1
    rw [show oth 2 1 = (0, 3) from rfl] at r
    rw [← E2]; exact r
  have fin : ∀ i j : Fin 3, lin (M_331 y1 y2 y3 i) (vec3 x1 x2 x3) = 0 →
      lin (M_331 y1 y2 y3 j) (vec3 x1 x2 x3) = 0 → cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) ≠ 0 → False := by
    intro i j li lj hc
    obtain ⟨t, ht⟩ := par_of_cross_ne li lj hc
    have h1 : x1 = t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 0 := ht 0
    have h2 : x2 = t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 1 := ht 1
    have h3 : x3 = t * cross (M_331 y1 y2 y3 i) (M_331 y1 y2 y3 j) 2 := ht 2
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    rw [h1, h2, h3] at hA h
    exact hR y1 y2 y3 t i j hc ht0 hA h
  by_cases c0 : cross (M_331 y1 y2 y3 1) (M_331 y1 y2 y3 2) = 0
  · by_cases c1 : cross (M_331 y1 y2 y3 2) (M_331 y1 y2 y3 0) = 0
    · exact fin 0 1 l0 l1 (fun c2 => rank2_331 hy1 hy2 hy3 ⟨c0, c1, c2⟩)
    · exact fin 2 0 l2 l0 c1
  · exact fin 1 2 l1 l2 c0

end

end OMA.SemiMagicCubes.TwistedCubicProp3

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_100

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_101

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_103

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_121

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_123

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_130

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_133

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_200

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_203

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_220

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_221

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_230

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_231

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_233

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_301

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_303

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_320

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_321

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_323

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_330

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms noSol_331

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_100

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_101

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_103

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_121

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_123

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_130

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_131

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_133

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_200

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_203

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_220

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_221

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_223

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_230

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_231

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_233

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_300

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_301

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_303

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_320

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_321

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_323

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_330

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_331

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms L_333

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_100

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_101

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_103

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_121

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_123

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_130

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_133

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_200

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_203

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_220

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_221

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_230

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_231

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_233

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_301

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_303

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_320

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_321

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_323

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_330

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms rank2_331
