import Mathlib

/-!
# Proposition 3: eliminating the real parts

Each row of a pattern gives a linear equation `lin (M m) x = 0` in the real parts
`x = (x₁, x₂, x₃)` and a quadratic equation `qf (b m) x + r m = 0` with no linear term. The
coefficients are polynomials in the imaginary parts.

`elim`: if `x ≠ 0`, then `det M = 0`, and for each cross product `c` of two rows of `M` and all
rows `m, n`, `qf (b m) c · r n = qf (b n) c · r m`. These are equations in the imaginary parts
alone. The proof uses `x × (Mᵢ × Mⱼ) = (x·Mⱼ) Mᵢ - (x·Mᵢ) Mⱼ = 0`, so `x ∥ c`, and
`c_l² qf(x) = qf(c_l x) = qf(x_l c) = x_l² qf(c)`.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp3

/-- `a · v`. -/
def lin (a v : Fin 3 → ℝ) : ℝ := a 0 * v 0 + a 1 * v 1 + a 2 * v 2

/-- The quadratic form `Σ_{i ≤ j} b i j vᵢ vⱼ`. -/
def qf (b : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  b 0 0 * v 0 ^ 2 + b 0 1 * v 0 * v 1 + b 0 2 * v 0 * v 2 + b 1 1 * v 1 ^ 2 +
    b 1 2 * v 1 * v 2 + b 2 2 * v 2 ^ 2

/-- The cross product. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- The determinant of the matrix with rows `M 0, M 1, M 2`. -/
def det3 (M : Fin 3 → Fin 3 → ℝ) : ℝ := lin (M 0) (cross (M 1) (M 2))

theorem qf_smul (b : Fin 3 → Fin 3 → ℝ) (t : ℝ) (v : Fin 3 → ℝ) :
    qf b (fun k => t * v k) = t ^ 2 * qf b v := by
  simp only [qf]; ring

/-- `x ⊥ a, b` gives `x ∥ a × b`: `c_l x_k = x_l c_k`. -/
theorem cross_par {a b x : Fin 3 → ℝ} (ha : lin a x = 0) (hb : lin b x = 0) (l k : Fin 3) :
    cross a b l * x k = x l * cross a b k := by
  simp only [lin] at ha hb
  fin_cases l <;> fin_cases k <;> simp [cross] <;>
    first
    | ring1
    | linear_combination (b 0) * ha - (a 0) * hb
    | linear_combination -(b 0) * ha + (a 0) * hb
    | linear_combination (b 1) * ha - (a 1) * hb
    | linear_combination -(b 1) * ha + (a 1) * hb
    | linear_combination (b 2) * ha - (a 2) * hb
    | linear_combination -(b 2) * ha + (a 2) * hb

/-- `det M · x_l` is a combination of the rows `lin (M m) x`. -/
theorem det_mul (M : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (l : Fin 3) :
    det3 M * x l = cross (M 1) (M 2) l * lin (M 0) x + cross (M 2) (M 0) l * lin (M 1) x +
      cross (M 0) (M 1) l * lin (M 2) x := by
  fin_cases l <;> simp [det3, lin, cross] <;> ring

/-- **Elimination of the real parts.** -/
theorem elim (M : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (hL : ∀ m, lin (M m) x = 0) (hQ : ∀ m, qf (b m) x + r m = 0) (hx : x ≠ 0) :
    det3 M = 0 ∧ ∀ i j : Fin 3, ∀ m n : Fin 3,
      qf (b m) (cross (M i) (M j)) * r n = qf (b n) (cross (M i) (M j)) * r m := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx (funext h)
  refine ⟨?_, fun i j m n => ?_⟩
  · have h := det_mul M x l
    rw [hL 0, hL 1, hL 2] at h
    simp only [mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hl
  · set c := cross (M i) (M j)
    have par : (fun k => c l * x k) = fun k => x l * c k :=
      funext fun k => cross_par (hL i) (hL j) l k
    have key : ∀ p, x l ^ 2 * qf (b p) c + c l ^ 2 * r p = 0 := fun p => by
      have e := congrArg (qf (b p)) par
      rw [qf_smul, qf_smul] at e
      linear_combination -e + c l ^ 2 * hQ p
    have hm := key m
    have hn := key n
    have : x l ^ 2 * (qf (b m) c * r n - qf (b n) c * r m) = 0 := by
      linear_combination r n * hm - r m * hn
    have hl2 : x l ^ 2 ≠ 0 := pow_ne_zero 2 hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hl2)

/-- **Parametrization of the kernel.** If `x ⊥ a, b` and `a × b ≠ 0`, then `x = t (a × b)`. -/
theorem par_of_cross_ne {a b x : Fin 3 → ℝ} (ha : lin a x = 0) (hb : lin b x = 0)
    (hc : cross a b ≠ 0) : ∃ t : ℝ, ∀ k, x k = t * cross a b k := by
  obtain ⟨l, hl⟩ : ∃ l, cross a b l ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hc (funext h)
  refine ⟨x l / cross a b l, fun k => ?_⟩
  have e := cross_par ha hb l k
  field_simp
  linear_combination e

end OMA.SemiMagicCubes.TwistedCubicProp3

open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms elim
open OMA.SemiMagicCubes.TwistedCubicProp3 in
#print axioms par_of_cross_ne
