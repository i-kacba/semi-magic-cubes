import WholeSquareShiftCurve
import WholeSquarePolarMenu

/-! The exact affine sextic needed by the fixed-line finiteness argument. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftFinitenessBridge

open WholeSquareProjectiveUniform WholeSquareShiftCurve

def points (A B : ℚ) : Set (ℚ × ℚ) :=
  {p | p.2^2 = p.1^6 + A*p.1^3 + B}

def shiftOf (h : ℚ) (p : ℚ × ℚ) : ℚ := (p.2-h+p.1^3)/2-1

/-- Every finite shift is recovered from the sextic, except for the one
branch value removed by the change of chart. Conversely each sextic point
recovers an actual shift of the cyclic quotient. -/
theorem exact_shifts (b c : ℚ) :
    let h := b^3-1
    let k := c^3-1
    shifts b c = insert (-c^3) (shiftOf h '' points (4*k-2*h) (h^2)) := by
  dsimp only
  let h := b^3-1
  let k := c^3-1
  change shifts b c = insert (-c^3) (shiftOf h '' points (4*k-2*h) (h^2))
  ext t
  constructor
  · rintro ⟨y,hy⟩
    by_cases e : t+c^3=0
    · left
      linarith
    · right
      let u := y/(t+c^3)
      have hu : QuotientAt h k (t+1) u := by
        unfold QuotientAt
        dsimp [h,k,u]
        rw [show t+1+(c^3-1)=t+c^3 by ring, show t+1+(b^3-1)=t+b^3 by ring]
        calc
          (t+1)*(t+b^3) = y^3/(t+c^3)^2 := (eq_div_iff (pow_ne_zero 2 e)).mpr hy.symm
          _ = (y/(t+c^3))^3*(t+c^3) := by field_simp [e] <;> ring
      refine ⟨(u,2*(t+1)+h-u^3),sextic_iff.mpr hu,?_⟩
      unfold shiftOf
      dsimp
      ring
  · rintro (rfl | ⟨⟨u,v⟩,hp,rfl⟩)
    · refine ⟨0,?_⟩
      ring
    · let s := (v-h+u^3)/2
      have hv : 2*s+h-u^3 = v := by dsimp [s]; ring
      have sq : Sextic h k u (2*s+h-u^3) := by rw [hv]; exact hp
      have q := sextic_iff.mp sq
      change s*(s+h)=u^3*(s+k) at q
      refine ⟨u*(s+k),?_⟩
      change (u*(s+k))^3 = (s-1+1)*(s-1+b^3)*(s-1+c^3)^2
      rw [show s-1+1=s by ring,show s-1+b^3=s+h by dsimp [h]; ring,
        show s-1+c^3=s+k by dsimp [k]; ring,q]
      ring

/-- For a sextic U^6+A*U^3+B these two scalar tests rule out a common
complex zero with its derivative. -/
theorem no_multiple_root {A B : ℂ} (constant : B ≠ 0) (disc : A^2 ≠ 4*B)
    (x : ℂ) (root : x^6+A*x^3+B=0) : 6*x^5+3*A*x^2 ≠ 0 := by
  intro deriv
  have xn : x ≠ 0 := by
    rintro rfl
    apply constant
    simpa using root
  have prod : (3*x^2)*(2*x^3+A)=0 := by linear_combination deriv
  have lin := (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 xn))
  apply disc
  linear_combination (A+2*x^3)*lin - 4*root

/-- The external rational-point theorem is used only for smooth monic
sextics of this form. It contains no height bound or point enumerator. -/
def SmoothSexticFiniteness : Prop := ∀ A B : ℚ,
  (∀ x : ℂ, x^6+(A:ℂ)*x^3+(B:ℂ)=0 → 6*x^5+3*(A:ℂ)*x^2 ≠ 0) →
  (points A B).Finite

theorem shift_finiteness (f : SmoothSexticFiniteness) : ShiftFiniteness := by
  intro b c hb hc
  let h := b^3-1
  let k := c^3-1
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have hp : 0 < h := by have := mono hb; dsimp [h]; nlinarith
  have hk : h < k := by dsimp [h,k]; linarith [mono hc]
  have D : (4*k-2*h)^2-4*h^2=16*k*(k-h) := by ring
  have delta : (4*k-2*h)^2 ≠ 4*h^2 := by
    have pos : 0 < 16*k*(k-h) := by
      have := hp.trans hk
      exact mul_pos (mul_pos (by norm_num) this) (sub_pos.mpr hk)
    linarith
  have finite := f (4*k-2*h) (h^2) (no_multiple_root
    (by exact_mod_cast (pow_ne_zero 2 hp.ne')) (by exact_mod_cast delta))
  rw [exact_shifts]
  exact (finite.image _).insert _

open WholeSquarePrimitiveFiniteness WholeSquarePolarHeight WholeSquarePolarMenu

/-- The marked row or column may depend on the grid. Only its upper bound
is fixed throughout the family. -/
theorem finite_iff_one_polar (f : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ M : ℤ, ∀ g ∈ candidates, ∃ i : Fin 3,
      lineLast g i ≤ M ∨ lineLast (fun a b => g b a) i ≤ M := by
  constructor
  · intro finite
    obtain ⟨M,cap⟩ := (finite.image (fun g => lineLast g 0)).bddAbove
    exact ⟨M,fun g hg => ⟨0,Or.inl (cap ⟨g,hg,rfl⟩)⟩⟩
  · rintro ⟨M,cap⟩
    exact (one_line_finite (shift_finiteness f) M).subset fun g hg => ⟨hg,cap g hg⟩

#print axioms exact_shifts
#print axioms no_multiple_root
#print axioms shift_finiteness
#print axioms finite_iff_one_polar
end OMA.SemiMagicCubes.WholeSquareShiftFinitenessBridge
