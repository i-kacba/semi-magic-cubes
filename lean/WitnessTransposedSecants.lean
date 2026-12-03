import WitnessFixedColumnTranslateCertified

/-! Fixed two-row translates for alternate column pairs and transposed controls. -/

namespace OMA.WitnessTransposedSecants

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (advance advance_preserves mem_advance third value positive cubeRat cubeRat_pow)

structure Rows where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ

def gap (E : Rows) : ℚ := E.b^3-E.a^3
def offset (E : Rows) : ℚ := E.c^3-E.a^3
def Aligned (E : Rows) : Prop := E.e^3-E.d^3=gap E ∧ E.f^3-E.d^3=offset E
instance (E : Rows) : Decidable (Aligned E) := by unfold Aligned; infer_instance

def seeds (E : Rows) : List Point := [(E.b,E.a),(E.e,E.d),(-E.a,-E.b),(-E.d,-E.e)]
def roundOne (E : Rows) : List Point := advance (1,1) (seeds E)
def roundTwo (E : Rows) : List Point := advance (1,1) (roundOne E)

theorem mem_first {E : Rows} {p : Point} :
    p ∈ roundOne E ↔ p ∈ seeds E ∨ ∃ a ∈ seeds E, ∃ b ∈ seeds E, third (1,1) a b=some p :=
  mem_advance

theorem mem_final {E : Rows} {p : Point} :
    p ∈ roundTwo E ↔ p ∈ roundOne E ∨
      ∃ a ∈ roundOne E, ∃ b ∈ roundOne E, third (1,1) a b=some p :=
  mem_advance

theorem on_gap {E : Rows} (h : Aligned E) {p : Point} (hp : p ∈ roundTwo E) :
    value (1,1) p=gap E := by
  have hs : ∀ q ∈ seeds E, value (1,1) q=gap E := by
    intro q hq
    simp [seeds] at hq
    have he := h.1
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [value,one_mul,gap] at he ⊢ <;> ring_nf at he ⊢ <;> linarith only [he]
  exact advance_preserves (advance_preserves hs) p hp

def forced (E : Rows) (p : Point) : ℚ := p.2^3+offset E

def square (E : Rows) (p : Point) : Fin 3 → Fin 3 → ℚ :=
  ![![E.f^3,E.b^3,p.2^3],![E.a^3,forced E p,E.e^3],![p.1^3,E.d^3,E.c^3]]
def total (E : Rows) (p : Point) : ℚ := E.f^3+E.b^3+p.2^3

theorem six_sums {E : Rows} (h : Aligned E) {p : Point} (hp : value (1,1) p=gap E) :
    (∀ i, ∑ j, square E p i j=total E p) ∧ (∀ j, ∑ i, square E p i j=total E p) := by
  obtain ⟨h₁,h₂⟩ := h
  norm_num [value,gap,offset] at hp h₁ h₂
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [square,total,forced,offset,Fin.sum_univ_three,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> linarith only [hp,h₁,h₂]

def roots (E : Rows) (p : Point) : List ℚ := [E.a,E.b,E.c,E.d,E.e,E.f,p.1,p.2]

def eight (E : Rows) (p : Point) : Prop :=
  (roots E p).all (fun r => decide (0<r))=true ∧ (roots E p).Nodup
instance (E : Rows) (p : Point) : Decidable (eight E p) := by unfold eight; infer_instance

def admissible (E : Rows) (p : Point) : Prop := eight E p ∧ 0<forced E p
instance (E : Rows) (p : Point) : Decidable (admissible E p) := by unfold admissible; infer_instance

def nonintegral (p : Point) : Bool := decide (1<p.1.den ∨ 1<p.2.den)
def lifts (E : Rows) : List Point :=
  (roundTwo E).filter (fun p => decide (admissible E p) && cubeRat (forced E p))

def metrics (E : Rows) : List ℕ :=
  let R := roundTwo E
  [(roundOne E).length,R.length,(R.filter (fun p => decide (positive p))).length,
   (R.filter (fun p => decide (positive p) && nonintegral p)).length,
   (R.filter (fun p => decide (eight E p))).length,
   (R.filter (fun p => decide (admissible E p))).length]

theorem no_completion {E : Rows} (h : lifts E=[]) {p : Point}
    (hp : p ∈ roundTwo E) (ha : admissible E p) : ¬ ∃ r : ℚ, r^3=forced E p := by
  rintro ⟨r,hr⟩
  have hl : p ∈ lifts E := List.mem_filter.mpr ⟨hp,by simp [ha,← hr,cubeRat_pow]⟩
  simpa [h] using hl

def pair02 : Rows := ⟨188,2241,225,279,2242,298⟩
def pair12 : Rows := ⟨225,2241,188,298,2242,279⟩
def below : Rows :=
  ⟨WitnessFixedColumnTranslate.below.2,279,188,WitnessFixedColumnTranslate.below.1,298,225⟩
def above : Rows :=
  ⟨188,WitnessFixedColumnTranslate.above.2,279,225,WitnessFixedColumnTranslate.above.1,298⟩

def gaps : Fin 5 → ℚ :=
  ![WitnessFixedColumnTranslate.H,gap pair02,gap pair12,gap below,gap above]

end OMA.WitnessTransposedSecants

#print axioms OMA.WitnessTransposedSecants.mem_first
#print axioms OMA.WitnessTransposedSecants.mem_final
#print axioms OMA.WitnessTransposedSecants.on_gap
#print axioms OMA.WitnessTransposedSecants.six_sums
#print axioms OMA.WitnessTransposedSecants.no_completion
