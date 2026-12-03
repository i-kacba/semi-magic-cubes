import WitnessRankTwoGap

/-! The fixed-column-gap section through the two b=2241 rows. -/

namespace OMA.WitnessFixedColumnTranslate

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (advance advance_preserves mem_advance third value positive cubeRat cubeRat_pow)

def H : ℚ := 225^3-188^3
def K : ℚ := 2241^3-188^3
def seeds : List Point := [(225,188),(298,279),(-188,-225),(-279,-298)]
def roundOne : List Point := advance (1,1) seeds
def roundTwo : List Point := advance (1,1) roundOne

theorem mem_first {p : Point} :
    p ∈ roundOne ↔ p ∈ seeds ∨ ∃ a ∈ seeds, ∃ b ∈ seeds, third (1,1) a b=some p :=
  mem_advance

theorem mem_final {p : Point} :
    p ∈ roundTwo ↔ p ∈ roundOne ∨
      ∃ a ∈ roundOne, ∃ b ∈ roundOne, third (1,1) a b=some p :=
  mem_advance

theorem seed_gap : ∀ p ∈ seeds, value (1,1) p=H := by
  have h : seeds.all (fun p => decide (value (1,1) p=H))=true := by decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem on_gap {p : Point} (hp : p ∈ roundTwo) : value (1,1) p=H :=
  advance_preserves (advance_preserves seed_gap) p hp

def forced (p : Point) : ℚ := p.2^3+K

theorem forced_agrees {p : Point} (hp : value (1,1) p=H) :
    forced p=p.1^3+(2241^3-225^3 : ℚ) := by
  norm_num [value,H,K,forced] at hp ⊢
  linarith only [hp]

/-- The row/column permutation from the additive grid, with its forced cell. -/
def square (p : Point) : Fin 3 → Fin 3 → ℚ :=
  ![![2242^3,225^3,p.2^3],![188^3,forced p,298^3],![p.1^3,279^3,2241^3]]

def total (p : Point) : ℚ := 2242^3+225^3+p.2^3

theorem six_sums {p : Point} (hp : value (1,1) p=H) :
    (∀ i, ∑ j, square p i j=total p) ∧ (∀ j, ∑ i, square p i j=total p) := by
  norm_num [value,H] at hp
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [square,total,forced,K,Fin.sum_univ_three,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> linarith only [hp]

def eight (p : Point) : Prop :=
  positive p ∧ ([188,225,2241,279,298,2242,p.1,p.2] : List ℚ).Nodup

instance (p : Point) : Decidable (eight p) := by
  unfold eight
  infer_instance

def nonintegral (p : Point) : Bool := decide (1<p.1.den ∨ 1<p.2.den)
def lifts : List Point := roundTwo.filter (fun p => decide (positive p) && cubeRat (forced p))

theorem mem_lift {p : Point} {r : ℚ} (hp : p ∈ roundTwo) (hpos : positive p)
    (he : r^3=forced p) : p ∈ lifts := by
  apply List.mem_filter.mpr
  exact ⟨hp,by simp [hpos,← he,cubeRat_pow]⟩

theorem forced_non_cube {p : Point} (hn : cubeRat (forced p)=false) :
    ¬ ∃ r : ℚ, r^3=forced p := by
  rintro ⟨r,he⟩
  rw [← he,cubeRat_pow] at hn
  contradiction

def Bracket : Prop :=
  ∀ p : Point, value (1,1) p=H → eight p → (188:ℚ)≤p.2 ∧ p.2≤279

end OMA.WitnessFixedColumnTranslate

#print axioms OMA.WitnessFixedColumnTranslate.mem_first
#print axioms OMA.WitnessFixedColumnTranslate.mem_final
#print axioms OMA.WitnessFixedColumnTranslate.on_gap
#print axioms OMA.WitnessFixedColumnTranslate.forced_agrees
#print axioms OMA.WitnessFixedColumnTranslate.six_sums
#print axioms OMA.WitnessFixedColumnTranslate.mem_lift
#print axioms OMA.WitnessFixedColumnTranslate.forced_non_cube
