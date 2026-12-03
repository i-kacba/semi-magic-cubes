import WitnessTransposedSecants

/-! Testing prime support inherited from six prescribed rational roots. -/

namespace OMA.WitnessTransposedSecants

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (value)

def inputDenominator (E : Rows) : ℕ :=
  [E.a.den,E.b.den,E.c.den,E.d.den,E.e.den,E.f.den].foldl Nat.lcm 1

def DenominatorSupport (E : Rows) : Prop :=
  ∀ p : Point, value (1,1) p=gap E → admissible E p →
    ∀ l : ℕ, l.Prime → (l∣p.1.den ∨ l∣p.2.den) → l∣inputDenominator E

def Control (E : Rows) (p : Point) (l : ℕ) : Prop :=
  p ∈ roundTwo E ∧ admissible E p ∧ l.Prime ∧
    (l∣p.1.den ∨ l∣p.2.den) ∧ ¬ l∣inputDenominator E

instance (E : Rows) (p : Point) (l : ℕ) : Decidable (Control E p l) := by
  unfold Control
  infer_instance

theorem support_false {E : Rows} (ha : Aligned E) {p : Point} {l : ℕ} (h : Control E p l) :
    ¬ DenominatorSupport E := by
  obtain ⟨hm,hp,hprime,hd,hn⟩ := h
  exact fun hs => hn (hs p (on_gap ha hm) hp l hprime hd)

theorem control_verified {E : Rows} (ha : Aligned E) (hl : lifts E=[]) {p : Point} {l : ℕ}
    (h : Control E p l) :
    (∀ i, ∑ j, square E p i j=total E p) ∧
      (∀ j, ∑ i, square E p i j=total E p) ∧ (¬ ∃ r : ℚ, r^3=forced E p) := by
  obtain ⟨hr,hc⟩ := six_sums ha (on_gap ha h.1)
  exact ⟨hr,hc,no_completion hl h.1 h.2.1⟩

end OMA.WitnessTransposedSecants

#print axioms OMA.WitnessTransposedSecants.support_false
#print axioms OMA.WitnessTransposedSecants.control_verified
