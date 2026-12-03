import Mathlib

/-! Degree-one deletion for exact rational fixed-sum rosters. -/

namespace OMA.WitnessRationalSupport

abbrev Triple := ℚ × ℚ × ℚ

def valid (total : ℚ) (edges : List Triple) : Bool :=
  edges.all fun (a,b,c) => decide (0 < a ∧ a < b ∧ b < c ∧ a^3+b^3+c^3=total)

def edge (t : Triple) : Finset ℚ := {t.1, t.2.1, t.2.2}

def Peels : List (Finset ℚ) → Prop
  | [] => True
  | e :: es => (∃ n ∈ e, ∀ f ∈ es, n ∉ f) ∧ Peels es

instance (edges : List (Finset ℚ)) : Decidable (Peels edges) := by
  induction edges with
  | nil => change Decidable True; infer_instance
  | cons e es ih =>
    change Decidable ((∃ n ∈ e, ∀ f ∈ es, n ∉ f) ∧ Peels es)
    haveI := ih
    infer_instance

/-- In a trade, every root of a line is also on a distinct line of the other partition. -/
theorem no_trade_on_peels {rows cols : Fin 3 → Finset ℚ}
    (same : ∀ n, (∃ i, n ∈ rows i) ↔ ∃ j, n ∈ cols j)
    (separate : ∀ i j, rows i ≠ cols j)
    {edges : List (Finset ℚ)} (peel : Peels edges)
    (hr : ∀ i, rows i ∈ edges) (hc : ∀ j, cols j ∈ edges) : False := by
  induction edges with
  | nil => simpa using hr 0
  | cons e es ih =>
    obtain ⟨⟨root, he, hu⟩, htail⟩ := peel
    have keep {f : Finset ℚ} (hm : f ∈ e :: es) (hn : f ≠ e) : f ∈ es :=
      (List.mem_cons.mp hm).resolve_left hn
    apply ih htail
    · intro i
      apply keep (hr i)
      intro hri
      have hmem : root ∈ rows i := by rw [hri]; exact he
      obtain ⟨j, hj⟩ := (same root).mp ⟨i, hmem⟩
      exact hu _ (keep (hc j) (fun hcj => separate i j (hri.trans hcj.symm))) hj
    · intro j
      apply keep (hc j)
      intro hcj
      have hmem : root ∈ cols j := by rw [hcj]; exact he
      obtain ⟨i, hi⟩ := (same root).mpr ⟨j, hmem⟩
      exact hu _ (keep (hr i) (fun hri => separate i j (hri.trans hcj.symm))) hi

def line (f : Fin 3 → ℚ) : Finset ℚ := Finset.univ.image f

theorem mem_line {f : Fin 3 → ℚ} {n : ℚ} : n ∈ line f ↔ ∃ j, f j = n := by
  simp [line]

/-- The exclusion applies to every grid whose six lines are in the supplied roster. -/
theorem no_grid_on_peels {roots : Fin 3 → Fin 3 → ℚ} (inj : roots.Injective2)
    {edges : List (Finset ℚ)} (peel : Peels edges)
    (hr : ∀ i, line (roots i) ∈ edges) (hc : ∀ j, line (fun i => roots i j) ∈ edges) : False := by
  apply no_trade_on_peels ?_ ?_ peel hr hc
  · intro n
    simp only [mem_line]
    exact ⟨fun ⟨i, j, h⟩ => ⟨j, i, h⟩, fun ⟨j, i, h⟩ => ⟨i, j, h⟩⟩
  · intro i j h
    have step : ∀ k : Fin 3, k + 1 ≠ k := by decide
    have hm : roots i (j+1) ∈ line (roots i) := mem_line.mpr ⟨j+1, rfl⟩
    rw [h] at hm
    obtain ⟨k, hk⟩ := mem_line.mp hm
    exact step j (inj hk.symm).2

end OMA.WitnessRationalSupport

#print axioms OMA.WitnessRationalSupport.no_trade_on_peels
#print axioms OMA.WitnessRationalSupport.no_grid_on_peels
