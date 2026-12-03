import WitnessAnchoredOrbitData

/-! Every finite word in the recorded scope excludes a full translated line. -/

namespace OMA.WitnessAnchoredOrbit.Certified

open OMA.WitnessAnchoredOrbit.Data
open OMA.WitnessIndependentAxes (Cubical)
open OMA.WitnessCommonScaleJoin (Line)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem all_rejected : (rows.map (rejected masks)).all id = true := by
  decide +kernel

theorem no_catalogue_lift {a : Line} (ha : a ∈ OMA.WitnessIndependentAxes.Data.lines)
    {g : Triple ℤ} (hg : g ∈ gaps (clear a)) {n : ℕ} (hn : n < 5) (b : Bool)
    (hP : (signed g.2.1 g.1 n b).2.2 ≠ 0) :
    ¬ Cubical (missing g.1 g.2.2 (signed g.2.1 g.1 n b)) := by
  have hm : clear a ∈ rows := by rw [rows_exact]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact no_missing good_masks
    (List.all_eq_true.mp all_rejected _ (List.mem_map.mpr ⟨_, hm, rfl⟩)) hg hn b hP

def columnOrders : List (Fin 3 × Fin 3 × Fin 3) := [(0,1,2), (0,2,1), (1,2,0)]

theorem columns_exact (a : Triple ℤ) :
    columnOrders.map (fun p => (col a p.1, col a p.2.1, col a p.2.2)) = gaps a := rfl

theorem no_translated_row {a : Line} (ha : a ∈ OMA.WitnessIndependentAxes.Data.lines)
    {c : Fin 3 × Fin 3 × Fin 3} (hc : c ∈ columnOrders) {n : ℕ} (hn : n < 5) (b : Bool)
    : (let g := (col (clear a) c.1, col (clear a) c.2.1, col (clear a) c.2.2)
     let P := signed g.2.1 g.1 n b
     P.2.2 ≠ 0 → ∀ (v : Fin 3 → ℚ) (d : ℚ),
      v c.1 = (P.2.1:ℚ)/P.2.2 →
      (∀ j, (v j)^3=(col (R := ℤ) (clear a) j:ℚ)^3+d) → False) := by
  dsimp only
  intro hP v d hstart htranslate
  have hg : (col (clear a) c.1, col (clear a) c.2.1, col (clear a) c.2.2) ∈ gaps (clear a) := by
    rw [← columns_exact]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  refine no_catalogue_lift ha hg hn b hP ⟨v c.2.2, ?_⟩
  unfold missing
  rw [← hstart, htranslate c.1, htranslate c.2.2]
  ring

end OMA.WitnessAnchoredOrbit.Certified

#print axioms OMA.WitnessAnchoredOrbit.Certified.all_rejected
#print axioms OMA.WitnessAnchoredOrbit.Certified.no_catalogue_lift
#print axioms OMA.WitnessAnchoredOrbit.Certified.columns_exact
#print axioms OMA.WitnessAnchoredOrbit.Certified.no_translated_row
