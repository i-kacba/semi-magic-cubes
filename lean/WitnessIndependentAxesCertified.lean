import WitnessIndependentAxesCheck0
import WitnessIndependentAxesCheck1
import WitnessIndependentAxesCheck2
import WitnessIndependentAxesCheck3
import WitnessIndependentAxesCheck4
import WitnessIndependentAxesCheck5
import WitnessIndependentAxesCheck6
import WitnessIndependentAxesCheck7

/-! Completeness of the union of the bounded residue checks. -/

namespace OMA.WitnessIndependentAxes.Certified

open OMA.WitnessIndependentAxes
open OMA.WitnessIndependentAxes.Data

theorem all_checked : (rowsRejected masks codes).all id=true := by
  have htail : ((rowsRejected masks codes).drop 177).all id=true := by decide +kernel
  change ((rowsRejected masks codes).drop 0).all id=true
  exact combine (i := 0) (j := 12) checked0 (
    combine (i := 12) (j := 13) checked1 (
    combine (i := 25) (j := 14) checked2 (
    combine (i := 39) (j := 16) checked3 (
    combine (i := 55) (j := 18) checked4 (
    combine (i := 73) (j := 22) checked5 (
    combine (i := 95) (j := 29) checked6 (
    combine (i := 124) (j := 53) checked7 (htail))))))))

theorem no_pair {x y : Key} (hx : x ∈ pool lines) (hy : y ∈ pool lines) (hn : x≠y) :
    ¬ FourCubes x y := by
  apply every_pair_rejected good_masks ?_ hx hy hn
  rw [codes_exact]
  exact all_checked

theorem no_grid {g : Fin 3 → Fin 3 → ℚ} {r c : Fin 3}
    (h : g r c≠0) (distinct : Function.Injective (fun p : Fin 3 × Fin 3 => g p.1 p.2))
    (additive : ∀ i j, g i j^3+g r c^3=g r j^3+g i c^3)
    {a b : OMA.WitnessCommonScaleJoin.Line} (ha : a ∈ lines) (hb : b ∈ lines)
    {s t : ℚ} (hs : s≠0) (ht : t≠0)
    (row : ∀ j, g r j=s*OMA.WitnessCommonScaleJoin.lineRoot a j)
    (col : ∀ i, g i c=t*OMA.WitnessCommonScaleJoin.lineRoot b i) : False := by
  obtain ⟨x,hx,y,hy,hn,hc⟩ := every_cross_maps h distinct additive ha hb hs ht row col
  exact no_pair hx hy hn hc

end OMA.WitnessIndependentAxes.Certified

#print axioms OMA.WitnessIndependentAxes.Certified.all_checked
#print axioms OMA.WitnessIndependentAxes.Certified.no_pair
#print axioms OMA.WitnessIndependentAxes.Certified.no_grid
