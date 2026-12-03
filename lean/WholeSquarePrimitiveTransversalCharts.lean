import WholeSquareResidualCornerCharts
import WholeSquareProjectiveCellFactors
import WholeSquareCyclicGrowth

/-! Exact primitive transversal coordinates in terms of all nine charts. -/
namespace OMA.SemiMagicCubes.WholeSquarePrimitiveTransversalCharts

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareResidualMatching
open WholeSquareResidualCornerCharts
open WholeSquareNineCornerCharts (overlap centerFactor left right rowBand colBand rowBand_iff)
open WholeSquareCyclicContent (strip strip_iff product_eq_content)
open WholeSquareProjectiveTransversalFiniteness (transversalContent projectiveCoordinate)
open WholeSquareProjectiveCellFactors (cells scales)
open WholeSquareCanonicalPrimitive (transProd)

def overlapProduct (g : Grid ℤ) := ∏ x : Cell, overlap g x.1 x.2

theorem overlap_product_eq {g : Grid ℤ} (hg : g∈candidates) :
    chartProduct (residual g) = overlapProduct g := by
  unfold chartProduct overlapProduct
  simp only [chart_eq_overlap hg.1 hg.2]

theorem overlap_product_pos {g : Grid ℤ} (hg : g∈candidates) : 0<overlapProduct g := by
  rw [←overlap_product_eq hg,←residual_common_eq_charts hg.1 hg.2]
  exact common_pos (residual_pos hg.1 hg.2)

/-- The product of the nine physical corner scales counts each of the six
strip contents three times and each private overlap once. -/
theorem corner_scales_product {g : Grid ℤ} (hg : g∈candidates) :
    (∏ x : Cell, WholeSquareNineCornerCharts.scale g x.1 x.2)
      = (WholeSquareCanonicalFibres.content g)^3*overlapProduct g := by
  have row (h : Grid ℤ) (i : I) : rowBand h i=strip h i := by
    apply Nat.dvd_antisymm
    · apply Int.natCast_dvd_natCast.mp
      exact (strip_iff h i _).mpr ((rowBand_iff h i _).mp dvd_rfl)
    · apply (rowBand_iff h i _).mpr
      exact (strip_iff h i _).mp dvd_rfl
  have col (j : I) : colBand g j=strip (WholeSquareCyclicContent.flip g) j :=
    row (WholeSquareCyclicContent.flip g) j
  have scale (i j : I) : WholeSquareNineCornerCharts.scale g i j =
      strip g i*strip (WholeSquareCyclicContent.flip g) j*overlap g i j := by
    rw [scale_eq_bands_chart hg.1 hg.2,chart_eq_overlap hg.1 hg.2,row,col]
  rw [←product_eq_content hg.1 hg.2,overlapProduct]
  simp only [Fintype.prod_prod_type,scale,Fin.prod_univ_three]
  ring

theorem remaining_content {g : Grid ℤ} (hg : g∈candidates) :
    WholeSquareProjectiveCellFactors.common g = overlapProduct g :=
  (residual_common_eq_charts hg.1 hg.2).trans (overlap_product_eq hg)

theorem scale_product_eq {g : Grid ℤ} (hg : g∈candidates) :
    scales g = (WholeSquareCanonicalFibres.content g)^2*
      (WholeSquareTransversalWidths.sharedProduct hg.1).natAbs := by
  let P := WholeSquareTransversalWidths.sharedProduct hg.1
  let σ : Perm := 1
  obtain ⟨gp,bd⟩ := WholeSquareCanonicalFibres.computed_budget hg
  obtain ⟨a,_,eq,_⟩ := WholeSquareCanonicalPrimitive.transversal_coordinates hg.1 hg.2 gp bd σ
  have na : WholeSquareTransversalWidths.normalized g σ=a := by
    unfold WholeSquareTransversalWidths.normalized
    rw [eq,Int.mul_ediv_cancel_left _ (pow_pos gp 2).ne']
  have f := WholeSquareTransversalWidths.transversal_exact hg.1 hg.2 σ
  rw [na] at f
  have eb := congrArg Int.natAbs eq
  have absA : a.natAbs=P.natAbs*cells g σ := by
    rw [f,Int.natAbs_mul]
    simp only [cells,Fin.prod_univ_three,Int.natAbs_mul,Int.natAbs_natCast]
    rfl
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,absA,←mul_assoc] at eb
  have pos : 0<cells g σ := Finset.prod_pos fun i _ => residual_pos hg.1 hg.2 i (σ i)
  exact Nat.eq_of_mul_eq_mul_right pos ((WholeSquareProjectiveCellFactors.raw hg σ).symm.trans eb)

/-- The entire gcd of the six physical products. The final factor
after the canonical content and the six shared widths is exact. -/
theorem full_content {g : Grid ℤ} (hg : g∈candidates) :
    transversalContent g = (WholeSquareCanonicalFibres.content g)^2*
      (WholeSquareTransversalWidths.sharedProduct hg.1).natAbs*overlapProduct g := by
  rw [WholeSquareProjectiveCellFactors.exact_content hg,remaining_content hg,scale_product_eq hg]

theorem coordinate {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) :
    projectiveCoordinate g σ=(cells g σ / overlapProduct g : ℕ) := by
  rw [WholeSquareProjectiveCellFactors.coordinate hg,remaining_content hg]

private theorem product_eq {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) :
    overlapProduct g*(cells g σ / overlapProduct g)=cells g σ := by
  apply Nat.mul_div_cancel'
  rw [←remaining_content hg]
  exact Finset.gcd_dvd (Finset.mem_univ σ)

theorem coordinate_le_iff {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) (B : ℕ) :
    projectiveCoordinate g σ ≤ (B:ℤ) ↔ cells g σ ≤ B*overlapProduct g := by
  rw [coordinate hg]
  norm_cast
  nth_rw 2 [←product_eq hg σ]
  rw [mul_comm B, Nat.mul_le_mul_left_iff (overlap_product_pos hg)]

private theorem local_coprime {g : Grid ℤ} (hg : g∈candidates) {x y : Cell} (ne : x≠y) :
    Nat.Coprime (overlap g x.1 x.2) (overlap g y.1 y.2) := by
  rw [←chart_eq_overlap hg.1 hg.2,←chart_eq_overlap hg.1 hg.2]
  exact charts_pairwise (fun _ hp => residual_rows hg.1 hp) (fun _ hp => residual_cols hg.1 hp) ne

private theorem w_dvd_gamma {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    centerFactor g i j ∣ overlap g i j :=
  (WholeSquareNineCornerCharts.center_budget hg.1 hg.2 i j).1

private theorem matched_local {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) (i : I) :
    overlap g i (σ i)*centerFactor g i (σ i) ∣ cells g σ / overlapProduct g := by
  let v : Cell := (i,σ i)
  let L := overlapProduct g
  let Q := overlap g i (σ i)
  let w := centerFactor g i (σ i)
  let U := ∏ x ∈ Finset.univ.erase v, overlap g x.1 x.2
  have factor : U*Q=L := Finset.prod_erase_mul _ _ (Finset.mem_univ v)
  have corners (r : I) (ne : r≠i) : Q∣residual g r (σ r) := by
    unfold Q
    rw [←chart_eq_overlap hg.1 hg.2]
    exact (chart_dvd_iff _ _ _ _).mp dvd_rfl r _ ne (fun e => ne (σ.injective e))
  have centre : w∣residual g i (σ i) := by
    unfold w
    rw [centreFactor_eq_residual hg.1 hg.2]
    exact Nat.gcd_dvd_right ..
  have local_dvd : Q^2*w ∣ cells g σ := by
    have a : ∀ i : I, left i≠i ∧ right i≠i := by decide
    have e₁ := corners (left i) (a i).1
    have e₂ := corners (right i) (a i).2
    have eq : cells g σ = residual g (left i) (σ (left i))*
        residual g (right i) (σ (right i))*residual g i (σ i) := by
      fin_cases i
      · change _ = residual g 1 (σ 1)*residual g 2 (σ 2)*residual g 0 (σ 0)
        simp only [cells,WholeSquareResidualMatching.residual,Fin.prod_univ_three]
        ac_rfl
      · change _ = residual g 0 (σ 0)*residual g 2 (σ 2)*residual g 1 (σ 1)
        simp only [cells,WholeSquareResidualMatching.residual,Fin.prod_univ_three]
        ac_rfl
      · change _ = residual g 0 (σ 0)*residual g 1 (σ 1)*residual g 2 (σ 2)
        simp only [cells,WholeSquareResidualMatching.residual,Fin.prod_univ_three]
    rw [eq,pow_two]
    exact mul_dvd_mul (mul_dvd_mul e₁ e₂) centre
  have cop : U.Coprime Q := Nat.coprime_prod_left_iff.mpr fun x hx =>
    local_coprime hg (Finset.mem_erase.mp hx).1
  have uw : U.Coprime (Q^2*w) :=
    (cop.pow_right 2).mul_right (cop.coprime_dvd_right (w_dvd_gamma hg i (σ i)))
  have ud : U∣cells g σ := (factor ▸ dvd_mul_right U Q).trans
    (by
      change overlapProduct g ∣ cells g σ
      rw [←remaining_content hg]
      exact Finset.gcd_dvd (Finset.mem_univ σ))
  have combined : L*(Q*w) ∣ cells g σ := by
    have e : L*(Q*w)=U*(Q^2*w) := by rw [←factor]; ring
    rw [e]
    exact uw.mul_dvd_of_dvd_of_dvd ud local_dvd
  apply (Nat.mul_dvd_mul_iff_left (overlap_product_pos hg)).mp
  rwa [product_eq hg σ]

/-- At each of the three centres on the selected transversal, a second
corner contribution and the centre cancellation survive the common gcd.
The three retained terms are pairwise coprime. -/
theorem matched_cost_dvd {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) :
    (∏ i : I, overlap g i (σ i)*centerFactor g i (σ i)) ∣ cells g σ / overlapProduct g := by
  let f (i : I) := overlap g i (σ i)*centerFactor g i (σ i)
  have d (i : I) : f i∣(overlap g i (σ i))^2 := by
    unfold f
    rw [pow_two]
    exact mul_dvd_mul dvd_rfl (w_dvd_gamma hg i (σ i))
  apply Fintype.prod_dvd_of_isRelPrime
  · intro i j ij
    have co : Nat.Coprime (overlap g i (σ i)) (overlap g j (σ j)) :=
      local_coprime hg (x := (i,σ i)) (y := (j,σ j)) (fun h => ij (congrArg Prod.fst h))
    exact Nat.coprime_iff_isRelPrime.mp (((co.pow 2 2).coprime_dvd_left (d i)).coprime_dvd_right (d j))
  · exact matched_local hg σ

theorem strict_gain {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) (gt : 1<overlapProduct g) :
    projectiveCoordinate g σ < (cells g σ:ℤ) := by
  rw [coordinate hg]
  exact_mod_cast Nat.div_lt_self (Finset.prod_pos fun i _ => residual_pos hg.1 hg.2 i (σ i)) gt

private theorem permutation_profiles : ∀ σ : Perm,
    (σ 0=0 ∧ σ 1=1 ∧ σ 2=2) ∨ (σ 0=1 ∧ σ 1=0 ∧ σ 2=2) ∨
    (σ 0=0 ∧ σ 1=2 ∧ σ 2=1) ∨ (σ 0=2 ∧ σ 1=0 ∧ σ 2=1) ∨
    (σ 0=1 ∧ σ 1=2 ∧ σ 2=0) ∨ (σ 0=2 ∧ σ 1=1 ∧ σ 2=0) := by
  decide +kernel

/-- The arithmetic correction divides the minimum coordinate as well:
the identity stays the minimizing permutation. -/
theorem identity_minimal {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) :
    projectiveCoordinate g 1 ≤ projectiveCoordinate g σ := by
  apply Int.ediv_le_ediv (WholeSquareProjectiveTransversalFiniteness.content_pos hg.1.2.1)
  obtain ⟨_,ax,ay,xb,_,xc,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  change WholeSquareCyclicGrowth.a g ≤ transProd g σ
  rcases permutation_profiles σ with h|h|h|h|h|h
  all_goals rcases h with ⟨a,b,c⟩
  all_goals rw [transProd,a,b,c]
  · exact le_rfl
  · exact ax.le
  · exact ay.le
  · exact (ax.trans xb).le
  · simpa only [WholeSquareCyclicGrowth.c,WholeSquareCanonicalCyclic.cycle,
      WholeSquareCanonicalCyclic.trGrid,mul_comm,mul_left_comm,mul_assoc] using (ax.trans xc).le
  · exact (ax.trans (xb.trans bz)).le

theorem finite_overlap_criterion
    (curves : WholeSquareCanonicalFibres.FibreFinite)
    (abelian : WholeSquareCanonicalAbelianIntegral.AbelianIntegralFiniteness) (B : ℕ) :
    {g ∈ candidates | ∃ σ : Perm, σ≠1 ∧ cells g σ≤B*overlapProduct g}.Finite := by
  apply (WholeSquareProjectiveTransversalFiniteness.finite_bounded_projective_nonidentity curves abelian (B:ℤ)).subset
  rintro g ⟨hg,σ,hσ,h⟩
  exact ⟨hg,σ,hσ,(coordinate_le_iff hg σ B).mpr h⟩

#print axioms remaining_content
#print axioms corner_scales_product
#print axioms scale_product_eq
#print axioms full_content
#print axioms coordinate
#print axioms coordinate_le_iff
#print axioms matched_cost_dvd
#print axioms strict_gain
#print axioms identity_minimal
#print axioms finite_overlap_criterion

end OMA.SemiMagicCubes.WholeSquarePrimitiveTransversalCharts
