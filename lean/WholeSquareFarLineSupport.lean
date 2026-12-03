import WholeSquareLineRemainder
import WholeSquareUncreditedGap

/-! Which split powers survive deleting an ordinary root Vandermonde. -/
namespace OMA.SemiMagicCubes.WholeSquareFarLineSupport

open ResearchClaims WholeSquareMixedMinor WholeSquareTwoAgreementResidual
open WholeSquareUncreditedGap WholeSquareRamifiedCofactor WholeSquareLineRemainder
open WholeSquareSplitPhase

variable {p : ℕ} [prime : Fact p.Prime]

private theorem depth_le {x : ℤ} (hx : x ≠ 0) {n : ℕ} (h : (p : ℤ)^n ∣ x) :
    n ≤ padicValInt p x := ((padicValInt_dvd_iff _ _).mp h).resolve_left hx

private theorem gcd_depth {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt p (Int.gcd x y : ℤ) = min (padicValInt p x) (padicValInt p y) := by
  have nz : (Int.gcd x y : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Int.gcd_pos_of_ne_zero_left y hx).ne'
  have d : (p : ℤ)^padicValInt p (Int.gcd x y : ℤ) ∣ (Int.gcd x y : ℤ) := padicValInt_dvd _
  exact le_antisymm
    (le_min (depth_le hx (d.trans (Int.gcd_dvd_left _ _)))
      (depth_le hy (d.trans (Int.gcd_dvd_right _ _))))
    (depth_le nz (Int.dvd_coe_gcd
      ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd x))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd y))))

private theorem remaining_depth {Q V : ℤ} (hQ : Q ≠ 0) (hV : V ≠ 0) :
    padicValInt p (remaining Q V) = padicValInt p Q - padicValInt p V := by
  have f : remaining Q V * (Int.gcd Q V : ℤ) = Q := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have r0 : remaining Q V ≠ 0 := fun h => hQ (by rw [← f,h,zero_mul])
  have g0 : (Int.gcd Q V : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Int.gcd_pos_of_ne_zero_left V hQ).ne'
  have v := congrArg (padicValInt p) f
  rw [padicValInt.mul r0 g0,gcd_depth hQ hV] at v
  omega

/-- In the actual integral split cofactor the line subtracts its full
ordinary root depth, with the subtraction truncated at zero. -/
theorem split_line_depth {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hp : p % 3 = 1) (rows : Bool) (i : Fin 3) :
    padicValInt p (remaining (splitCofactor g S) (line g rows i)) =
      if p ∈ S then 0 else
        padicValInt p (SixGaps.gapProduct g) - padicValInt p (Matrix.of g).det -
          padicValInt p (minor g) - padicValInt p (line g rows i) := by
  have q0 := (split_pos hg S).ne'
  have r0 : ramifiedPart g S ≠ 0 := pow_ne_zero _ (by decide)
  have vr : padicValInt p (ramifiedPart g S) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro d
    unfold ramifiedPart at d
    have dp : p ∣ 3 := by
      exact_mod_cast (Nat.prime_iff_prime_int.mp prime.out).dvd_of_dvd_pow d
    have eq := (Nat.prime_dvd_prime_iff_eq prime.out Nat.prime_three).mp dp
    omega
  have vQ := congrArg (padicValInt p) (split_factor g S)
  rw [padicValInt.mul q0 r0,vr,add_zero] at vQ
  rw [remaining_depth q0 (line_bound hg rows i).1.ne',vQ,Q_depth hg hs]
  by_cases he : p ∈ S
  · simp [he]
  · have hi : p % 3 ≠ 2 := by omega
    rw [if_neg he, if_pos ⟨hi,he⟩, WholeSquarePhasePartition.determinantProduct,
      padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne', Nat.sub_add_eq]

private theorem column_factor (g : Grid ℤ) (j : Fin 3) :
    (∏ r : Fin 3, verticalStep g r j) = line g false j := by
  rw [Fin.prod_univ_three]
  change (g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j) =
    (g 1 j-g 0 j)*(g 2 j-g 1 j)*(g 2 j-g 0 j)
  ring

private theorem step_dvd_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    verticalStep g r j ∣ SixGaps.gap g r := by
  let a := (indexPair r).1
  let b := (indexPair r).2
  refine ⟨g b j^2 + g b j*g a j + g a j^2, ?_⟩
  have e := AxialSearch.rectangle hg a b 0 j
  change g b 0^3 - g a 0^3 = (g b j-g a j)*(g b j^2+g b j*g a j+g a j^2)
  linear_combination -e

private theorem column_unit {g : Grid ℤ} (j : Fin 3)
    (h : ∀ r : Fin 3, ¬ (p : ℤ) ∣ verticalStep g r j) : ¬ (p : ℤ) ∣ line g false j := by
  rw [← column_factor]
  exact (Nat.prime_iff_prime_int.mp prime.out).not_dvd_finsetProd fun r _ => h r

private theorem one_gap_depth {g : Grid ℤ} (hg : SortedRootGrid g) {r : Fin 3}
    (hr : SingleRowCollision p g r) : padicValInt p (SixGaps.gapProduct g) =
      padicValInt p (SixGaps.gap g r) := by
  rw [ResidualGapProduct.val_gapProduct hg, Finset.sum_eq_single r]
  · rw [show (∑ i, padicValInt p (SixGaps.gap (SixGaps.transpose g) i)) = 0 by
      exact Finset.sum_eq_zero fun i _ => padicValInt.eq_zero_of_not_dvd (hr.2.2 i), add_zero]
  · intro j _ hj
    exact padicValInt.eq_zero_of_not_dvd (hr.2.1 j hj)
  · simp

/-- A transverse line leaves an isolated row collision unchanged. An aligned
column pays for it exactly when the selected edge has ordinary agreement
at unit roots. This includes all far-line choices by taking $j=2$. -/
theorem isolated_allocation {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) (hp : p % 3 = 1) (uncredited : p ∉ S)
    {r : Fin 3} (hr : SingleRowCollision p g r) (j : Fin 3) :
    let e := padicValInt p (SixGaps.gapProduct g) - padicValInt p (Matrix.of g).det -
      padicValInt p (minor g)
    padicValInt p (remaining (splitCofactor g S) (line g true j)) = e ∧
      ((¬ (p : ℤ) ∣ verticalStep g r j) →
        padicValInt p (remaining (splitCofactor g S) (line g false j)) = e) ∧
      ((p : ℤ) ∣ verticalStep g r j → (¬ (p : ℤ) ∣ g (indexPair r).1 j) →
        padicValInt p (remaining (splitCofactor g S) (line g false j)) = 0) := by
  have ht := AxialSearch.transpose_grid hg
  have transverse : ¬ (p : ℤ) ∣ line g true j := by
    change ¬ (p : ℤ) ∣ line (SixGaps.transpose g) false j
    apply column_unit
    intro s dvd
    exact hr.2.2 s (dvd.trans (step_dvd_gap ht s j))
  refine ⟨?_,?_,?_⟩
  · rw [split_line_depth hg hs hp, if_neg uncredited, padicValInt.eq_zero_of_not_dvd transverse, Nat.sub_zero]
  · intro no
    have aligned : ¬ (p : ℤ) ∣ line g false j := column_unit j (by
      intro s
      by_cases h : s=r
      · simpa only [h] using no
      · intro d
        exact hr.2.1 s h (d.trans (step_dvd_gap hg s j)))
    rw [split_line_depth hg hs hp, if_neg uncredited, padicValInt.eq_zero_of_not_dvd aligned, Nat.sub_zero]
  · intro agrees unit
    have p3 : p ≠ 3 := by omega
    have power := gap_power_dvd_step p3 hg r j unit agrees
    have step : verticalStep g r j ∣ line g false j := by
      rw [← column_factor]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have h := depth_le (line_bound hg false j).1.ne' (power.trans step)
    rw [split_line_depth hg hs hp,if_neg uncredited,one_gap_depth hg hr]
    omega

#print axioms split_line_depth
#print axioms isolated_allocation

end OMA.SemiMagicCubes.WholeSquareFarLineSupport
