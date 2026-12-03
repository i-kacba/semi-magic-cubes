import WholeSquareRamifiedNonunits
import WholeSquareMixedDivisors
import WholeSquareMixedVandermondeArithmetic
import EdgeProductThreeValuation

/-! The four-nonunit support has one repeated pair on each axis and an all-unit intersection. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNonunits

open ResearchClaims WholeSquareMixedDivisors WholeSquareLocalGapContent
open WholeSquareMixedMinor WholeSquareMixedVandermonde
open RootDeterminant (three_dvd_cube_sub)

local notation "v" => padicValInt 3

/-- Pair index in the order 01, 02, 12 whose endpoints omit `r`. -/
def complementPair (r : Fin 3) : Fin 3 := ![2,1,0] r

private theorem complement_ne (r : Fin 3) :
    (indexPair (complementPair r)).1 ≠ r ∧ (indexPair (complementPair r)).2 ≠ r := by
  fin_cases r <;> decide

private theorem other_pairs (r s : Fin 3) (h : s ≠ complementPair r) :
    (indexPair s).1=r ∨ (indexPair s).2=r := by
  fin_cases r <;> fin_cases s <;> first | decide | exact (h (by decide)).elim

private theorem ordered (s : Fin 3) : (indexPair s).1 < (indexPair s).2 := by
  fin_cases s <;> decide

/-- The smaller valuation of the two nonunits in the complementary rows. -/
def rowDepth (g : Grid ℤ) (r c : Fin 3) : ℕ :=
  min (v (g (indexPair (complementPair r)).1 c)) (v (g (indexPair (complementPair r)).2 c))

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (s j : Fin 3) :
    SixGaps.gap g s = g (indexPair s).2 j^3-g (indexPair s).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair s).1 (indexPair s).2 0 j]

private theorem other_gap_val {g : Grid ℤ} (hg : SortedRootGrid g) {r c : Fin 3}
    (line : ∀ i, (3 : ℤ) ∣ g i c ↔ i≠r) (s : Fin 3) (hs : s ≠ complementPair r) :
    v (SixGaps.gap g s)=0 := by
  let i := (indexPair s).1
  let k := (indexPair s).2
  have ik : i ≠ k := (ordered s).ne
  have a := three_dvd_cube_sub (g i c)
  have b := three_dvd_cube_sub (g k c)
  have d : ¬ (3 : ℤ) ∣ g k c^3-g i c^3 := by
    rcases other_pairs r s hs with h | h
    · change i=r at h
      have u : ¬ (3 : ℤ) ∣ g i c := (line i).not.mpr (not_not.mpr h)
      have n : (3 : ℤ) ∣ g k c := (line k).2 (by omega)
      omega
    · change k=r at h
      have u : ¬ (3 : ℤ) ∣ g k c := (line k).not.mpr (not_not.mpr h)
      have n : (3 : ℤ) ∣ g i c := (line i).2 (by omega)
      omega
  rw [gap_at hg s c,padicValInt.eq_zero_of_not_dvd d]

private theorem repeated_positive {g : Grid ℤ} (hg : SortedRootGrid g) {r c : Fin 3}
    (line : ∀ i, (3 : ℤ) ∣ g i c ↔ i≠r) :
    1 ≤ v (SixGaps.gap g (complementPair r)) := by
  apply le_val_of_dvd (ResidualGapProduct.gap_pos hg (complementPair r)).1.ne'
  rw [pow_one,gap_at hg (complementPair r) c]
  exact dvd_sub (dvd_pow ((line _).2 (complement_ne r).2) (by decide : 3 ≠ 0))
    (dvd_pow ((line _).2 (complement_ne r).1) (by decide : 3 ≠ 0))

private theorem spaced {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Fin 3)
    (hu : ∀ j ≠ c, ¬ (3 : ℤ) ∣ g (indexPair (complementPair r)).1 j ∧
                   ¬ (3 : ℤ) ∣ g (indexPair (complementPair r)).2 j) (j : Fin 3) :
    (3 : ℤ)^(v (SixGaps.gap g (complementPair r))-(2*rowDepth g r c+1)) ∣
      g (indexPair (complementPair r)).2 j-g (indexPair (complementPair r)).1 j := by
  let i := (indexPair (complementPair r)).1
  let k := (indexPair (complementPair r)).2
  have hi := (hg.2.1 i j).ne'
  have hk := (hg.2.1 k j).ne'
  have ne := (hg.2.2.2.1 j (ordered (complementPair r))).ne'
  have ev := cube_sub_val hk hi ne
  have mn : min (v (g k j)) (v (g i j)) ≤ rowDepth g r c := by
    by_cases same : j=c
    · subst j
      simp only [rowDepth,min_comm]
      exact le_rfl
    · rw [padicValInt.eq_zero_of_not_dvd (hu j same).2]
      simp
  have sn := sameLead_le_one (g k j) (g i j)
  have h : v (SixGaps.gap g (complementPair r))-(2*rowDepth g r c+1) ≤ v (g k j-g i j) := by
    rw [gap_at hg (complementPair r) j]
    change v (g k j^3-g i j^3)-_ ≤ _
    omega
  exact (pow_dvd_pow (3 : ℤ) h).trans (pow_val_dvd _)

private theorem norm_val_le {a b : ℤ} (ha : a≠0) (hb : b≠0)
    (hu : ¬ (3 : ℤ) ∣ a ∨ ¬ (3 : ℤ) ∣ b) :
    v (MixedGapObstruction.quad a b) ≤ 1 := by
  have e := (key ha hb).1
  have zero : min (v a) (v b)=0 := by
    rcases hu with au | bu
    · simp [padicValInt.eq_zero_of_not_dvd au]
    · simp [padicValInt.eq_zero_of_not_dvd bu]
  rw [MixedGapObstruction.quad,e,zero]
  simpa using sameLead_le_one a b

private theorem unit_mixed_val {a b c d : ℤ} (ha : 0<a) (ab : a<b) (ac : a<c)
    (hd : 0<d) (cube : a^3+d^3=b^3+c^3)
    (ua : ¬ (3 : ℤ) ∣ a) (ud : ¬ (3 : ℤ) ∣ d) :
    v (b^3-a^3)+v (c^3-a^3) ≤ v (b+c-a-d)+2 := by
  let Q := MixedGapObstruction.quad
  have b0 := ha.trans ab
  have c0 := ha.trans ac
  have sum : 0 < b+c-a := by omega
  have q1 : Q a b ≠ 0 := by dsimp [Q,MixedGapObstruction.quad]; positivity
  have q2 : Q a c ≠ 0 := by dsimp [Q,MixedGapObstruction.quad]; positivity
  have q3 : Q (b+c-a) d ≠ 0 := by dsimp [Q,MixedGapObstruction.quad]; positivity
  have m : b+c-a-d ≠ 0 := (mixed_difference_pos _ _ _ _ ha ab ac cube).ne'
  have pow3 := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have H : b^3-a^3 ≠ 0 := sub_ne_zero.mpr (pow3 ab).ne'
  have V : c^3-a^3 ≠ 0 := sub_ne_zero.mpr (pow3 ac).ne'
  have S : b+c ≠ 0 := by omega
  have E := congrArg (padicValInt 3) (MixedGapObstruction.norm_identity cube)
  change v ((b+c-a-d)*(Q a b*Q a c*Q (b+c-a) d)) =
    v ((b^3-a^3)*(c^3-a^3)*(3*(b+c))) at E
  rw [padicValInt.mul (p := 3) m (mul_ne_zero (mul_ne_zero q1 q2) q3),
    padicValInt.mul (p := 3) (mul_ne_zero q1 q2) q3,padicValInt.mul (p := 3) q1 q2,
    padicValInt.mul (p := 3) (mul_ne_zero H V) (mul_ne_zero (by decide) S),
    padicValInt.mul (p := 3) H V,padicValInt.mul (p := 3) (by decide : (3 : ℤ) ≠ 0) S,
    show v 3=1 by decide +kernel] at E
  have e1 : v (Q a b) ≤ 1 := norm_val_le ha.ne' b0.ne' (Or.inl ua)
  have e2 : v (Q a c) ≤ 1 := norm_val_le ha.ne' c0.ne' (Or.inl ua)
  have e3 : v (Q (b+c-a) d) ≤ 1 := norm_val_le sum.ne' hd.ne' (Or.inr ud)
  omega

private theorem minor_credit_of_cross (g : Grid ℤ) (r c : Fin 3) (d e : ℤ)
    (row : ∀ j, d ∣ (rect g r j).mixed) (col : ∀ i, e ∣ (rect g i c).mixed)
    (crossing : d*e ∣ (rect g r c).mixed) : d*e ∣ minor g := by
  have diag (i j) : d*e ∣ (rect g r c).mixed*(rect g i j).mixed :=
    dvd_mul_of_dvd_left crossing _
  have diag' (i j) : d*e ∣ (rect g i j).mixed*(rect g r c).mixed :=
    dvd_mul_of_dvd_right crossing _
  have off (i j) : d*e ∣ (rect g r j).mixed*(rect g i c).mixed :=
    mul_dvd_mul (row j) (col i)
  have off' (i j) : d*e ∣ (rect g i c).mixed*(rect g r j).mixed := by
    rw [mul_comm (rect g i c).mixed (rect g r j).mixed]
    exact off i j
  let pick (i : Fin 3) : Fin 3 := ![0,0,1] i
  rw [← all_minors_eq g (pick r) (pick c)]
  fin_cases r <;> fin_cases c
  · exact dvd_sub (diag 1 1) (off 1 1)
  · exact dvd_sub (off 1 0) (diag 1 0)
  · exact dvd_sub (off 1 0) (diag 1 0)
  · exact dvd_sub (off' 0 1) (diag' 0 1)
  · exact dvd_sub (diag' 0 0) (off' 0 0)
  · exact dvd_sub (diag' 0 0) (off' 0 0)
  · exact dvd_sub (off' 0 1) (diag' 0 1)
  · exact dvd_sub (diag' 0 0) (off' 0 0)
  · exact dvd_sub (diag' 0 0) (off' 0 0)

private theorem residual_le {g : Grid ℤ} (hg : SortedRootGrid g) (d : ℕ)
    (h : v (SixGaps.gapProduct g) ≤ v (minor g)+d) :
    v (residual g) ≤ d := by
  let Δ := SixGaps.gapProduct g
  let K := minor g
  have dp := ResidualGapProduct.gapProduct_pos hg
  have cp : 0 < captured g := by
    unfold captured
    exact_mod_cast Int.gcd_pos_of_ne_zero_left K dp.ne'
  have dd : (3 : ℤ)^min (v Δ) (v K) ∣ captured g := by
    apply Int.dvd_coe_gcd
    · exact (pow_dvd_pow (3 : ℤ) (min_le_left (v Δ) (v K))).trans (pow_val_dvd Δ)
    · exact (pow_dvd_pow (3 : ℤ) (min_le_right (v Δ) (v K))).trans (pow_val_dvd K)
  have l := le_val_of_dvd cp.ne' dd
  have e := congrArg (padicValInt 3) (residual_factor g)
  change v Δ = v (captured g*residual g) at e
  rw [padicValInt.mul (p := 3) cp.ne' (residual_pos hg).ne'] at e
  change v Δ ≤ v K+d at h
  omega

/-- For the four-cell support, the residual valuation is bounded by the
smaller nonunit depth on each of the two repeated pairs. -/
theorem four_support_residual_bound {g : Grid ℤ} (hg : SortedRootGrid g) {r c : Fin 3}
    (layout : ∀ i j, (3 : ℤ) ∣ g i j ↔ (i=r ∧ j≠c) ∨ (i≠r ∧ j=c)) :
    v (residual g) ≤ 2*rowDepth g r c+2*rowDepth (SixGaps.transpose g) c r+2 := by
  let T := SixGaps.transpose g
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  let s := complementPair r
  let t := complementPair c
  let R := v (SixGaps.gap g s)
  let C := v (SixGaps.gap T t)
  let α := rowDepth g r c
  let β := rowDepth T c r
  let n := R-(2*α+1)
  let m := C-(2*β+1)
  have line (i : Fin 3) : (3 : ℤ) ∣ g i c ↔ i≠r := by simp [layout i c]
  have lineT (j : Fin 3) : (3 : ℤ) ∣ T j r ↔ j≠c := by
    change (3 : ℤ) ∣ g r j ↔ j≠c
    simp [layout r j]
  have unit (i j : Fin 3) (hi : i≠r) (hj : j≠c) : ¬ (3 : ℤ) ∣ g i j := by
    simp [layout i j,hi,hj]
  have rowSpacing (j : Fin 3) : (3 : ℤ)^n ∣ g (indexPair s).2 j-g (indexPair s).1 j :=
    spaced hg r c (fun j hj => ⟨unit _ _ (complement_ne r).1 hj,unit _ _ (complement_ne r).2 hj⟩) j
  have colSpacing (i : Fin 3) : (3 : ℤ)^m ∣ g i (indexPair t).2-g i (indexPair t).1 :=
    spaced ht c r (fun i hi => ⟨unit _ _ hi (complement_ne c).1,unit _ _ hi (complement_ne c).2⟩) i
  have row (j : Fin 3) : (3 : ℤ)^n ∣ (rect g s j).mixed := by
    have e : (rect g s j).mixed =
      (g (indexPair s).2 (indexPair j).1-g (indexPair s).1 (indexPair j).1)-
      (g (indexPair s).2 (indexPair j).2-g (indexPair s).1 (indexPair j).2) := by
      unfold rect box Corners.mixed
      ring
    rw [e]
    exact dvd_sub (rowSpacing _) (rowSpacing _)
  have col (i : Fin 3) : (3 : ℤ)^m ∣ (rect g i t).mixed := by
    have e : (rect g i t).mixed =
      (g (indexPair i).1 (indexPair t).2-g (indexPair i).1 (indexPair t).1)-
      (g (indexPair i).2 (indexPair t).2-g (indexPair i).2 (indexPair t).1) := by
      unfold rect box Corners.mixed
      ring
    rw [e]
    exact dvd_sub (colSpacing _) (colSpacing _)
  let a := g (indexPair s).1 (indexPair t).1
  let b := g (indexPair s).1 (indexPair t).2
  let c' := g (indexPair s).2 (indexPair t).1
  let d := g (indexPair s).2 (indexPair t).2
  have cube : a^3+d^3=b^3+c'^3 := by
    dsimp [a,b,c',d]
    linarith only [AxialSearch.rectangle hg (indexPair s).1 (indexPair s).2
      (indexPair t).1 (indexPair t).2]
  have unitBound := unit_mixed_val (hg.2.1 (indexPair s).1 (indexPair t).1)
    (hg.2.2.1 (indexPair s).1 (ordered t)) (hg.2.2.2.1 (indexPair t).1 (ordered s))
    (hg.2.1 (indexPair s).2 (indexPair t).2) cube (unit _ _ (complement_ne r).1 (complement_ne c).1)
    (unit _ _ (complement_ne r).2 (complement_ne c).2)
  have hv : SixGaps.gap g s=c'^3-a^3 := gap_at hg s (indexPair t).1
  have hh : SixGaps.gap T t=b^3-a^3 := gap_at ht t (indexPair s).1
  have bound : C+R ≤ v (rect g s t).mixed+2 := by
    dsimp only [C,R]
    rw [hh,hv]
    exact unitBound
  have Rp : 1 ≤ R := repeated_positive hg line
  have Cp : 1 ≤ C := repeated_positive ht lineT
  have join : (3 : ℤ)^n*(3 : ℤ)^m ∣ (rect g s t).mixed := by
    rw [← pow_add]
    apply (pow_dvd_pow (3 : ℤ) _).trans (pow_val_dvd _)
    dsimp only [n,m]
    omega
  have credit := minor_credit_of_cross g s t ((3 : ℤ)^n) ((3 : ℤ)^m) row col join
  rw [← pow_add] at credit
  have captured := le_val_of_dvd (minor_pos_int hg).ne' credit
  have sumR : (∑ i, v (SixGaps.gap g i))=R := by
    apply Finset.sum_eq_single s
    · intro i _ ne
      exact other_gap_val hg line i ne
    · simp
  have sumC : (∑ j, v (SixGaps.gap T j))=C := by
    apply Finset.sum_eq_single t
    · intro j _ ne
      exact other_gap_val ht lineT j ne
    · simp
  have val := ResidualGapProduct.val_gapProduct hg 3
  change v (SixGaps.gapProduct g) = (∑ i, v (SixGaps.gap g i))+(∑ j, v (SixGaps.gap T j)) at val
  rw [sumR,sumC] at val
  apply residual_le hg (2*α+2*β+2)
  dsimp only [n,m] at captured
  omega

#print axioms four_support_residual_bound

end OMA.SemiMagicCubes.WholeSquareRamifiedNonunits
