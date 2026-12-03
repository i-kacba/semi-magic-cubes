import WholeSquareMomentResultant
import WholeSquareCoupledSecants

/-! An archimedean cutoff for a large normalized translation content. -/
namespace OMA.SemiMagicCubes.WholeSquareMomentWidth

open ResearchClaims WholeSquareMixedMinor WholeSquareMomentRank WholeSquareMomentResultant
open scoped BigOperators

private def width (g : Grid ℤ) := g 2 2-g 0 0

private theorem width_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 0 0 ≤ g i j ∧ g i j ≤ g 2 2 :=
  ⟨((hg.2.2.2.1 0).monotone (Fin.zero_le i)).trans
      ((hg.2.2.1 i).monotone (Fin.zero_le j)),
    ((hg.2.2.1 i).monotone (Fin.le_last j)).trans
      ((hg.2.2.2.1 2).monotone (Fin.le_last i))⟩

private theorem moment_cap {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) :
    |moment (shift g (g 0 0)) 3 i j| ≤ (width g)^3 := by
  let h := shift g (g 0 0)
  have axes (k l : Fin 3) : 0 ≤ h k l ∧ h k l ≤ width g := by
    exact ⟨sub_nonneg.mpr (width_bounds hg k l).1,
      sub_le_sub_right (width_bounds hg k l).2 _⟩
  have cb (k l : Fin 3) : 0 ≤ h k l^3 ∧ h k l^3 ≤ (width g)^3 :=
    ⟨pow_nonneg (axes k l).1 _,pow_le_pow_left₀ (axes k l).1 (axes k l).2 _⟩
  have hc : ∀ i : Fin 2, i.castSucc < i.succ := by decide
  have t₁ : h i.castSucc j.succ^3 ≤ h i.succ j.succ^3 := by
    apply pow_le_pow_left₀ (axes _ _).1 _
    exact sub_le_sub_right (hg.2.2.2.1 j.succ (hc i)).le _
  have t₂ : h i.castSucc j.castSucc^3 ≤ h i.succ j.castSucc^3 := by
    apply pow_le_pow_left₀ (axes _ _).1 _
    exact sub_le_sub_right (hg.2.2.2.1 j.castSucc (hc i)).le _
  change |h i.castSucc j.succ^3+h i.succ j.castSucc^3-
    h i.castSucc j.castSucc^3-h i.succ j.succ^3| ≤ (width g)^3
  rw [abs_le]
  constructor <;> linarith only
    [t₁, t₂, (cb i.castSucc j.succ).1, (cb i.castSucc j.succ).2,
      (cb i.succ j.castSucc).1, (cb i.succ j.castSucc).2,
      (cb i.castSucc j.castSucc).1, (cb i.succ j.succ).2]

private theorem first_pos {g : Grid ℤ} (hg : SortedRootGrid g) (u : Slot) :
    0 < m g u.1 u.2 := by
  have h : ∀ i : Fin 2, i.castSucc < i.succ := by decide
  exact (by decide : (0:ℤ)<6).trans_le
    (SpreadHeight.rectangle_mixed_at_least_six hg (h u.1) (h u.2))

private theorem first_shift (g : Grid ℤ) (a : ℤ) (u : Slot) :
    moment (shift g a) 1 u.1 u.2=m g u.1 u.2 := by
  unfold moment m shift
  ring

private theorem pair_upper {g : Grid ℤ} (hg : SortedRootGrid g) {u v : Slot} (ne : u≠v) :
    m g u.1 u.2+m g v.1 v.2 ≤ WholeSquareMixedDistortion.outside g := by
  classical
  let F : Slot → ℤ := fun p => m g p.1 p.2
  have le : (∑ p ∈ ({u,v} : Finset Slot), F p) ≤ ∑ p, F p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => (first_pos hg p).le)
  rw [Finset.sum_pair ne] at le
  have t : (∑ p, F p)=WholeSquareMixedDistortion.outside g := by
    rw [← Finset.univ_product_univ,Finset.sum_product]
    simpa only [Fin.sum_univ_two, F, m, WholeSquareMixedDistortion.mixed, add_assoc]
      using WholeSquareMixedDistortion.mixed_sum g
  rw [t] at le
  exact le

/-- The nonzero common translation content gives a strict root-span cutoff,
retaining both transverse ordinary spans and the exact least-root factor. -/
theorem width_of_content {g : Grid ℤ} (hg : SortedRootGrid g) :
    let a := g 0 0
    let Z := g 2 2
    3*a*Z*(content g 1 2:ℤ) < 2*((g 2 0-a)*(g 0 2-a))*(Z-a)^3 := by
  let a := g 0 0
  let Z := g 2 2
  let W := width g
  let H := shift g a
  let D := content H 1 3
  let S := WholeSquareMixedDistortion.outside g
  let P := (g 2 0-a)*(g 0 2-a)
  have ap : 0 < a := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have wp : 0 < W := sub_pos.mpr ((hg.2.2.2.1 0 (by decide : (0:Fin 3) < 2)).trans
    (hg.2.2.1 2 (by decide : (0:Fin 3) < 2)))
  have ladder : D=(3*a).natAbs*content g 1 2 := (content_ladder hg).2.1
  have dp : 0<D := by
    rw [ladder]
    exact Nat.mul_pos (Int.natAbs_pos.mpr (show 3*a≠0 by positivity)) (content_pos hg)
  obtain ⟨u,v,ne⟩ : ∃ u v, wedge H 1 3 u v≠0 := by
    by_contra! h
    have zz : D=0 := by
      change content H 1 3=0
      rw [content,Finset.gcd_eq_zero_iff]
      intro p _
      simp [h]
    exact dp.ne' zz
  have uv : u≠v := by
    intro e
    apply ne
    rw [e]
    unfold wedge
    exact sub_self _
  have d : (D:ℤ)∣wedge H 1 3 u v :=
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (b := (u,v)) (Finset.mem_univ _))
  have d' : (D:ℤ) ≤ |wedge H 1 3 u v| :=
    Int.le_of_dvd (abs_pos.mpr ne) (by simpa only [dvd_abs] using d)
  have cap : |wedge H 1 3 u v| ≤ S*W^3 := calc
    _ ≤ |moment H 1 u.1 u.2*moment H 3 v.1 v.2| +
        |moment H 1 v.1 v.2*moment H 3 u.1 u.2| := by
      unfold wedge
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (moment H 1 u.1 u.2*moment H 3 v.1 v.2)
          (-(moment H 1 v.1 v.2*moment H 3 u.1 u.2))
    _ ≤ m g u.1 u.2*W^3+m g v.1 v.2*W^3 := by
      rw [abs_mul, abs_mul, first_shift g a u, first_shift g a v,
        abs_of_pos (first_pos hg u), abs_of_pos (first_pos hg v)]
      exact add_le_add (mul_le_mul_of_nonneg_left (moment_cap hg v.1 v.2) (first_pos hg u).le)
        (mul_le_mul_of_nonneg_left (moment_cap hg u.1 u.2) (first_pos hg v).le)
    _ = (m g u.1 u.2+m g v.1 v.2)*W^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pair_upper hg uv) (pow_nonneg wp.le 3)
  have out : Z*S < 2*P := by
    simpa only [Z,S,P,a,WholeSquareCoupledSecants.hor,WholeSquareCoupledSecants.ver,mul_comm (g 0 2-g 0 0)]
      using WholeSquareCoupledSecants.outer_mixed_upper hg
  have cut : Z*(D:ℤ) < (2*P)*W^3 := calc
    _ ≤ Z*(S*W^3) := mul_le_mul_of_nonneg_left (d'.trans cap) zp.le
    _ = (Z*S)*W^3 := by ring
    _ < _ := mul_lt_mul_of_pos_right out (pow_pos wp 3)
  have e : (D:ℤ)=3*a*(content g 1 2:ℤ) := by
    rw [ladder,Nat.cast_mul,Int.natAbs_of_nonneg (by positivity : 0≤3*a)]
  rw [e] at cut
  change 3*a*Z*(content g 1 2:ℤ) < 2*P*W^3
  nlinarith only [cut]

/-- The fifth power of the total width dominates the normalized content
times the square of the least root. -/
theorem fifth_power {g : Grid ℤ} (hg : SortedRootGrid g) :
    3*g 0 0^2*(content g 1 2:ℤ) < 2*(g 2 2-g 0 0)^5 := by
  have ap := hg.2.1 0 0
  have aZ := (width_bounds hg 2 2).1
  have cut := width_of_content hg
  dsimp only at cut
  let W := g 2 2-g 0 0
  have w : 0 ≤ W := sub_nonneg.mpr aZ
  have h : 0 ≤ g 2 0-g 0 0 := sub_nonneg.mpr (width_bounds hg 2 0).1
  have v : 0 ≤ g 0 2-g 0 0 := sub_nonneg.mpr (width_bounds hg 0 2).1
  have arms : (g 2 0-g 0 0)*(g 0 2-g 0 0) ≤ W*W :=
    mul_le_mul (sub_le_sub_right (width_bounds hg 2 0).2 _)
      (sub_le_sub_right (width_bounds hg 0 2).2 _) v w
  calc
    _ ≤ 3*g 0 0*g 2 2*(content g 1 2:ℤ) := by
      rw [pow_two, ← mul_assoc]
      gcongr
    _ < 2*((g 2 0-g 0 0)*(g 0 2-g 0 0))*W^3 := cut
    _ ≤ 2*(W*W)*W^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left arms (by decide)) (pow_nonneg w 3)
    _ = _ := by dsimp [W]; ring

#print axioms width_of_content
#print axioms fifth_power

end OMA.SemiMagicCubes.WholeSquareMomentWidth
