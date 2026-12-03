import WholeSquareAxialSaturationGrid

/-! A sharper uniform floor for the canonical ratio height. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLatticeFloor

open WholeSquareAxialHeightBridge
open WholeSquareAxialSecantHeight (form height common_dvd_three canonical_comparison)
open WholeSquareAxialRelationBudget (lower lower_pos H_ge_two upper)
open WholeSquareAxialRelationGrid (physical_class_ge_three)
open ResearchClaims (Grid SortedRootGrid)
open WholeSquareBiaxialDescent (Axis)
open WholeSquareIntegralTwist (Models)

noncomputable section

private theorem unit_floor {t : ℝ} (ht : |t| ≤ 1) :
    (4/5:ℝ) ≤ max |1-2*t^3| |t*(t^3-2)| := by
  have cube := Odd.strictMono_pow (R:=ℝ) (show Odd (3:ℕ) by decide)
  have second {a b : ℝ} (ha : 0 ≤ a) (al : a ≤ |t|) (ub : t ≤ b)
      (bb : 0 ≤ 2-b^3) (ab : (4/5:ℝ) ≤ a*(2-b^3)) :
      (4/5:ℝ) ≤ |t*(t^3-2)| := by
    have H : 2-b^3 ≤ |t^3-2| := by
      linarith only [cube.monotone ub, neg_le_abs (t^3-2)]
    rw [abs_mul]
    exact ab.trans (mul_le_mul al H bb (abs_nonneg t))
  by_cases a : |t| ≤ 9/20
  · have C := cube.monotone ((abs_le.mp a).2)
    norm_num at C
    exact (show (4/5:ℝ) ≤ |1-2*t^3| by linarith only [C,le_abs_self (1-2*t^3)]).trans
      (le_max_left _ _)
  · apply le_trans _ (le_max_right |1-2*t^3| _)
    by_cases b : |t| ≤ 3/5
    · exact second (a := 9/20) (by norm_num) (le_of_lt (lt_of_not_ge a))
        (abs_le.mp b).2 (by norm_num) (by norm_num)
    · by_cases c : |t| ≤ 4/5
      · exact second (a := 3/5) (by norm_num) (le_of_lt (lt_of_not_ge b))
          (abs_le.mp c).2 (by norm_num) (by norm_num)
      · exact second (a := 4/5) (by norm_num) (le_of_lt (lt_of_not_ge c))
          (abs_le.mp ht).2 (by norm_num) (by norm_num)

/-- The archimedean lower constant for the quartic duplication forms. -/
theorem arch_floor (a b : ℝ) :
    (4/5)*max |a| |b| ^ 4 ≤ max |form a b| |form b a| := by
  have aux (a b : ℝ) (h : |b| ≤ |a|) : (4/5)*|a|^4 ≤ max |form a b| |form b a| := by
    by_cases an : a=0
    · have bn : b=0 := abs_eq_zero.mp (le_antisymm (by simpa [an] using h) (abs_nonneg _))
      simp [an,bn,form]
    let t := b/a
    have H : |t| ≤ 1 := by dsimp [t]; rwa [abs_div,div_le_one (abs_pos.mpr an)]
    have e : form a b = a^4*(1-2*t^3) := by dsimp [form,t]; field_simp
    have f : form b a = a^4*(t*(t^3-2)) := by dsimp [form,t]; field_simp
    rw [e,f,abs_mul,abs_mul,abs_pow,← mul_max_of_nonneg _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (unit_floor H) (by positivity) |>.trans_eq (by ring)
  rcases le_total |b| |a| with h|h
  · rw [max_eq_left h]
    exact aux a b h
  · rw [max_eq_right h,max_comm |form a b|]
    exact aux b a h

/-- A uniform improvement of the factor 6 in the lower duplication comparison. -/
theorem H_double_fifteen_fourths {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    H P ^ 4 ≤ (15/4)*H (P+P) := by
  obtain ⟨k,_,hu,hv⟩ := integral_rep dn (primitive_double_rep dn P)
  let a := (primitive P).1
  let b := (primitive P).2
  let u := (primitive (P+P)).1
  let v := (primitive (P+P)).2
  have d : k ∣ 3 := common_dvd_three (primitive_coprime P) ⟨v,hv⟩ ⟨u,hu⟩
  have K : |(k:ℝ)| ≤ 3 := by
    have N : k.natAbs ≤ 3 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr d)
    have E : ((k.natAbs:ℤ):ℝ) = |(k:ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    rw [← E,Int.cast_natCast]
    exact_mod_cast N
  have hu' : form (b:ℝ) (a:ℝ) = (k:ℝ)*u := by
    unfold form
    exact_mod_cast (show b*(b^3-2*a^3)=k*u from hu)
  have hv' : form (a:ℝ) (b:ℝ) = (k:ℝ)*v := by
    unfold form
    exact_mod_cast (show a*(a^3-2*b^3)=k*v from hv)
  have h := arch_floor (a:ℝ) (b:ℝ)
  rw [hu',hv',abs_mul,abs_mul,← mul_max_of_nonneg _ _ (abs_nonneg _),max_comm |(v:ℝ)|] at h
  change (4/5)*H P^4 ≤ |(k:ℝ)| * H (P+P) at h
  nlinarith only [h,mul_le_mul_of_nonneg_right K (zero_le_one.trans (H_ge_one (P+P)))]

theorem canonical_improved {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    logH P-Real.log (15/4)/3 ≤ ratioCanonical dn P := by
  have C := canonical_comparison (fun n => logH (orbit P n))
    (Real.log (15/4)) (Real.log 3) (ratioCanonical dn P) (fun n => by
      rw [orbit_succ]
      refine ⟨?_,(logH_double dn _).2⟩
      have pp := zero_lt_one.trans_le (H_ge_one (orbit P n))
      have pd := zero_lt_one.trans_le (H_ge_one (orbit P n+orbit P n))
      have H := Real.log_le_log (pow_pos pp 4) (H_double_fifteen_fourths dn (orbit P n))
      rw [Real.log_pow,Real.log_mul (by norm_num) pd.ne'] at H
      unfold logH
      norm_num only [Nat.cast_ofNat] at H
      linarith only [H]) (ratioCanonical_limit dn P)
  simpa [orbit] using C.1

def improved (d : ℝ) : ℝ := lower d+Real.log (3/2)/3

theorem lower_lt_improved (d : ℝ) : lower d < improved d := by
  unfold improved
  linarith only [Real.log_pos (by norm_num : (1:ℝ)<3/2)]

def strengthened (d : ℝ) : ℝ := improved d+Real.log (16/15)/3

theorem improved_lt_strengthened (d : ℝ) : improved d < strengthened d := by
  unfold strengthened
  linarith only [Real.log_pos (by norm_num : (1:ℝ)<16/15)]

/-- The stronger floor is uniform on every nonidentity point of a physical
twist, including points with rational coordinates and arbitrary denominators. -/
theorem strengthened_floor {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)
    (P : Point (M.d s)) (nz : P ≠ 0) :
    strengthened (M.d s) ≤ ratioCanonical (by have := M.dp s; positivity) P := by
  let d := M.d s
  have d0 : 0 < (d:ℝ) := by exact_mod_cast M.dp s
  have dn : (d:ℚ) ≠ 0 := by have := M.dp s; positivity
  have H := H_ge_two (physical_class_ge_three hg M s) (by decide : 0 < (1:ℕ))
    (M.free s) (by simp) nz
  have L := Real.log_le_log (by norm_num : (0:ℝ)<2) H
  have S := cube_free_H (M.dp s) (by decide : 0 < (1:ℕ)) (M.free s) (by simp) nz
  have C := Real.log_le_log d0 S
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans_le (H_ge_one P)).ne'),
    Real.log_pow] at C
  have q := canonical_improved dn P
  unfold logH at q
  have e₁ : Real.log (4/3:ℝ)+Real.log (3/2:ℝ)=Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e₂ : Real.log (3/2:ℝ)+Real.log 2+Real.log 4=Real.log 12 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e₃ : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have e₄ : Real.log (15/4:ℝ)+Real.log (16/15:ℝ)=Real.log 4 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  unfold strengthened improved lower
  rw [← max_add_add_right, ← max_add_add_right]
  apply max_le
  · linarith only [q,L,e₁,e₃,e₄]
  · norm_num only [Nat.cast_ofNat] at C
    linarith only [q,C,e₂,e₄]

theorem improved_floor {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)
    (P : Point (M.d s)) (nz : P ≠ 0) :
    improved (M.d s) ≤ ratioCanonical (by have := M.dp s; positivity) P :=
  (improved_lt_strengthened _).le.trans (strengthened_floor hg M s P nz)

#print axioms H_double_fifteen_fourths
#print axioms canonical_improved
#print axioms strengthened_floor
#print axioms improved_floor

theorem improved_eq (d : ℝ) :
    improved d = max (Real.log 2/3) ((Real.log d-Real.log 8)/3) := by
  have a : Real.log (4/3:ℝ)+Real.log (3/2:ℝ)=Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have b : Real.log (3/2:ℝ)+Real.log 8=Real.log 12 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  unfold improved lower
  rw [← max_add_add_right]
  congr 1 <;> linarith only [a,b]

/-- At `log D ≤ ρ log d` the sharpened ratio admits a uniform linear cap. -/
theorem improved_ratio {d D ρ : ℝ} (p : 0 ≤ ρ) (h : Real.log D ≤ ρ*Real.log d) :
    upper D / improved d ≤ 6*ρ+Real.log 3/Real.log 2 := by
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l : Real.log 2/3 ≤ improved d := by rw [improved_eq]; exact le_max_left _ _
  have g : (Real.log d-Real.log 8)/3 ≤ improved d := by
    rw [improved_eq]; exact le_max_right _ _
  have e : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
  have cap : Real.log d ≤ 12*improved d := by
    rcases le_total (Real.log d) (4*Real.log 2) with h|h
    · linarith only [h,l]
    · linarith only [h,g,e]
  have hu := mul_le_mul_of_nonneg_left cap p
  have t := mul_le_mul_of_nonneg_left l
    (div_nonneg (Real.log_nonneg (by norm_num)) two.le : 0 ≤ Real.log 3/Real.log 2)
  have E : (Real.log 3/Real.log 2)*(Real.log 2/3) = Real.log 3/3 := by
    field_simp [two.ne']
  rw [E] at t
  apply (div_le_iff₀ (lt_of_lt_of_le (div_pos two (by norm_num)) l)).mpr
  unfold upper
  linarith only [h,hu,t]

#print axioms improved_ratio

end
end OMA.SemiMagicCubes.WholeSquareAxialLatticeFloor
