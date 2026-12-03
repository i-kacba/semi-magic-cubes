import WholeSquareMixedHeight

/-! Bounds that retain the mixed determinant in the comparison with the shorter root span. -/
namespace OMA.SemiMagicCubes.WholeSquareWeightedSpan

open ResearchClaims WholeSquareMixedHeight WholeSquareMixedMinor WholeSquareMixedDistortion

private theorem product_bounds {g : Grid ℝ} (hg : SortedRootGrid g) :
    4*(mixed g 0 0*mixed g 1 1) ≤ (outside g)^2 ∧
    4*(mixed g 0 1*mixed g 1 0) ≤ (outside g)^2 := by
  have p00 := mixed_pos hg 0 0
  have p01 := mixed_pos hg 0 1
  have p10 := mixed_pos hg 1 0
  have p11 := mixed_pos hg 1 1
  have sum := mixed_sum g
  have bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ outside g) :
      4*(x*y) ≤ (outside g)^2 := by
    calc
      _ ≤ (x+y)^2 := by nlinarith only [sq_nonneg (x-y)]
      _ ≤ _ := pow_le_pow_left₀ (add_nonneg hx hy) hs 2
  exact ⟨bound p00.le p11.le (by linarith only [sum,p01,p10]),
    bound p01.le p10.le (by linarith only [sum,p00,p11])⟩

private theorem minor_le_real {g : Grid ℝ} (hg : SortedRootGrid g) :
    4*mixedDet g ≤ (outside g)^2 := by
  unfold mixedDet
  nlinarith only [(product_bounds hg).1, mul_nonneg (mixed_pos hg 0 1).le (mixed_pos hg 1 0).le]

private theorem fifth_le_linear {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (1+u)^5 ≤ 1+31*u := by
  have p (n : ℕ) (hn : 1 ≤ n) : u^n ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one u0 u1 hn
  nlinarith only [p 2 (by decide),p 3 (by decide),p 4 (by decide),p 5 (by decide)]

private theorem relative_real {g : Grid ℝ} (hg : SortedRootGrid g) {b : ℝ}
    (ab : g 0 0 ≤ b)
    (ratio : (mixed g 0 0*mixed g 1 1)/(mixed g 0 1*mixed g 1 0) ≤ (b/g 0 0)^5) :
    4*g 0 0*mixedDet g ≤ 31*(outside g)^2*(b-g 0 0) := by
  let a := g 0 0
  let h := b-a
  let S := outside g
  let u := h/a
  have ha : 0 < a := hg.2.1 0 0
  have hh : 0 ≤ h := sub_nonneg.mpr ab
  have hu : 0 ≤ u := div_nonneg hh ha.le
  have ua : u*a=h := div_mul_cancel₀ _ ha.ne'
  change 4*a*mixedDet g ≤ 31*S^2*h
  by_cases small : u ≤ 1
  · have aratio : b/g 0 0=1+u := by
      change b/a=1+u
      apply (div_eq_iff ha.ne').2
      have e : b=a+h := by dsimp [h]; ring
      rw [e,add_mul,one_mul,ua]
    rw [aratio] at ratio
    have le := (div_le_iff₀ (mul_pos (mixed_pos hg 0 1) (mixed_pos hg 1 0))).1
      (ratio.trans (fifth_le_linear hu small))
    have det : 4*mixedDet g ≤ (31*u)*(4*(mixed g 0 1*mixed g 1 0)) := by
      unfold mixedDet
      nlinarith only [le]
    have estimate : 4*mixedDet g ≤ 31*u*S^2 :=
      det.trans (mul_le_mul_of_nonneg_left (product_bounds hg).2 (by positivity))
    calc
      _ = (4*mixedDet g)*a := by ring
      _ ≤ (31*u*S^2)*a := mul_le_mul_of_nonneg_right estimate ha.le
      _ = 31*S^2*(u*a) := by ring
      _ = _ := by rw [ua]
  · have big : a ≤ h := by
      have ugt : 1 < h/a := lt_of_not_ge small
      simpa only [one_mul] using ((lt_div_iff₀ ha).1 ugt).le
    calc
      _ = (4*mixedDet g)*a := by ring
      _ ≤ S^2*a := mul_le_mul_of_nonneg_right (minor_le_real hg) ha.le
      _ ≤ S^2*h := mul_le_mul_of_nonneg_left big (sq_nonneg S)
      _ ≤ 31*S^2*h := by nlinarith only [mul_nonneg (sq_nonneg S) hh]

private theorem sorted_cast {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  let f : Grid ℝ := fun i j => g i j
  change SortedRootGrid f
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j

theorem minor_le {g : Grid ℤ} (hg : SortedRootGrid g) : 4*minor g ≤ (outer g)^2 := by
  let f : Grid ℝ := fun i j => g i j
  have h := minor_le_real (show SortedRootGrid f from sorted_cast hg)
  unfold mixedDet mixed outside at h
  unfold minor m outer
  dsimp only [f] at h
  exact_mod_cast h

theorem relative {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*g 0 0*minor g ≤ 31*(outer g)^2*min (g 0 2-g 0 0) (g 2 0-g 0 0) := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := sorted_cast hg
  have transfer (i j : Fin 3)
      (h : 4*f 0 0*mixedDet f ≤ 31*(outside f)^2*(f i j-f 0 0)) :
      4*g 0 0*minor g ≤ 31*(outer g)^2*(g i j-g 0 0) := by
    unfold mixedDet mixed outside at h
    unfold minor m outer
    dsimp only [f] at h
    exact_mod_cast h
  have hor := transfer 0 2 (relative_real hf
    ((hf.2.2.1 0) (by decide : (0 : Fin 3) < 2)).le (mixed_ratio_bound hf))
  have ver := transfer 2 0 (relative_real hf
    ((hf.2.2.2.1 0) (by decide : (0 : Fin 3) < 2)).le (mixed_ratio_bound_transpose hf))
  rcases le_total (g 0 2-g 0 0) (g 2 0-g 0 0) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

#print axioms minor_le
#print axioms relative

end OMA.SemiMagicCubes.WholeSquareWeightedSpan
