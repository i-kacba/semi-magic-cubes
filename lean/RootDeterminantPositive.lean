import ResearchClaims

/-! Positivity of the determinant of the sorted root matrix. -/

namespace OMA.SemiMagicCubes.RootDeterminant

open ResearchClaims

/-- Three increasing first coordinates on a positive cubic level curve
place the middle ordinate strictly above the chord through its neighbors. -/
private theorem chord {x y : Fin 3 → ℝ} {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h01 : x 0 < x 1) (h12 : x 1 < x 2)
    (level : ∀ i, A*(x i)^3+B*(y i)^3=C) :
    (x 2-x 1)*y 0+(x 1-x 0)*y 2 < (x 2-x 0)*y 1 := by
  let a := (x 2-x 1)/(x 2-x 0)
  let b := (x 1-x 0)/(x 2-x 0)
  have hd := sub_pos.mpr (h01.trans h12)
  have ha : 0<a := div_pos (sub_pos.mpr h12) hd
  have hb : 0<b := div_pos (sub_pos.mpr h01) hd
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have mid : a*x 0+b*x 2=x 1 := by dsimp [a,b]; field_simp; ring
  have convex := strictConvexOn_pow (by decide : 2 ≤ 3)
  have u := convex.2 (show x 0 ∈ Set.Ici 0 from (hx 0).le)
    (show x 2 ∈ Set.Ici 0 from (hx 2).le) (h01.trans h12).ne ha hb hab
  have v := convex.convexOn.2 (show y 0 ∈ Set.Ici 0 from (hy 0).le)
    (show y 2 ∈ Set.Ici 0 from (hy 2).le) ha.le hb.le hab
  simp only [smul_eq_mul] at u v
  rw [mid] at u
  have avg : A*(a*x 0^3+b*x 2^3)+B*(a*y 0^3+b*y 2^3)=C := by
    linear_combination a*level 0+b*level 2+C*hab
  have cy : (a*y 0+b*y 2)^3 < y 1^3 := by
    apply lt_of_mul_lt_mul_left (a := B) _ hB.le
    linarith only [mul_lt_mul_of_pos_left u hA, mul_le_mul_of_nonneg_left v hB.le,
      avg,level 1]
  have lt := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp cy
  have scaled := mul_lt_mul_of_pos_left lt hd
  dsimp [a,b] at scaled
  field_simp [hd.ne'] at scaled ⊢
  linarith only [scaled]

/-- For positive strictly sorted real roots with additive cubes the determinant is positive. -/
theorem det_pos_real {g : Grid ℝ} (hg : SortedRootGrid g) : 0 < (Matrix.of g).det := by
  let B := g 0 1^3-g 0 0^3
  let A := g 0 2^3-g 0 1^3
  let x := fun i : Fin 3 => g i 0 / g i 1
  let y := fun i : Fin 3 => g i 2 / g i 1
  have cube := (Odd.strictMono_pow (by decide : Odd 3) :
    StrictMono (fun z : ℝ => z^3))
  have gap₁ (i : Fin 3) : g i 0^3 = g i 1^3-B := by
    dsimp [B]; linarith only [hg.2.2.2.2 i 1]
  have gap₂ (i : Fin 3) : g i 2^3 = g i 1^3+A := by
    dsimp [A]; linarith only [hg.2.2.2.2 i 1,hg.2.2.2.2 i 2]
  have posA : 0<A := sub_pos.mpr (cube (hg.2.2.1 0 (by decide : (1:Fin 3)<2)))
  have posB : 0<B := sub_pos.mpr (cube (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have inc : StrictMono x := by
    intro i k hik
    apply (div_lt_div_iff₀ (hg.2.1 i 1) (hg.2.1 k 1)).mpr
    apply cube.lt_iff_lt.mp
    simp only [mul_pow,gap₁]
    nlinarith only [mul_pos posB (sub_pos.mpr (cube (hg.2.2.2.1 1 hik)))]
  have level (i : Fin 3) : A*x i^3+B*y i^3=A+B := by
    dsimp [x,y]
    rw [div_pow,div_pow,gap₁,gap₂]
    field_simp [(hg.2.1 i 1).ne']
    ring
  have bound := chord posA posB
    (fun i => div_pos (hg.2.1 i 0) (hg.2.1 i 1))
    (fun i => div_pos (hg.2.1 i 2) (hg.2.1 i 1))
    (inc (by decide : (0:Fin 3)<1)) (inc (by decide : (1:Fin 3)<2)) level
  change (x 2-x 1)*y 0+(x 1-x 0)*y 2 < (x 2-x 0)*y 1 at bound
  calc
    0 < (g 0 1*g 1 1*g 2 1)*((x 2-x 0)*y 1-((x 2-x 1)*y 0+(x 1-x 0)*y 2)) :=
      mul_pos (mul_pos (mul_pos (hg.2.1 0 1) (hg.2.1 1 1)) (hg.2.1 2 1)) (sub_pos.mpr bound)
    _ = (Matrix.of g).det := by
      rw [Matrix.det_fin_three (Matrix.of g)]
      simp only [Matrix.of_apply,x,y]
      field_simp [(hg.2.1 0 1).ne',(hg.2.1 1 1).ne',(hg.2.1 2 1).ne']
      ring

/-- The integer root matrix of a sorted grid is nonsingular with positive determinant. -/
theorem det_pos_int {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < (Matrix.of g).det := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k j l e
      apply hg.1
      change (g i j : ℝ) = g k l at e
      exact_mod_cast e
    · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
    · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
    · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
    · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j
  have h := det_pos_real hf
  rw [Matrix.det_fin_three (Matrix.of f)] at h
  rw [Matrix.det_fin_three (Matrix.of g)]
  simp only [Matrix.of_apply,f] at h ⊢
  exact_mod_cast h

#print axioms det_pos_real
#print axioms det_pos_int

end OMA.SemiMagicCubes.RootDeterminant

