import WholeSquareCubicMixedHeight
import WholeSquareSharpMixedArea
import WholeSquareMinorControls

/-! Transfer a cubic bound on the least root to the greatest root using integral secant areas. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterTransfer

open ResearchClaims WholeSquareMixedHeight

private theorem from_short_side {a Z s t S : ℤ} (fixed : 96*a < 5*S^3)
    (floorS : 24 ≤ S) (sp : 0 < s) (st : s ≤ t) (zp : 0 < Z)
    (eq : a+s+t=Z+S) (area : s*t < S*(Z+S)) (secant : 12*Z^2 < (a+s)*s^3) :
    32*Z < 5*S^3 := by
  have ps : 0 < S := by omega
  have cube : 576*S ≤ S^3 := by
    have up := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 24) floorS 2
    nlinarith only [mul_le_mul_of_nonneg_right up ps.le]
  by_cases near : Z ≤ 3*a
  · omega
  by_cases short : Z ≤ 40*S
  · omega
  have order : Z+S < 3*t := by omega
  have rough : s < 3*S := by
    apply lt_of_mul_lt_mul_right _ (add_pos zp ps).le
    linarith only [mul_lt_mul_of_pos_left order sp,area]
  have wide : 3*(Z+S) < 5*t := by omega
  have fine : 3*s < 5*S := by
    apply lt_of_mul_lt_mul_right _ (add_pos zp ps).le
    linarith only [mul_lt_mul_of_pos_left wide sp,area]
  have first : 18*(a+s) < S^3 := by omega
  have second := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) fine
  have bound : 5832*Z^2 < 125*S^6 := by
    nlinarith only [secant,
      mul_lt_mul_of_pos_right first (pow_pos sp 3),
      mul_lt_mul_of_pos_left second (pow_pos ps 3)]
  have cap : (32*Z)^2 < (5*S^3)^2 := by nlinarith only [bound,pow_pos ps 6]
  by_contra! h
  exact cap.not_ge (pow_le_pow_left₀ (by positivity) h 2)

/-- The input bound is on the least root a. The conclusion bounds every root. -/
theorem height_of_least {g : Grid ℤ} (hg : SortedRootGrid g)
    (fixed : 96*g 0 0 < 5*(outer g)^3) : 32*g 2 2 < 5*(outer g)^3 := by
  let a := g 0 0
  let b := g 0 2
  let c := g 2 0
  let Z := g 2 2
  let S := outer g
  have ab : a < b := hg.2.2.1 0 (show (0:Fin 3)<2 by decide)
  have ac : a < c := hg.2.2.2.1 0 (show (0:Fin 3)<2 by decide)
  have cZ : c < Z := hg.2.2.1 2 (show (0:Fin 3)<2 by decide)
  have cub : a^3+Z^3=b^3+c^3 := by linarith only [AxialSearch.rectangle hg 0 2 0 2]
  have eq : S=b+c-a-Z := rfl
  have area : (b-a)*(c-a) < S*(Z+S) := by
    simpa only [eq,show Z+(b+c-a-Z)=b+c-a by ring] using
      area_upper (show 0<a from hg.2.1 0 0) ab ac cZ cub
  have fl := SpreadHeight.outer_mixed_at_least_24 hg
  have sum : a+(b-a)+(c-a)=Z+S := by rw [eq]; ring
  change 96*a < 5*S^3 at fixed
  rcases le_total (b-a) (c-a) with order | order
  · apply from_short_side fixed fl (sub_pos.mpr ab) order (hg.2.1 2 2) sum area
    change 12*Z^2 < (a+(b-a))*(b-a)^3
    rw [show a+(b-a)=b by ring]
    exact WholeSquareSecantArea.horizontal hg
  · apply from_short_side fixed fl (sub_pos.mpr ac) order (hg.2.1 2 2)
      (by linarith only [sum] : a+(c-a)+(b-a)=Z+S) (by simpa only [mul_comm (c-a) (b-a)] using area)
    change 12*Z^2 < (a+(c-a))*(c-a)^3
    rw [show a+(c-a)=c by ring]
    exact WholeSquareSecantArea.vertical hg

theorem least {g : Grid ℤ} (hg : SortedRootGrid g) :
    96*g 0 0 < 5*(outer g)^3 := by
  have low := (WholeSquareMixedDivisors.normalized_minor hg).2
  nlinarith only [WholeSquareSharpMixedArea.height hg,
    mul_le_mul_of_nonneg_left low (hg.2.1 0 0).le]

theorem height {g : Grid ℤ} (hg : SortedRootGrid g) :
    32*g 2 2 < 5*(outer g)^3 := height_of_least hg (least hg)

theorem seventh_power {g : Grid ℤ} (hg : SortedRootGrid g) :
    256*(g 2 2)^2 < (outer g)^7 := by
  have floorS := (WholeSquareMinorControls.outer_controls hg).1
  have ps : 0 < outer g := by omega
  have square := pow_lt_pow_left₀ (height hg) (by linarith only [hg.2.1 2 2]) (by decide : 2 ≠ 0)
  have scale := mul_le_mul_of_nonneg_right (show (25:ℤ) ≤ 4*outer g by omega) (pow_nonneg ps.le 6)
  nlinarith only [square,scale]

theorem height_at_hundred {g : Grid ℤ} (hg : SortedRootGrid g) (cap : outer g ≤ 100) :
    g 2 2 ≤ 138239 := by
  obtain ⟨floorS, ⟨k, hk⟩, _⟩ := WholeSquareMinorControls.outer_controls hg
  have upper : outer g ≤ 96 := by omega
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone upper
  have bound := height hg
  norm_num at cube
  omega

#print axioms height_of_least
#print axioms least
#print axioms height
#print axioms seventh_power
#print axioms height_at_hundred

end OMA.SemiMagicCubes.WholeSquareOuterTransfer
