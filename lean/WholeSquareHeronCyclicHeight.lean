import WholeSquareHeronCyclicPacket

/-! The numerical uniform class bound for a cyclic Heron packet. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCyclicHeight

theorem minimal_model {F : Type*} [Field F] [CharZero F] (w v : F) :
    (8*v+4)^2=(4*w)^3+16 ↔ v^2+v=w^3 := by
  constructor <;> intro h
  · linear_combination h/64
  · linear_combination 64*h

theorem minimal_trace {F : Type*} [Field F] [CharZero F] (u v w : F) :
    (8*u+4)*(8*v+4)+(8*u+4)*(8*w+4)+(8*v+4)*(8*w+4) = -16 ↔
      u*v+u*w+v*w+u+v+w+1=0 := by
  constructor <;> intro h
  · linear_combination h/64
  · linear_combination 64*h

theorem minimal_duplication {F : Type*} [CommRing F] (w : F) :
    (4*w)^4-128*(4*w)=256*(w^4-2*w) ∧
      4*(4*w)^3+64=64*(4*w^3+1) := by
  constructor <;> ring

theorem archimedean_upper (t : ℝ) (t0 : 0 ≤ t) (h : t^2-t ≤ 1) :
    t^2 ≤ 21/8 := by
  by_contra! h'
  have f : 0 < t-13/8 := by linarith only [h,h']
  have g : 0 < t+5/8 := by linarith only [t0]
  nlinarith only [mul_pos f g,h]

theorem archimedean_lower (x y : ℝ) (x1 : 1 ≤ x)
    (low : x^3 ≤ y^2+y) (high : y^2-y ≤ x^3) :
    x^3 ≤ 1+x^2+y^2 := by
  have xy : y ≤ 1+x^2 := by
    by_contra! hn
    have x0 : 0 < x := by linarith only [x1]
    have aux := mul_nonneg (sub_nonneg.mpr x1) x0.le
    have yx : x < y := by nlinarith only [aux,hn]
    have y0 : 0 < y := x0.trans yx
    have a : x^2 < y-1 := by linarith only [hn]
    have b := mul_lt_mul_of_pos_right a y0
    have c := mul_lt_mul_of_pos_left yx (pow_pos x0 2)
    nlinarith only [b,c,high]
  linarith only [low,xy]

theorem denominator_residue (b : ℤ) (b0 : 0 ≤ b) : (-b) % 6 ≤ 5*b := by omega

private def exp5 (t : ℚ) : ℚ := 1+t+t^2/2+t^3/6+t^4/24+t^5/120

theorem logarithm_certificates :
    (333/4 : ℚ)<(1957/720)^4*exp5 (423/1000) ∧
      (35 : ℚ)<(1957/720)^3*exp5 (556/1000) ∧
      (4 : ℚ)<(1957/720)*exp5 (11/25) := by
  norm_num [exp5]

theorem generator_height_cap (s height μ U V : ℝ)
    (s1 : 1 ≤ s) (V0 : 0 ≤ V)
    (lower : 3*s*μ-(3/2)*V ≤ height) (upper : height ≤ 3*s*U)
    (constant : U+V/2 < 15047/1000) :
    μ < 15047/1000 := by
  have h := mul_le_mul_of_nonneg_right s1 V0
  have hs : s*μ ≤ s*(U+V/2) := by nlinarith only [lower,upper,h]
  exact ((mul_le_mul_iff_right₀ (by linarith only [s1] : 0 < s)).mp hs).trans_lt constant

theorem absolute_class_bound (ℓ μ : ℝ) (height : μ < 15047/1000)
    (lang : 144 ≤ ℓ → ℓ/36-27/100 < μ) : ℓ < 552 := by
  by_cases large : 144 ≤ ℓ
  · linarith only [lang large,height]
  · linarith only [not_le.mp large]

theorem epsilon_threshold (ε L ℓ : ℝ) (ε0 : 0 < ε)
    (above : 552/ε ≤ L) (class_bound : ℓ < 552) : ℓ < ε*L := by
  have h := (div_le_iff₀ ε0).mp above
  linarith only [h,class_bound]

theorem one_tenth (L ℓ : ℝ) (above : 5520 ≤ L) (class_bound : ℓ < 552) :
    ℓ < L/10 := by linarith

#print axioms minimal_model
#print axioms minimal_trace
#print axioms minimal_duplication
#print axioms archimedean_upper
#print axioms archimedean_lower
#print axioms denominator_residue
#print axioms logarithm_certificates
#print axioms generator_height_cap
#print axioms absolute_class_bound
#print axioms epsilon_threshold
#print axioms one_tenth

end OMA.SemiMagicCubes.WholeSquareHeronCyclicHeight
