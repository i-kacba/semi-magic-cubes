import SlopeQuarticReverseModuli

/-! Projective arithmetic of the marked invariant. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic

open SlopeQuarticReverse

def normH {R : Type*} [CommRing R] (x y : R) : R := x^2-x*y+y^2
def dirH {R : Type*} [CommRing R] (x y : R) : R := x*y*(y-x)
def centerH {R : Type*} [CommRing R] (x y : R) : R := x*y*(2*x^2-3*x*y+2*y^2)
def numH {R : Type*} [CommRing R] (x y u v : R) : R :=
  (x*v)^4+(u*y)^4-2*centerH x y*centerH u v
def discH {R : Type*} [CommRing R] (x y : R) : R := 4*(dirH x y)^2*normH x y
def markH {F : Type*} [Field F] (x y u v : F) : F :=
  (numH x y u v)^2/(4*discH x y*discH u v)

theorem num_affine {F : Type*} [Field F] {x y u v : F} (hy : y≠0) (hv : v≠0) :
    y^4*v^4*mixed (x/y) (u/v)=numH x y u v := by
  unfold mixed center coeff numH centerH
  field_simp [hy,hv]
  ring

theorem disc_affine {F : Type*} [Field F] {x y : F} (hy : y≠0) :
    y^8*radSq (x/y)=discH x y := by
  unfold radSq discH dirH normH
  field_simp [hy]

theorem mark_affine {F : Type*} [Field F] {x y u v : F} (hy : y≠0) (hv : v≠0) :
    markH x y u v=(mixed (x/y) (u/v))^2/(4*radSq (x/y)*radSq (u/v)) := by
  unfold markH
  rw [← num_affine (x := x) (u := u) hy hv,← disc_affine (x:=x) hy,← disc_affine (x:=u) hv]
  have nz : y^8*v^8≠0 := mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hv)
  rw [show (y^4*v^4*mixed (x/y) (u/v))^2=(y^8*v^8)*(mixed (x/y) (u/v))^2 by ring,
    show 4*(y^8*radSq (x/y))*(v^8*radSq (u/v))=(y^8*v^8)*(4*radSq (x/y)*radSq (u/v)) by ring]
  exact mul_div_mul_left _ _ nz

theorem mark_rational {x y u v : ℚ} (hy : y≠0) (hv : v≠0) :
    markH x y u v=jMark (x/y) (u/v) := mark_affine hy hv

theorem num_reflect {R : Type*} [CommRing R] (x y u v : R) :
    numH (y-x) y (v-u) v=numH x y u v := by unfold numH centerH; ring

theorem num_invert {R : Type*} [CommRing R] (x y u v : R) :
    numH y x v u=numH x y u v := by unfold numH centerH; ring

theorem disc_reflect {R : Type*} [CommRing R] (x y : R) :
    discH (y-x) y=discH x y := by unfold discH dirH normH; ring

theorem disc_invert {R : Type*} [CommRing R] (x y : R) :
    discH y x=discH x y := by unfold discH dirH normH; ring

def markPoint {R : Type*} [CommRing R] (i : Fin 3) (a : R) : R × R :=
  ![(0,a),(a,a),(a,0)] i

theorem norm_at_mark {R : Type*} [CommRing R] (i : Fin 3) (a : R) :
    normH (markPoint i a).1 (markPoint i a).2=a^2 := by
  fin_cases i <;> simp [normH,markPoint]
  ring

theorem num_at_distinct_marks {R : Type*} [CommRing R] {i j : Fin 3} (ij : i≠j) (a b : R) :
    numH (markPoint i a).1 (markPoint i a).2 (markPoint j b).1 (markPoint j b).2 = a^4*b^4 := by
  fin_cases i <;> fin_cases j <;> simp at ij <;> simp [numH,centerH,markPoint] <;> ring

/-- The weighted cancellation threshold for two slopes reducing to zero. -/
theorem weighted_num_dvd {R : Type*} [CommRing R] {a x y u v : R} {s t e : ℕ}
    (hx : a^s∣x) (hu : a^t∣u) (h : e ≤ s+t) (h₁ : e ≤ 4*s) (h₂ : e ≤ 4*t) :
    a^e ∣ numH x y u v := by
  have hc : a^s ∣ centerH x y := (hx.mul_right y).mul_right _
  have hd : a^t ∣ centerH u v := (hu.mul_right v).mul_right _
  have hp := mul_dvd_mul hc hd
  rw [← pow_add] at hp
  have hx4 : a^(4*s) ∣ (x*v)^4 := by
    simpa only [← pow_mul, Nat.mul_comm 4 s] using pow_dvd_pow_of_dvd (hx.mul_right v) 4
  have hu4 : a^(4*t) ∣ (u*y)^4 := by
    simpa only [← pow_mul, Nat.mul_comm 4 t] using pow_dvd_pow_of_dvd (hu.mul_right y) 4
  unfold numH
  exact dvd_sub (dvd_add ((pow_dvd_pow a h₁).trans hx4) ((pow_dvd_pow a h₂).trans hu4))
    ((pow_dvd_pow a h).trans (by simpa only [mul_assoc] using hp.mul_left (2 : R)))

theorem num_div_same_direction {R : Type*} [CommRing R] {a x y u v : R}
    (hx : a∣x) (hu : a∣u) : a^2 ∣ numH x y u v :=
  weighted_num_dvd (s := 1) (t := 1) (by rwa [pow_one]) (by rwa [pow_one])
    (by decide) (by decide) (by decide)

/-- Multiplying both coordinates of each slope does not change the invariant. -/
theorem mark_scale {F : Type*} [Field F] {a b : F} (ha : a≠0) (hb : b≠0)
    (x y u v : F) : markH (a*x) (a*y) (b*u) (b*v)=markH x y u v := by
  have n : numH (a*x) (a*y) (b*u) (b*v)=a^4*b^4*numH x y u v := by
    unfold numH centerH
    ring
  have d (c X Y : F) : discH (c*X) (c*Y)=c^8*discH X Y := by
    unfold discH dirH normH
    ring
  unfold markH
  rw [n,d,d,
    show (a^4*b^4*numH x y u v)^2=(a^8*b^8)*(numH x y u v)^2 by ring,
    show 4*(a^8*discH x y)*(b^8*discH u v)=(a^8*b^8)*(4*discH x y*discH u v) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))

theorem mark_reflect {F : Type*} [Field F] (x y u v : F) :
    markH (y-x) y (v-u) v=markH x y u v := by
  unfold markH
  rw [num_reflect,disc_reflect,disc_reflect]

theorem mark_invert {F : Type*} [Field F] (x y u v : F) :
    markH y x v u=markH x y u v := by
  unfold markH
  rw [num_invert,disc_invert x y,disc_invert u v]

theorem determinant_bound (x y u v : ℝ)
    (x0 : 0<x) (xy : x<y) (uv : 0<u) (uv' : u<v)
    (win : (u/v)^3<x/y) (ord : x/y<u/v) :
    numH x y u v<0 := by
  have y0 := x0.trans xy
  have v0 := uv.trans uv'
  rw [← num_affine y0.ne' v0.ne']
  exact mul_neg_of_pos_of_neg (by positivity)
    (mixed_negative (div_pos x0 y0) ord ((div_lt_one v0).mpr uv') win)

#print axioms mark_rational
#print axioms num_reflect
#print axioms num_invert
#print axioms disc_reflect
#print axioms disc_invert
#print axioms norm_at_mark
#print axioms num_at_distinct_marks
#print axioms weighted_num_dvd
#print axioms num_div_same_direction
#print axioms mark_scale
#print axioms mark_reflect
#print axioms mark_invert
#print axioms determinant_bound

end OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic
