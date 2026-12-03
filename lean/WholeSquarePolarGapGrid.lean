import WholeSquarePolarGapGcd
import WholeSquarePhysicalScale

/-! The exact gap carrier on all six lines and the crossed numerator
estimate at the maximum root. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarGapGcd

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale

def commonGapGcd (g : Grid ℤ) : ℤ :=
  Int.gcd ((g 0 1)^3-(g 0 0)^3) ((g 0 2)^3-(g 0 0)^3)

/-- For each row the same raw cube-gap content is divided by the cube
of that row's scale and by its primitive ordinary step gcd. -/
theorem row_polar_content {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3)
    {x y z c t m n : ℤ} (cp : 0 < c) (tp : 0 < t)
    (ct : IsCoprime x t) (co : IsCoprime m n)
    (left : y=x+t*m) (right : z=x+t*n)
    (ex : g i 0=c*x) (ey : g i 1=c*y) (ez : g i 2=c*z) :
    (Int.gcd (x+y+z) (z*n+x*(n-m)):ℤ) =
      (Int.gcd (Q m n) (commonGapGcd g/(c^3*t)):ℤ) := by
  let h : ℤ := Int.gcd (y^3-x^3) (z^3-x^3)
  have f : (g 0 1)^3-(g 0 0)^3=c^3*(y^3-x^3) := by
    have r := AxialSearch.rectangle hg i 0 1 0
    rw [ex,ey] at r
    linear_combination -r
  have e : (g 0 2)^3-(g 0 0)^3=c^3*(z^3-x^3) := by
    have r := AxialSearch.rectangle hg i 0 2 0
    rw [ex,ez] at r
    linear_combination -r
  have factor : commonGapGcd g=c^3*h := by
    unfold commonGapGcd
    rw [f,e,Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg (pow_nonneg cp.le 3)]
  have td : t∣h := by
    apply Int.dvd_coe_gcd
    · refine ⟨m*normA x t m,?_⟩
      rw [left]
      unfold normA
      ring
    · refine ⟨n*normA x t n,?_⟩
      rw [right]
      unfold normA
      ring
  have eh : (h/t)*t=h := Int.ediv_mul_cancel td
  have link : commonGapGcd g/(c^3*t)=h/t := by
    apply Int.ediv_eq_of_eq_mul_right (mul_ne_zero (pow_ne_zero 3 cp.ne') tp.ne')
    rw [factor]
    linear_combination -c^3*eh
  rw [link]
  exact exact_polar_content tp ct co left right

/-- Neither polar content shares a prime with the gcd of their two
primitive endpoints. -/
theorem intersection_separate {z w d e : ℤ} (h : IsCoprime d z) (v : IsCoprime e w) :
    IsCoprime (d*e) (Int.gcd z w:ℤ) := by
  exact (h.of_isCoprime_of_dvd_right (Int.gcd_dvd_left ..)).mul_left
    (v.of_isCoprime_of_dvd_right (Int.gcd_dvd_right ..))

/-- The factor retained at the common endpoint enters the upper
envelope only through the usual crossed reconstruction. -/
theorem numerator_product_upper {Z γ x y z w m n a b d e V W : ℤ}
    (xp : 0 < x) (yp : 0 < y) (xz : x < z) (yw : y < w)
    (mp : 0 < m) (mn : m < n) (ap : 0 < a) (ab : a < b)
    (factors : z*w=Z*γ)
    (h : V*d=z*n+x*(n-m)) (v : W*e=w*b+y*(b-a)) :
    V*W*(d*e)<4*Z*γ*n*b := by
  have np := mp.trans mn
  have bp := ap.trans ab
  have zp := xp.trans xz
  have wp := yp.trans yw
  have hp : 0 < z*n+x*(n-m) := by positivity
  have vp : 0 < w*b+y*(b-a) := by positivity
  have hu : z*n+x*(n-m)<2*z*n := by
    have e₁ := mul_lt_mul_of_pos_right xz (sub_pos.mpr mn)
    have e₂ := mul_pos zp mp
    nlinarith only [e₁,e₂]
  have vu : w*b+y*(b-a)<2*w*b := by
    have e₁ := mul_lt_mul_of_pos_right yw (sub_pos.mpr ab)
    have e₂ := mul_pos wp ap
    nlinarith only [e₁,e₂]
  calc
    _ = (V*d)*(W*e) := by ring
    _ = (z*n+x*(n-m))*(w*b+y*(b-a)) := by rw [h,v]
    _ < (2*z*n)*(2*w*b) := mul_lt_mul'' hu vu hp.le vp.le
    _ = 4*(z*w)*n*b := by ring
    _ = _ := by rw [factors]; ring

theorem outer_reconstruction {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (rowHeight g 2:ℤ)*(colHeight g 2:ℤ)=g 2 2*(crossGcd g 2 2:ℤ) := by
  have e : rowHeight g 2*colHeight g 2=(g 2 2).natAbs*crossGcd g 2 2 := by
    rw [height_eq_lcm hg prim]
    change _ = Nat.lcm (rowHeight g 2) (colHeight g 2)*Nat.gcd (rowHeight g 2) (colHeight g 2)
    rw [mul_comm (Nat.lcm ..),Nat.gcd_mul_lcm]
  have h : (rowHeight g 2:ℤ)*(colHeight g 2:ℤ)=((g 2 2).natAbs:ℤ)*(crossGcd g 2 2:ℤ) :=
    by exact_mod_cast e
  rwa [Int.natAbs_of_nonneg (hg.2.1 2 2).le] at h

/-- The two far lines of the fixed-corner eight-cube control retain a
quadratic polar score, even after the full intersection-gcd correction.
The first two inequalities are the fixed-endpoint estimates. -/
theorem eight_polar_floor {u v L k r s γ : ℤ} (up : 0 < u) (vp : 0 < v)
    (Lp : 0 < L) (kp : 0 < k) (rp : 0 < r) (sp : 0 < s)
    (first : 12*v^2 < 333*r) (second : 12*u^2 < 364*s)
    (scale : u*v=L*k) (shared : γ≤12*k) :
    (12*L)^4*γ < 12*(333*364)^2*(r*s)^2 := by
  have c := mul_lt_mul'' first second (by positivity : 0≤12*v^2) (by positivity : 0≤12*u^2)
  have f : (12*L)^2*k^2 < (333*364)*(r*s) := by
    have e := congrArg (fun z : ℤ => 144*z^2) scale
    nlinarith only [c,e]
  have sq := pow_lt_pow_left₀ f (by positivity) (by decide : (2:ℕ)≠0)
  have kg : k≤k^4 := by
    have one : (1:ℤ)≤k := by omega
    have p : 1≤k^3 := one_le_pow₀ one
    simpa only [one_mul,←pow_succ] using mul_le_mul_of_nonneg_right p kp.le
  have a : (12*L)^4*γ≤(12*L)^4*(12*k^4) :=
    mul_le_mul_of_nonneg_left (shared.trans (mul_le_mul_of_nonneg_left kg (by decide))) (by positivity)
  have b := mul_lt_mul_of_pos_left sq (by decide : (0:ℤ)<12)
  nlinarith only [a,b]

#print axioms row_polar_content
#print axioms intersection_separate
#print axioms numerator_product_upper
#print axioms outer_reconstruction
#print axioms eight_polar_floor

end OMA.SemiMagicCubes.WholeSquarePolarGapGcd
