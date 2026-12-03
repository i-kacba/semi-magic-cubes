import WholeSquareFibreHeight

/-! Exact simultaneous denominator budget on the four-cube lift. -/
namespace OMA.SemiMagicCubes.WholeSquareFibreJointBudget

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareFibreHeight
open WholeSquareCanonicalAxialCutoff (axes)

local notation "H" => Height.mulHeight₁

private theorem height_div_le (x y : ℚ) : H (x/y) ≤ H x * H y := by
  rw [div_eq_mul_inv, ←Height.mulHeight₁_inv y]
  exact Height.mulHeight₁_mul_le _ _

/-- The fourth complement can shorten the path to the unmarked same-axis
height. Transposing gives the same statement with the other marker. -/
theorem fourth_marker_product (a A b B : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hB : B ≠ 0) :
    H a * H A * H b * H B ≤ H a^4 * H (a*b) * H (a*B) *
      min (H (a*b)*H (A*b)) (H (a*B)*H (A*B)) := by
  have nn (x : ℚ) : 0 ≤ H x := Height.mulHeight₁_nonneg x
  let m := min (H (a*b)*H (A*b)) (H (a*B)*H (A*B))
  have mn : 0 ≤ m := le_min (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _))
  have opposite (x : ℚ) : H x ≤ H a * H (a*x) := calc
    _ = H ((a*x)/a) := by rw [mul_div_cancel_left₀ x ha]
    _ ≤ _ := by simpa only [mul_comm] using height_div_le (a*x) a
  have same (x : ℚ) (hx : x ≠ 0) : H A ≤ H a * (H (a*x)*H (A*x)) := calc
    _ = H (((A*x)/(a*x))*a) := by
      congr 1
      field_simp [ha,hx]
    _ ≤ H ((A*x)/(a*x)) * H a := Height.mulHeight₁_mul_le _ _
    _ ≤ _ := by
      rw [mul_comm (H a), mul_comm (H (a*x))]
      exact mul_le_mul_of_nonneg_right (height_div_le (A*x) (a*x)) (nn _)
  have am : H A ≤ H a * m := by
    unfold m
    rw [mul_min_of_nonneg _ _ (nn _)]
    exact le_min (same b hb) (same B hB)
  have nm := mul_nonneg (nn a) mn
  calc
    _ ≤ H a * (H a*m) * (H a*H (a*b)) * (H a*H (a*B)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left am (nn a)) (opposite b) (nn b)
        (mul_nonneg (nn a) nm)) (opposite B) (nn B)
        (mul_nonneg (mul_nonneg (nn a) nm) (mul_nonneg (nn a) (nn _)))
    _ = _ := by change _ = H a^4 * H (a*b) * H (a*B) * m; ring

def denominatorProduct (g : Grid ℤ) : ℕ := ∏ i : Fin 4, (axis g i).den

def overlap (g : Grid ℤ) : ℕ := denominatorProduct g / axisLcm g

noncomputable def axisTop (g : Grid ℤ) : ℝ :=
  max (axis g 1 : ℝ) (axis g 3 : ℝ)

noncomputable def joint (g : Grid ℤ) : ℝ := ((axisLcm g : ℝ)*axisTop g)^3

theorem overlap_exact (g : Grid ℤ) :
    axisLcm g * overlap g = denominatorProduct g := by
  have dj (i : Fin 4) : (axis g i).den ∣ denominatorProduct g :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have bd : axisLcm g ∣ denominatorProduct g :=
    Nat.lcm_dvd (dj 0) (Nat.lcm_dvd (dj 1) (Nat.lcm_dvd (dj 2) (dj 3)))
  unfold overlap
  rw [mul_comm, Nat.div_mul_cancel bd]

private theorem axis_eq (g : Grid ℤ) (i : Fin 4) :
    (axis g i : ℝ) = (axes g i : ℝ)/(g 0 0 : ℝ) := by
  unfold axis
  push_cast
  rfl

theorem joint_max {g : Grid ℤ} (hg : g ∈ candidates) :
    (axisLcm g : ℝ)*axisTop g = max (g 0 2 : ℝ) (g 2 0 : ℝ) := by
  have piv : (axisLcm g : ℝ) = (g 0 0 : ℝ) := by exact_mod_cast (pivot_lcm hg).1
  have p : (0 : ℝ) < g 0 0 := by exact_mod_cast hg.1.2.1 0 0
  unfold axisTop
  rw [piv,axis_eq,axis_eq]
  change (g 0 0 : ℝ)*max ((g 0 2 : ℝ)/g 0 0) ((g 2 0 : ℝ)/g 0 0) = _
  rw [mul_max_of_nonneg _ _ p.le]
  simp only [← mul_div_assoc, mul_div_cancel_left₀ _ p.ne']

/-- The lcm budget has the same cubic order as the true root height. -/
theorem joint_comparison {g : Grid ℤ} (hg : g ∈ candidates) :
    joint g ≤ (Z g)^3 ∧ (Z g)^3 < 2*joint g := by
  unfold joint
  rw [joint_max hg]
  have u : (0:ℝ) < g 0 2 := by exact_mod_cast hg.1.2.1 0 2
  have v : (0:ℝ) < g 2 0 := by exact_mod_cast hg.1.2.1 2 0
  have p : (0:ℝ) < g 0 0 := by exact_mod_cast hg.1.2.1 0 0
  have uz : (g 0 2 : ℝ) ≤ Z g := by
    unfold Z
    exact_mod_cast (hg.1.2.2.2.1 2).monotone (by decide : (0:Fin 3)≤2)
  have vz : (g 2 0 : ℝ) ≤ Z g := by
    unfold Z
    exact_mod_cast (hg.1.2.2.1 2).monotone (by decide : (0:Fin 3)≤2)
  have a : (Z g)^3+(g 0 0 : ℝ)^3=(g 2 0 : ℝ)^3+(g 0 2 : ℝ)^3 := by
    unfold Z
    exact_mod_cast hg.1.2.2.2.2 2 2
  refine ⟨pow_le_pow_left₀ (u.le.trans (le_max_left ..)) (max_le uz vz) _,?_⟩
  have x := pow_le_pow_left₀ u.le (le_max_left (g 0 2 : ℝ) (g 2 0 : ℝ)) 3
  have y := pow_le_pow_left₀ v.le (le_max_right (g 0 2 : ℝ) (g 2 0 : ℝ)) 3
  linarith only [a,x,y,pow_pos p 3]

private theorem axis_ge_one {g : Grid ℤ} (hg : g ∈ candidates) (i : Fin 4) :
    (1:ℝ) ≤ axis g i := by
  have p : (0:ℝ)<g 0 0 := by exact_mod_cast hg.1.2.1 0 0
  rw [axis_eq,le_div_iff₀ p,one_mul]
  fin_cases i
  · exact_mod_cast (hg.1.2.2.1 0).monotone (by decide : (0:Fin 3)≤1)
  · exact_mod_cast (hg.1.2.2.1 0).monotone (by decide : (0:Fin 3)≤2)
  · exact_mod_cast (hg.1.2.2.2.1 0).monotone (by decide : (0:Fin 3)≤1)
  · exact_mod_cast (hg.1.2.2.2.1 0).monotone (by decide : (0:Fin 3)≤2)

/-- The overlap of axial root denominators is usable once, independently
of which of the four complements parametrizes the fibre. -/
theorem overlap_saving {g : Grid ℤ} (hg : g ∈ candidates) :
    (Z g)^3*(overlap g : ℝ)^3 < 2*(∏ i : Fin 4, H (axis g i))^3 := by
  have ov : (0:ℝ) < overlap g := by
    have d : 0 < denominatorProduct g := Finset.prod_pos fun i _ => (axis g i).den_pos
    rw [←overlap_exact] at d
    exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul d.ne')
  have ab (i : Fin 4) : (axis g i : ℝ) ≤ ∏ j : Fin 4, (axis g j : ℝ) := by
    have d : 1 ≤ ∏ j ∈ Finset.univ.erase i, (axis g j : ℝ) :=
      Finset.one_le_prod fun j _ => axis_ge_one hg j
    calc
      _ ≤ (∏ j ∈ Finset.univ.erase i, (axis g j : ℝ))*(axis g i : ℝ) :=
        le_mul_of_one_le_left (by linarith only [axis_ge_one hg i]) d
      _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have height (i : Fin 4) :
      (axis g i : ℝ)*((axis g i).den : ℝ) ≤ H (axis g i) := by
    have e : (axis g i : ℝ)*((axis g i).den : ℝ) = (axis g i).num := by
      exact_mod_cast Rat.mul_den_eq_num (axis g i)
    have nn : 0 ≤ (axis g i).num := Rat.num_nonneg.mpr (by
      have h := axis_ge_one hg i
      have q : (0:ℝ) ≤ axis g i := by linarith
      exact_mod_cast q)
    have abs : ((axis g i).num.natAbs : ℝ) = (axis g i).num := by
      rw [←Int.cast_natCast,Int.natAbs_of_nonneg nn]
    rw [e,←abs,reduced_height]
    exact_mod_cast (le_max_left (axis g i).num.natAbs (axis g i).den)
  have p : (axisLcm g : ℝ) * (overlap g : ℝ) = (denominatorProduct g : ℝ) := by
    exact_mod_cast overlap_exact g
  have total : ((axisLcm g : ℝ)*axisTop g)*(overlap g : ℝ) ≤ ∏ i : Fin 4, H (axis g i) := calc
    _ = axisTop g * (denominatorProduct g : ℝ) := by rw [←p]; ring
    _ ≤ (∏ i : Fin 4, (axis g i : ℝ)) * (denominatorProduct g : ℝ) :=
      mul_le_mul_of_nonneg_right (max_le (ab 1) (ab 3)) (by positivity)
    _ = ∏ i : Fin 4, (axis g i : ℝ)*((axis g i).den : ℝ) := by
      unfold denominatorProduct
      push_cast
      rw [Finset.prod_mul_distrib]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => by
      have h := axis_ge_one hg i
      exact mul_nonneg (by linarith) (by positivity)) fun i _ => height i
  have mp : 0 ≤ (axisLcm g : ℝ)*axisTop g*(overlap g : ℝ) := by
    have h : 0 ≤ axisTop g := (by linarith only [axis_ge_one hg 1] : (0:ℝ)≤axis g 1).trans (le_max_left ..)
    exact mul_nonneg (mul_nonneg (by positivity) h) ov.le
  calc
    _ < (2*joint g)*(overlap g : ℝ)^3 :=
      mul_lt_mul_of_pos_right (joint_comparison hg).2 (pow_pos ov 3)
    _ = 2*(((axisLcm g : ℝ)*axisTop g)*(overlap g : ℝ))^3 := by unfold joint; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp total 3) (by norm_num)

theorem refined_bridge {g : Grid ℤ} (hg : g ∈ candidates) :
    (Z g)^3*(overlap g : ℝ)^3 < 2*(R g)^12*(T g)^4 := by
  apply (overlap_saving hg).trans_le
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (height_bridge hg).2.2.2
    (by norm_num : (0:ℝ) ≤ 2)

/-- A subcritical assumption on any admissible joint budget gives an
explicit cutoff. The exponents a/b are represented without real powers. -/
theorem subcritical {z B C : ℝ} (zp : 0 < z) {a b : ℕ} (b0 : 0 < b) (ab : a ≤ 3*b)
    (bound : z^3 < 2*B) (small : B^b ≤ C*z^(3*b-a)) : z^a < 2^b*C := by
  have e : z^(3*b) < 2^b*B^b := by
    rw [pow_mul,←mul_pow]
    exact pow_lt_pow_left₀ bound (pow_nonneg zp.le 3) b0.ne'
  have h : z^a*z^(3*b-a)<(2^b*C)*z^(3*b-a) := calc
    _ = z^(3*b) := by rw [←pow_add,Nat.add_sub_of_le ab]
    _ < 2^b*B^b := e
    _ ≤ _ := by
      simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left small (by positivity : 0≤(2:ℝ)^b)
  by_contra! contra
  have bad := mul_le_mul_of_nonneg_right contra (pow_nonneg zp.le (3*b-a))
  exact (not_lt_of_ge bad) h

theorem grid_subcritical {g : Grid ℤ} (hg : g ∈ candidates) {a b : ℕ}
    (b0 : 0 < b) (ab : a ≤ 3*b) {C : ℝ}
    (cap : ((R g)^12*(T g)^4)^b ≤ C*(Z g)^(3*b-a)) : (Z g)^a < 2^b*C := by
  have zp : 0 < Z g := by
    unfold Z
    exact_mod_cast hg.1.2.1 2 2
  apply subcritical zp b0 ab ?_ cap
  simpa only [mul_assoc] using (height_bridge hg).1

/-- The two matchings give the same common cancellation factor, after
taking the lcm of their retained denominator products. -/
theorem cofactor_lcm {P A B U V : ℕ} (p0 : P ≠ 0)
    (a : P=A*U) (b : P=B*V) : A.lcm B * U.gcd V = P := by
  have a0 := left_ne_zero_of_mul (a ▸ p0)
  have b0 := left_ne_zero_of_mul (b ▸ p0)
  have u0 := right_ne_zero_of_mul (a ▸ p0)
  have v0 := right_ne_zero_of_mul (b ▸ p0)
  have l0 := Nat.lcm_ne_zero a0 b0
  have g0 := (Nat.gcd_pos_of_pos_left V (Nat.pos_of_ne_zero u0)).ne'
  apply Nat.eq_of_factorization_eq (mul_ne_zero l0 g0) p0
  intro p
  have x : P.factorization p=A.factorization p+U.factorization p := by
    rw [a,Nat.factorization_mul a0 u0,Finsupp.add_apply]
  have y : P.factorization p=B.factorization p+V.factorization p := by
    rw [b,Nat.factorization_mul b0 v0,Finsupp.add_apply]
  rw [Nat.factorization_mul l0 g0,Finsupp.add_apply,Nat.factorization_lcm a0 b0,
    Nat.factorization_gcd u0 v0,Finsupp.sup_apply,Finsupp.inf_apply]
  omega

def productGcd (u v : ℚ) : ℕ := (u.num*v.num).natAbs.gcd (u.den*v.den)

/-- Exact cancellation in the product of all four complement denominators,
using both opposite rectangular matchings. -/
theorem denominator_matchings (u U v V : ℚ) :
    u.den*U.den*v.den*V.den =
      ((u*v).den*(U*V).den).lcm ((u*V).den*(U*v).den) *
        (productGcd u v * productGcd U V).gcd (productGcd u V * productGcd U v) := by
  symm
  apply cofactor_lcm (mul_ne_zero (mul_ne_zero (mul_ne_zero u.den_ne_zero U.den_ne_zero)
    v.den_ne_zero) V.den_ne_zero)
  · calc
      _ = (u.den*v.den)*(U.den*V.den) := by ring
      _ = _ := by
        rw [Rat.den_mul_den_eq_den_mul_gcd u v,Rat.den_mul_den_eq_den_mul_gcd U V]
        unfold productGcd
        ring
  · calc
      _ = (u.den*V.den)*(U.den*v.den) := by ring
      _ = _ := by
        rw [Rat.den_mul_den_eq_den_mul_gcd u V,Rat.den_mul_den_eq_den_mul_gcd U v]
        unfold productGcd
        ring

/-- Rationality of a lifted quotient makes its denominator cancellation
an exact cube. -/
theorem cancellation_cube {u v : ℚ} {a b c : ℕ}
    (hu : u.den=a^3) (hv : v.den=b^3) (h : (u*v).den=c^3) :
    ∃ w : ℕ, productGcd u v=w^3 := by
  have e := Rat.den_mul_den_eq_den_mul_gcd u v
  change u.den*v.den=(u*v).den*productGcd u v at e
  rw [hu,hv,h,←mul_pow] at e
  have d : c ∣ a*b := (Nat.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp ⟨_,e⟩
  obtain ⟨w,hw⟩ := d
  have cp : 0<c := by
    by_contra! h0
    have z : c=0 := by omega
    exact (u*v).den_ne_zero (by simp [h,z])
  refine ⟨w,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos cp 3)
  rw [hw,mul_pow] at e
  exact e.symm

theorem grid_cancellation_cube {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) :
    let x := WholeSquareProjectiveUniform.normalize g
    ∃ w : ℕ, productGcd (WholeSquareRectangleTorus.complement (x i 0))
      (WholeSquareRectangleTorus.complement (x 0 j))=w^3 := by
  let x := WholeSquareProjectiveUniform.normalize g
  let r := WholeSquareRectangleTorus.quotient x i j
  have hx := WholeSquareProjectiveUniform.normalize_mem hg
  have u := (hx.1.2.1 i 0).ne'
  have v := (hx.1.2.1 0 j).ne'
  have h : 1-r^3=WholeSquareRectangleTorus.complement (x i 0) *
      WholeSquareRectangleTorus.complement (x 0 j) :=
    (WholeSquareRectangleTorus.complement_iff u v).2 (by simpa [hx.2] using hx.1.2.2.2.2 i j)
  have hd : (1-r^3).den=r.den^3 := by
    rw [Rat.ofNat_sub_den,Rat.den_pow]
  exact cancellation_cube (complement_den u) (complement_den v) (h ▸ hd)

/-- Product of the four inverse axis cubes in the common parameter.
The branch factors remain distinct on the ordered chart. -/
theorem branch_product {K : Type*} [Field K] (t k L M : K) (ht : t ≠ 0) :
    ((1-t)*(1-k*t)*(1-L/t)*(1-M/t))*t^2 =
      (1-t)*(1-k*t)*(t-L)*(t-M) := by
  field_simp [ht]

#print axioms fourth_marker_product
#print axioms overlap_exact
#print axioms joint_max
#print axioms joint_comparison
#print axioms overlap_saving
#print axioms refined_bridge
#print axioms subcritical
#print axioms grid_subcritical
#print axioms cofactor_lcm
#print axioms denominator_matchings
#print axioms cancellation_cube
#print axioms grid_cancellation_cube
#print axioms branch_product

end OMA.SemiMagicCubes.WholeSquareFibreJointBudget
