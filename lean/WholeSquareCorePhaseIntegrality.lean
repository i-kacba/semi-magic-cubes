import WholeSquareCoreFiniteTangents
import Mathlib.Data.Nat.GCD.Basic

/-! Fixed-core gap extraction and the affine charts of the phase cubics. -/
namespace OMA.SemiMagicCubes.WholeSquareCorePhaseIntegrality

open WholeSquareCoreFiniteTangents (phaseProduct phaseProduct_eq)

theorem common_linear_divisor {R : Type*} [CommRing R] {a b c d u v z : R}
    (prim : IsCoprime u v) (h₁ : z ∣ a*u-b*v) (h₂ : z ∣ c*u-d*v) :
    z ∣ a*d-b*c := by
  have du : z ∣ (a*d-b*c)*u := by
    convert dvd_sub (dvd_mul_of_dvd_right h₁ d) (dvd_mul_of_dvd_right h₂ b) using 1
    ring
  have dv : z ∣ (a*d-b*c)*v := by
    convert dvd_sub (dvd_mul_of_dvd_right h₁ c) (dvd_mul_of_dvd_right h₂ a) using 1
    ring
  obtain ⟨s,t,e⟩ := prim
  convert dvd_add (dvd_mul_of_dvd_right du s) (dvd_mul_of_dvd_right dv t) using 1
  linear_combination -(a*d-b*c)*e

theorem common_cubic_divisor {a b c d u v z : ℤ}
    (prim : IsCoprime u v) (h₁ : z ∣ (u*a)^3-(v*b)^3)
    (h₂ : z ∣ (u*c)^3-(v*d)^3) :
    z ∣ a^3*d^3-b^3*c^3 := by
  apply common_linear_divisor (u := u^3) (v := v^3) prim.pow
  · simpa only [mul_pow,mul_comm u a,mul_comm v b] using h₁
  · simpa only [mul_pow,mul_comm u c,mul_comm v d] using h₂

private theorem lcm_cubes {e : Fin 3 → ℕ} {n : ℕ} (h : ∀ j, (e j)^3 ∣ n) :
    ((e 0).lcm ((e 1).lcm (e 2)))^3 ∣ n := by
  rw [← Nat.pow_lcm_pow,← Nat.pow_lcm_pow]
  exact Nat.lcm_dvd (h 0) (Nat.lcm_dvd (h 1) (h 2))

/-- The gap factors have the same exact content, with complementary
cubes coming from the lcm of the opposite line contents. -/
theorem exact_gap_content {e f : Fin 3 → ℕ} {n : ℕ}
    (ep : ∀ j, 0 < e j) (gap : ∀ j, (e j)^3*f j=n) :
    let l := (e 0).lcm ((e 1).lcm (e 2))
    let g := (f 0).gcd ((f 1).gcd (f 2))
    n=l^3*g ∧ ∀ j, f j=g*(l/e j)^3 := by
  dsimp only
  let l := (e 0).lcm ((e 1).lcm (e 2))
  let g := (f 0).gcd ((f 1).gcd (f 2))
  have de : ∀ j, e j ∣ l := by
    intro j
    fin_cases j
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have dg : ∀ j, g ∣ f j := by
    intro j
    fin_cases j
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have dl : l^3 ∣ n := lcm_cubes (fun j => ⟨f j, (gap j).symm⟩)
  let k := n/l^3
  have nk : n=l^3*k := (Nat.mul_div_cancel' dl).symm
  have ek (j : Fin 3) : f j=k*(l/e j)^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (ep j) 3)
    calc
      _ = n := gap j
      _ = l^3*k := nk
      _ = _ := by
        rw [show (e j)^3*(k*(l/e j)^3)=((e j)*(l/e j))^3*k by ring]
        rw [Nat.mul_div_cancel' (de j)]
  have kg : k ∣ g := Nat.dvd_gcd ⟨_,ek 0⟩ (Nat.dvd_gcd ⟨_,ek 1⟩ ⟨_,ek 2⟩)
  have ng : ∀ j, (e j)^3 ∣ n/g := by
    intro j
    obtain ⟨s,hs⟩ := dg j
    apply (Nat.dvd_div_iff_mul_dvd ⟨(e j)^3*s, by rw [←gap j,hs]; ring⟩).mpr
    exact ⟨s,by rw [←gap j,hs]; ring⟩
  have gn : g ∣ n := dvd_trans (dg 0) ⟨(e 0)^3,by rw [←gap 0,mul_comm]⟩
  have gd : g*l^3 ∣ n := (Nat.dvd_div_iff_mul_dvd gn).mp (lcm_cubes ng)
  have gk : g ∣ k := (Nat.dvd_div_iff_mul_dvd dl).mpr (by rwa [mul_comm])
  have eq := Nat.dvd_antisymm kg gk
  change n=l^3*g ∧ ∀ j, f j=g*(l/e j)^3
  rw [←eq]
  exact ⟨nk,ek⟩

/-- The cyclotomic splitting is exact before extracting any cube classes. -/
theorem three_phase_gap {R : Type*} [CommRing R] {ζ : R} (h : ζ^2+ζ+1=0) (a b : R) :
    (a-b)*(a-ζ*b)*(a-ζ^2*b) = a^3-b^3 := by
  calc
    _ = phaseProduct ζ b (-1) a := by unfold phaseProduct; ring
    _ = _ := by rw [phaseProduct_eq h]; ring

theorem three_phase_relation {R : Type*} [CommRing R] {ζ : R} (h : ζ^2+ζ+1=0) (a b : R) :
    a-ζ^2*b = -ζ*(a-b)-ζ^2*(a-ζ*b) := by
  have hc : ζ^3=1 := by linear_combination (ζ-1)*h
  linear_combination (a-b)*h-b*hc

/-- Normalizing any one of the three phase variables gives a fixed
separable diagonal cubic in the other two ratios. -/
theorem diagonal_chart {K : Type*} [Field K]
    {l₀ l₁ l₂ γ₀ γ₁ γ₂ z₀ z₁ z₂ a b : K}
    (zn : z₀ ≠ 0) (h₀ : l₀=γ₀*z₀^3) (h₁ : l₁=γ₁*z₁^3) (h₂ : l₂=γ₂*z₂^3)
    (rel : l₂=a*l₀+b*l₁) :
    γ₂*(z₂/z₀)^3=a*γ₀+b*γ₁*(z₁/z₀)^3 := by
  rw [h₀,h₁,h₂] at rel
  rw [div_pow,div_pow]
  field_simp [zn]
  linear_combination rel

theorem ratio_recovers {K : Type*} [Field K] {a b c d u v r : K}
    (det : a*d-b*c ≠ 0) (vn : v ≠ 0) (hn : a*u-b*v ≠ 0)
    (hr : r=(c*u-d*v)/(a*u-b*v)) :
    u/v=(b*r-d)/(a*r-c) := by
  have e := (eq_div_iff hn).mp hr
  have f : (a*r-c)*u=(b*r-d)*v := by linear_combination e
  have an : a*r-c ≠ 0 := by
    intro az
    have q : (b*r-d)*v=0 := by rw [←f,az,zero_mul]
    have bz := (mul_eq_zero.mp q).resolve_right vn
    apply det
    linear_combination b*az-a*bz
  apply (div_eq_div_iff vn an).mpr
  linear_combination f

/-- For nonnegative depths of the extracted factors, a positive depth in
the normalizer makes both affine denominators have that full depth. -/
theorem phase_denominator_depth {d₀ d₁ d₂ : ℤ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (disjoint : 0 < d₀ → d₁=0 ∧ d₂=0) :
    max 0 (max (d₀-d₁) (d₀-d₂)) = d₀ := by
  by_cases p : 0 < d₀
  · obtain ⟨e₁,e₂⟩ := disjoint p
    simp [e₁,e₂,max_eq_right h₀]
  · have z : d₀=0 := by omega
    rw [z,max_eq_left]
    exact max_le (by omega) (by omega)

#print axioms common_linear_divisor
#print axioms common_cubic_divisor
#print axioms exact_gap_content
#print axioms three_phase_gap
#print axioms three_phase_relation
#print axioms diagonal_chart
#print axioms ratio_recovers
#print axioms phase_denominator_depth

end OMA.SemiMagicCubes.WholeSquareCorePhaseIntegrality
