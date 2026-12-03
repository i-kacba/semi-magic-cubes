import WholeSquarePhysicalTransversalBridge

/-! The two physical corner contents contribute on opposite sides of the
same omitted cells. The divisibility uses the full pair cube equations. -/
namespace OMA.SemiMagicCubes.WholeSquarePhysicalTransversalScales

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareProjectiveTransversalGrowth
open WholeSquarePhysicalTransversalBridge

private theorem scale_gcd {s C x : ℤ} (hx : s∣C*x) : s ∣ C*(Int.gcd s x:ℤ) := by
  obtain ⟨q,hq⟩ := hx
  refine ⟨C*Int.gcdA s x+q*Int.gcdB s x,?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdB s x*hq

private theorem gcd_step {s x y : ℤ} (eq : s^3 ∣ x^3-y^3) :
    (Int.gcd s x:ℤ) ∣ x-y := by
  let v : ℤ := Int.gcd s x
  have vs : v∣s := Int.gcd_dvd_left _ _
  have vx : v∣x := Int.gcd_dvd_right _ _
  have vd : v^3∣x^3-y^3 := (pow_dvd_pow_of_dvd vs _).trans eq
  have fact : v^3∣y^3 := by
    have q := dvd_sub (pow_dvd_pow_of_dvd vx 3) vd
    rw [sub_sub_cancel] at q
    exact q
  exact dvd_sub vx ((Int.pow_dvd_pow_iff (by decide : 3≠0)).mp fact)

/-- At every prime, the scale part that occurs on the two selected roots
can be carried over to the corresponding differences. -/
theorem scale_transfer {s k x y u v : ℤ} (scale : s∣k*x*u)
    (diag₁ : s^3 ∣ x^3-y^3) (diag₂ : s^3 ∣ u^3-v^3) :
    s ∣ k*(x-y)*(u-v) := by
  let m : ℤ := Int.gcd s x
  let n : ℤ := Int.gcd s u
  have one : s ∣ (k*u)*m := scale_gcd (by simpa only [mul_assoc,mul_left_comm,mul_comm] using scale)
  have two : s ∣ (k*m)*n := scale_gcd (by simpa only [mul_assoc,mul_left_comm,mul_comm] using one)
  exact two.trans (mul_dvd_mul (mul_dvd_mul (dvd_refl k) (gcd_step diag₁)) (gcd_step diag₂))

private theorem swap_products {g : Grid ℤ} (hg : SortedRootGrid g) :
    (d g*Z g) ∣ (score g 1:ℤ)*f g*i g ∧
    (a g*d g) ∣ (score g 1:ℤ)*b g*c g := by
  let k : ℤ := score g 1
  let G : ℤ := WholeSquareProjectiveTransversalFiniteness.transversalContent g
  have ti := score_product hg 1
  change G*k=a g*d g*Z g at ti
  have ta := score_product hg rightSwap
  change G*(score g rightSwap:ℤ)=a g*f g*i g at ta
  have tb := score_product hg leftSwap
  change G*(score g leftSwap:ℤ)=b g*c g*Z g at tb
  refine ⟨⟨score g rightSwap,?_⟩,⟨score g leftSwap,?_⟩⟩
  · apply mul_left_cancel₀ (hg.2.1 0 0).ne'
    linear_combination (score g rightSwap:ℤ)*ti-k*ta
  · apply mul_right_cancel₀ (hg.2.1 2 2).ne'
    linear_combination (score g leftSwap:ℤ)*ti-k*tb

/-- Each corner content divides the product of the two opposite physical
root differences after at most the normalized identity factor. -/
theorem corner_scale_steps {g : Grid ℤ} (hg : SortedRootGrid g) {s t : ℤ}
    (sa : s∣a g) (sb : s∣b g) (sc : s∣c g) (sd : s∣d g)
    (td : t∣d g) (tf : t∣f g) (ti : t∣i g) :
    let k : ℤ := Int.ofNat (score g 1)
    (s ∣ (Int.mul (Int.mul k (f g - e g)) (i g - h g))) ∧
    (t ∣ (Int.mul (Int.mul k (e g - b g)) (h g - c g))) := by
  dsimp only
  obtain ⟨_,_,_,ve,he⟩ := physical_cubes hg
  obtain ⟨u,l⟩ := swap_products hg
  have uk := (sd.trans (dvd_mul_of_dvd_left (dvd_refl (d g)) (Z g))).trans u
  have lk := (td.trans (dvd_mul_of_dvd_right (dvd_refl (d g)) (a g))).trans l
  have vg : (e g)^3-(b g)^3=(f g)^3-(d g)^3 := by
    linear_combination -(AxialSearch.rectangle hg 1 0 2 1)
  have hg' : (h g)^3-(c g)^3=(i g)^3-(d g)^3 := by
    linear_combination -(AxialSearch.rectangle hg 2 1 1 0)
  constructor
  · apply scale_transfer uk
    · rw [ve]
      exact dvd_sub (pow_dvd_pow_of_dvd sc 3) (pow_dvd_pow_of_dvd sa 3)
    · rw [he]
      exact dvd_sub (pow_dvd_pow_of_dvd sb 3) (pow_dvd_pow_of_dvd sa 3)
  · have one : t^3∣(b g)^3-(e g)^3 := by
      have m := dvd_sub (pow_dvd_pow_of_dvd tf 3) (pow_dvd_pow_of_dvd td 3)
      rw [←vg] at m
      exact dvd_sub_comm.mp m
    have two : t^3∣(c g)^3-(h g)^3 := by
      have m := dvd_sub (pow_dvd_pow_of_dvd ti 3) (pow_dvd_pow_of_dvd td 3)
      rw [←hg'] at m
      exact dvd_sub_comm.mp m
    have eq : (score g 1:ℤ)*(e g-b g)*(h g-c g) = (score g 1:ℤ)*(b g-e g)*(c g-h g) := by ring
    change t ∣ (score g 1:ℤ)*(e g-b g)*(h g-c g)
    rw [eq]
    exact scale_transfer lk one two

#print axioms scale_transfer
#print axioms corner_scale_steps
end OMA.SemiMagicCubes.WholeSquarePhysicalTransversalScales
