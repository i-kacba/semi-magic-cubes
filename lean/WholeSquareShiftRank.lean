import WholeSquareShiftCurve

/-! Finite and algebraic inputs for the genus-two shift rank conditions. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftCurve

open CubeProgressions

private def affineCount5 (h k : ZMod 5) : ℕ :=
  (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
    p.2^2 = p.1^6+(4*k-2*h)*p.1^3+h^2).card

/-- The good even sextic has four affine points and two points at infinity. -/
theorem affine_count5 : ∀ h k : ZMod 5, h ≠ 0 → k ≠ 0 → k-h ≠ 0 → affineCount5 h k = 4 := by
  decide +kernel

/-- The smooth model and Coleman bound are the external inputs.
`points` counts all rational points, including the four branch marks. -/
theorem coleman_forces_rank_two {h k : ZMod 5} {points rank : ℕ}
    (hh : h ≠ 0) (hk : k ≠ 0) (hd : k-h ≠ 0) (marks : 10 ≤ points)
    (coleman : rank < 2 → points ≤ affineCount5 h k + 2 + 2) : 2 ≤ rank := by
  rw [affine_count5 h k hh hk hd] at coleman
  by_contra H
  have := coleman (by omega)
  omega

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Marked good branch reduction after rational root scaling, with no arbitrary
rescaling of cube values by a noncube. -/
theorem branch_unit_scaling5 {h k : ℚ} (h0 : h ≠ 0) (k0 : k ≠ 0) (d0 : k-h ≠ 0) :
    (∃ d : ℚ, d ≠ 0 ∧ padicValRat 5 (h*d^3) = 0 ∧
      padicValRat 5 (k*d^3) = 0 ∧ padicValRat 5 ((k-h)*d^3) = 0) ↔
    padicValRat 5 h = padicValRat 5 k ∧ padicValRat 5 h = padicValRat 5 (k-h) ∧
      (3 : ℤ) ∣ padicValRat 5 h := by
  have scale (x d : ℚ) (hx : x ≠ 0) (hd : d ≠ 0) :
      padicValRat 5 (x*d^3) = padicValRat 5 x + 3*padicValRat 5 d := by
    simp only [padicValRat.mul hx (pow_ne_zero _ hd), padicValRat.pow, Nat.cast_ofNat]
  constructor
  · rintro ⟨d,hd,dh,dk,dd⟩
    rw [scale h d h0 hd] at dh
    rw [scale k d k0 hd] at dk
    rw [scale (k-h) d d0 hd] at dd
    exact ⟨by omega, by omega, ⟨-padicValRat 5 d, by omega⟩⟩
  · rintro ⟨hk, hdk, j, hj⟩
    let d : ℚ := (5 : ℚ)^(-j)
    have hd : d ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hv : padicValRat 5 d = -j := by
      dsimp [d]
      have self5 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by decide)
      rw [padicValRat.zpow, self5, mul_one]
    refine ⟨d,hd,?_,?_,?_⟩
    · rw [scale h d h0 hd, hv]; omega
    · rw [scale k d k0 hd, hv]; omega
    · rw [scale (k-h) d d0 hd, hv]; omega

/-- At least one of the three gap products is a noncube, so one of the two
extreme quotients admits a choice of numerator order with this property. -/
theorem some_gap_product_noncube {h k l : ℚ} (k0 : k ≠ 0) (l0 : l ≠ 0)
    (nh : ¬ CubeValue h) :
    ¬ (CubeValue (h*k) ∧ CubeValue (h*l) ∧ CubeValue (k*l)) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  have h0 : h ≠ 0 := fun H => nh ⟨0, by simp [H]⟩
  apply nh
  apply reciprocal_requires_cube h0 (c := a*b/c)
  rw [div_pow,mul_pow,ha,hb,hc]
  exact (div_eq_iff (mul_ne_zero k0 l0)).mpr (by ring)

/-- Distinct rational abscissae of the sextic have distinct elliptic images
unless their product is the irrational number `τ²`. -/
theorem same_elliptic_abscissa {F : Type*} [Field F] {τ k u w : F} (τ0 : τ ≠ 0) (k0 : k ≠ 0)
    (hu : u+τ ≠ 0) (hw : w+τ ≠ 0)
    (eq : k*τ*u/(u+τ)^2 = k*τ*w/(w+τ)^2) : u=w ∨ u*w=τ^2 := by
  have e := (div_eq_div_iff (pow_ne_zero 2 hu) (pow_ne_zero 2 hw)).mp eq
  have p : (u-w)*(τ^2-u*w) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero k0 τ0)
    linear_combination e
  rcases mul_eq_zero.mp p with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h).symm

/-- Cardano's explicit roots of the nonrational-abscissa 3-division cubic,
written with `z = X + 4`. -/
theorem three_division_cardano {F : Type*} [Field F] {k a b : F}
    (ha : a^3 = -16*(k+4)) (hb : b^3 = -4*(k+4)^2) (hab : a*b = 4*(k+4)) :
    (a+b)^3-12*(k+4)*(a+b)+4*(k+4)*(k+8)=0 := by
  linear_combination ha+hb+3*(a+b)*hab

/-- If the order-three Galois element fixes the difference of two conjugates,
their trace is the triple of the original point. -/
theorem trace_three {G : Type*} [AddCommGroup G] {P Q R T : G}
    (hq : Q=P+T) (hr : R=P+2 • T) (ht : 3 • T=0) : P+Q+R=3 • P := by
  rw [hq,hr,show P+(P+T)+(P+2 • T) = 3 • P+3 • T by abel,ht,add_zero]

#print axioms affine_count5
#print axioms coleman_forces_rank_two
#print axioms branch_unit_scaling5
#print axioms some_gap_product_noncube
#print axioms same_elliptic_abscissa
#print axioms three_division_cardano
#print axioms trace_three

end OMA.SemiMagicCubes.WholeSquareShiftCurve
