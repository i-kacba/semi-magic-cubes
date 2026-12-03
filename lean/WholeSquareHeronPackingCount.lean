import WholeSquareHeronFixedTwist
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Integral mark fibres and exponent transfer for the Helfgott--Venkatesh bound. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPackingCount

abbrev Triple := ℕ × ℕ × ℕ

def product (a : Triple) : ℕ := a.1*a.2.1
def trace (a : Triple) : ℤ := (a.1:ℤ)^3+(a.2.1:ℤ)^3-(a.2.2:ℤ)^3

/-- At a prescribed integral mark each divisor of the abscissa divided by
four gives at most one ordered positive root-product triple. -/
theorem mark_fibre (S : Finset Triple) {P : ℕ} {T : ℤ}
    (positive : ∀ a∈S, 0<a.1 ∧ 0<a.2.1)
    (mark : ∀ a∈S, product a=P ∧ trace a=T) : S.card ≤ P.divisors.card := by
  have sub : S.image Prod.fst ⊆ P.divisors := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ap,bp⟩ := positive a ha
    have e := (mark a ha).1
    unfold product at e
    exact Nat.mem_divisors.mpr ⟨⟨a.2.1,e.symm⟩, e ▸ (Nat.mul_pos ap bp).ne'⟩
  have inj : Set.InjOn Prod.fst (↑S : Set Triple) := by
    intro a ha b hb eq
    have ha' : a ∈ S := ha
    have hb' : b ∈ S := hb
    have e := (mark a ha').1.trans (mark b hb').1.symm
    unfold product at e
    rw [eq] at e
    have bEq := mul_left_cancel₀ (positive b hb').1.ne' e
    have t := (mark a ha').2.trans (mark b hb').2.symm
    unfold trace at t
    rw [eq,bEq] at t
    have cEq : a.2.2=b.2.2 := by
      have h : (a.2.2:ℤ)^3=(b.2.2:ℤ)^3 := by linarith only [t]
      exact_mod_cast (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun x : ℤ => x^3)).injective h
    exact Prod.ext eq (Prod.ext bEq cEq)
  rw [←Finset.card_image_of_injOn inj]
  exact Finset.card_le_card sub

/-- The nonminimal raw short equation is related to the fixed twist by
the usual rational scale, with no minimality hypothesis. -/
theorem raw_model {K : Type*} [Field K] {x y d u : K} (un : u≠0) :
    y^2=x^3+16*d*u^6 ↔ (y/u^3)^2=(x/u^2)^3+16*d := by
  constructor <;> intro he
  · field_simp [un]
    linear_combination he
  · field_simp [un] at he
    linear_combination he

theorem denominator_divisibility (x y : ℤ) {u : ℕ} (u0 : u ≠ 0) :
    ((x:ℚ)/(u:ℚ)^2).den ∣ u^2 ∧ ((y:ℚ)/(u:ℚ)^3).den ∣ u^3 := by
  rw [WholeSquareUnitaryScale.fraction_den x u 2 u0,WholeSquareUnitaryScale.fraction_den y u 3 u0]
  exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _),Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)⟩

/-- A strict margin remains after interpolating both counts with the
fractional rank moment, using `7/25` above the HV rate. -/
theorem rank_moment_margin : (39:ℝ)/20*(7/25) < Real.log 3/2 := by
  linarith only [Real.log_three_gt_d9]

theorem exponent_budget {p : ℝ} (pl : 61/50 ≤ p) (pu : p ≤ 49/40) :
    let q := (p+1)/2
    let b := p/36
    let σ := b-(p-q)/6
    let θ : ℝ := 39/40
    let s : ℝ := 299/200
    0 < σ ∧ 2*b*s < p-q ∧ 0 < 1-θ/3-(1-θ)*(4*b-σ) ∧
      θ+(1-θ)*p+s*(1-θ/3-(1-θ)*(4*b-σ)) < 2011/1000 ∧
      (3+p)/2-2*b*s < 2011/1000 ∧ (3+q)/2-b*s < 2011/1000 := by
  dsimp only
  exact ⟨by linarith only [pu], by linarith only [pl], by linarith only [pu],
    by linarith only [pu], by linarith only [pu], by linarith only [pu]⟩

/-- Combine the deterministic pair cap with the two per-scale packing caps.
The power on the rank factor is exactly the interpolation weight. -/
theorem interpolate_pair {N A U R θ : ℝ} (Np : 0 < N) (Up : 0 < U) (Rp : 0 < R)
    (d : N ≤ A) (c : N ≤ U*R) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    N ≤ A^(1-θ)*U^θ*R^θ := by
  have one : 0 ≤ 1-θ := sub_nonneg.mpr t1
  have l := Real.rpow_le_rpow Np.le d one
  have h := Real.rpow_le_rpow Np.le c t0
  have split : N^(1-θ)*N^θ=N := by
    rw [←Real.rpow_add Np,sub_add_cancel,Real.rpow_one]
  rw [←split, mul_assoc]
  rw [Real.mul_rpow Up.le Rp.le] at h
  exact mul_le_mul l h (Real.rpow_nonneg Np.le _) (Real.rpow_nonneg (Np.trans_le d).le _)

/-- Even a full squared packing moment with the same scale factor has
an exponent above two when combined by the two-bound cut. -/
theorem balance_floor {p : ℝ} (pl : 61/50 ≤ p) :
    2 < 1+(1+p)/(2+6*(p/36)) := by
  have den : 0<2+6*(p/36) := by linarith only [pl]
  have bound : 1<(1+p)/(2+6*(p/36)) := (lt_div_iff₀ den).2 (by linarith only [pl])
  linarith only [bound]

#print axioms interpolate_pair
#print axioms balance_floor

#print axioms mark_fibre
#print axioms raw_model
#print axioms denominator_divisibility
#print axioms rank_moment_margin
#print axioms exponent_budget

end OMA.SemiMagicCubes.WholeSquareHeronPackingCount
