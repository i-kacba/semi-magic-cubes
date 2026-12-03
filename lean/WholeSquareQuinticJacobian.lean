import Mathlib
import WholeSquareTieFibreTrace

/-! Branch differences, dual descent evaluation and the tied degree-two map. -/
namespace OMA.SemiMagicCubes.WholeSquareQuinticJacobian

abbrev K := ZMod 3
/-- Branch order is 0,1,x,y,z,infinity. Entries are the divisors of
a,b,c,d, divided by three on the quintic. -/
def branch (a b c d : K) : Fin 6 → K := ![-d,-c,-a,a+b,-b,c+d]

theorem private_orders : ∀ a b c d : K, branch a b c d=0 ↔
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by decide +kernel

/-- On the cyclic quotient one can subtract the all-ones vector. -/
theorem residual_orders : ∀ a b c d : K, (∃ h, branch a b c d=fun _ => h) ↔
    a=b ∧ b=c ∧ c=d := by decide +kernel

/-- Unramified at each of the six marks after taking the product character. -/
theorem product_weights : branch 1 1 1 1=fun _ => -1 := by decide +kernel

/-- Local unit normalization at infinity uses s=Y/t².
The units of c,d have opposite classes after removing s³. -/
theorem infinity_units (y : ℚ) : (-(1-y)*y*(1-y))*(y^2*(1-y))=(-y*(1-y))^3 := by ring

/-- Evaluation of t-α at P-B∞. A and B denote [y] and [1-y].
The three interior differences have common class K0 on full lifts. -/
theorem full_branch_evaluation : ∀ A B K0 : K,
    let S := A+B
    ![A+S,B+S,K0+S,K0+S,K0+S]=![B-A,A-B,K0+S,K0+S,K0+S] := by decide +kernel

theorem branch_pair_lifts : ∀ A B : K,
    let S := A+B
    let atZero : Fin 5 → K := ![S+S,S,A+S,A+S,A+S]
    let atOne : Fin 5 → K := ![S,S+S,B+S,B+S,B+S]
    atZero+atOne=0 := by decide +kernel

/-- In a dual isogeny pair with composite [3], a nonzero branch class
in the rational dual-isogeny image gives nonzero rational 3-torsion there. -/
theorem dual_branch_torsion {J J' : Type*} [AddCommGroup J] [AddCommGroup J']
    (π : J →+ J') (ψ : J' →+ J) (comp : ∀ q, π (ψ q)=(3:ℤ) • q)
    {v : J} (nz : v≠0) (killed : π v=0) (liftable : ∃ q, ψ q=v) :
    ∃ q : J', q≠0 ∧ (3:ℤ) • q=0 := by
  obtain ⟨q,h⟩ := liftable
  exact ⟨q,fun hq => nz (by simpa [hq] using h.symm),by rw [←comp,h,killed]⟩

theorem tie_partner {a y t : ℚ} (ht : t-y≠0) (tn : t≠0) :
    let Q := t*(t-a)/(t-y)
    Q*y/t=y*(a-t)/(y-t) ∧ t^2-(a+Q)*t+Q*y=0 := by
  dsimp only
  constructor <;> field_simp [ht,tn,show y-t≠0 by grind] <;> ring

/-- Both ties: equality of the two pole parameters would identify two
distinct physical cube values. For the reverse tie, u denotes 1-φ. -/
theorem physical_not_fixed {t u left right : ℚ} (tn : t≠0) (distinct : left≠right)
    (mid : t*left=u*right) : t≠u := by
  rintro rfl
  exact distinct (mul_left_cancel₀ tn mid)

theorem anti_branch : ∀ a b c : K, (∃ k : K,
    (![a,b,c,-a,-b,-c] : Fin 6 → K)=fun _ => k) ↔ a=0 ∧ b=0 ∧ c=0 := by decide +kernel

/-- Two distinct rational points with distinct base images produce a new
Prym coset if mixed degree-two divisors are unique. -/
theorem prym_new_coset {J : Type*} [AddCommGroup J] (ρ : J →+ J) (p q : J)
    (unique : p+ρ q≠q+ρ p) : ρ (p-q)≠p-q := by
  rw [map_sub]
  intro h
  apply unique
  simpa only [add_comm] using (sub_eq_sub_iff_add_eq_add.mp h).symm

#print axioms private_orders
#print axioms residual_orders
#print axioms product_weights
#print axioms infinity_units
#print axioms full_branch_evaluation
#print axioms branch_pair_lifts
#print axioms dual_branch_torsion
#print axioms tie_partner
#print axioms physical_not_fixed
#print axioms anti_branch
#print axioms prym_new_coset
#print axioms OMA.SemiMagicCubes.WholeSquareTieFibreTrace.character_counts
#print axioms OMA.SemiMagicCubes.WholeSquareTieFibreTrace.elliptic_and_full_support
end OMA.SemiMagicCubes.WholeSquareQuinticJacobian
