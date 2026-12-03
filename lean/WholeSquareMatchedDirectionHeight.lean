import WholeSquareMatchedDiscriminantHeight

/-! Arithmetic of the second blowup on the fixed elliptic threefold.
The discrepancy and local ideal height comparisons are written inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedDirectionHeight

open WholeSquareMatchedDiscriminantHeight
open scoped BigOperators

/-- After putting the exceptional gap first, the physical cube factors
force all three reads to approach zero, even at nonunit cells. -/
theorem aligned_read {p : ℕ} [Fact p.Prime] {T : ℚ}
    (tn : T≠0) (sn : 1-T≠0)
    (u : padicValRat p T%3≠0) (v : padicValRat p (1-T)%3=0) :
    0<padicValRat p T ∧ padicValRat p (1-T)=0 := by
  have sum : T+(1-T)=1 := by ring
  have nz : T+(1-T)≠0 := by simpa only [sum] using (one_ne_zero : (1:ℚ)≠0)
  have ne : padicValRat p T≠padicValRat p (1-T) := by omega
  have h := padicValRat.add_eq_min nz tn sn ne
  rw [sum,padicValRat.one] at h
  have un : padicValRat p T≠0 := by omega
  omega

/-- The two colliding cubed entries have congruent unit parts even
when their common valuation is positive. -/
theorem aligned_cell_quotient {p : ℕ} [Fact p.Prime] {T θ : ℚ}
    (tp : 0<padicValRat p T) (hp : 0<padicValRat p θ)
    (sn : 1-θ≠0) :
    let q := (1-T)/(1-θ)
    q=1 ∨ 0<padicValRat p (q-1) := by
  have hn : θ≠0 := by intro h; simp [h] at hp
  have den : padicValRat p (1-θ)=0 := by
    have ne : padicValRat p (1:ℚ)≠padicValRat p (-θ) := by
      rw [padicValRat.one,padicValRat.neg]
      omega
    rw [sub_eq_add_neg, padicValRat.add_eq_min (by simpa only [sub_eq_add_neg] using sn)
      one_ne_zero (neg_ne_zero.mpr hn) ne, padicValRat.one,padicValRat.neg]
    exact min_eq_left hp.le
  by_cases e : T=θ
  · left
    simp only [e,div_self sn]
  · right
    have nz : θ-T≠0 := sub_ne_zero.mpr (fun q => e q.symm)
    have low := padicValRat.min_le_padicValRat_add (p:=p)
      (show θ+(-T)≠0 by simpa only [sub_eq_add_neg] using nz)
    rw [←sub_eq_add_neg,padicValRat.neg] at low
    rw [show (1-T)/(1-θ)-1=(θ-T)/(1-θ) by field_simp [sn] <;> ring,
      padicValRat.div nz sn,den,sub_zero]
    exact (lt_min tp hp).trans_le (by simpa only [min_comm] using low)

/-- At good specialization a shared prime invisible in the ratio
must approach a branch with diagonal cubic inertia. -/
theorem diagonal_inertia {a b s : ZMod 3} (nz : a*s≠0) (eq : a*s=b*s) :
    a≠0 ∧ a=b := by
  refine ⟨left_ne_zero_of_mul nz,?_⟩
  exact mul_right_cancel₀ (right_ne_zero_of_mul nz) eq

private theorem single_mass (S : Finset ℕ) (f : ℕ → Fin 3) (w : ℕ → ℝ) :
    axisMass S f w=covered S f (fun _=>0) w+second S f w := by
  simpa [axisMass,shared,second,show (0:Fin 3)≠2 by decide] using
    mass_identity S f (fun _=>0) w

/-- The extra line blowup on each side pays for a common prime.
The two cubic fields have separate discriminants. -/
theorem two_model_budget {S : Finset ℕ} {d e : ℕ → Fin 3} {w : ℕ → ℝ}
    {exc disc ample eps Clocal Cdisc Cvojta : ℝ}
    (contact : (2/3)*(axisMass S d w+axisMass S e w)+(2/3)*shared S d e w≤exc+Clocal)
    (discriminant : disc≤(2/3)*(covered S d (fun _=>0) w+
      covered S e (fun _=>0) w)+Cdisc)
    (vojta : exc≤disc+eps*ample+Cvojta) :
    (2/3)*(shared S d e w+second S d w+second S e w)≤
      eps*ample+(Clocal+Cdisc+Cvojta) := by
  rw [single_mass S d w,single_mass S e w] at contact
  linarith only [contact,discriminant,vojta]

/-- With a noncubical center both middle tags can shift by its order.
All other cubical factors can be put in the witness a. -/
theorem center_digit_shift {p : ℕ} [Fact p.Prime] {D U a : ℚ}
    (dn : D≠0) (un : U≠0) (an : a≠0) :
    padicValRat p (D*(a^3/U^2))%3=(padicValRat p D+padicValRat p U)%3 := by
  rw [padicValRat.mul dn (div_ne_zero (pow_ne_zero 3 an) (pow_ne_zero 2 un)),
    padicValRat.div (pow_ne_zero 3 an) (pow_ne_zero 2 un),padicValRat.pow,padicValRat.pow]
  push_cast
  omega

#print axioms aligned_read
#print axioms aligned_cell_quotient
#print axioms diagonal_inertia
#print axioms two_model_budget
#print axioms center_digit_shift

end OMA.SemiMagicCubes.WholeSquareMatchedDirectionHeight
