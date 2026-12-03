import WholeSquareJointReciprocityReduction
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity
open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalReduction

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable section
local instance : DecidableEq ℚ_[3] := Classical.decEq _

theorem three_not_square (z : ℚ_[3]) : z^2≠3 := by
  intro e
  have v := congrArg Padic.valuation e
  rw [Padic.valuation_pow,show (3:ℚ_[3]).valuation=1 from Padic.valuation_p] at v
  omega

/-- On every nonsingular short Mordell twist over Q₃, no affine 2-torsion point has a half. -/
theorem three_adic_no_half {D r : ℚ_[3]} (dn : D≠0) (hr : (curve D).toAffine.Nonsingular r 0)
    (Q : (curve D).toAffine.Point) : 2 • Q ≠ .some r 0 hr := by
  intro e
  have er := eqn_c hr.1
  have rn : r≠0 := by
    rintro rfl
    apply dn
    simpa using er.symm
  rcases Q with _|⟨x,y,h⟩
  · exact Affine.Point.some_ne_zero hr (by simpa only [← Affine.Point.zero_def,nsmul_zero] using e.symm)
  rw [two_nsmul] at e
  by_cases hy : y=(curve D).toAffine.negY x y
  · rw [Affine.Point.add_of_Y_eq rfl hy] at e
    exact Affine.Point.some_ne_zero hr e.symm
  have yn : y≠0 := by rintro rfl; apply hy; simp
  rw [Affine.Point.add_some (fun h => hy h.2)] at e
  have rcoord := (Affine.Point.some.inj e).1
  rw [addX_c,Affine.slope_of_Y_ne rfl hy] at rcoord
  simp only [curve_a₁,curve_a₂,curve_a₄,negY_c,zero_mul,add_zero,sub_zero,sub_neg_eq_add,
    ← two_mul] at rcoord
  have slope : (3*x^2)^2=(r+2*x)*(2*y)^2 := by
    have e' : (3*x^2/(2*y))^2 = r+2*x := by linear_combination rcoord
    rw [div_pow] at e'
    exact (div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) yn))).mp e'
  have eqxy := eqn_c h.1
  have sq : ((x-r)^2-3*r^2)^2=0 := by
    linear_combination slope + 4*(r+2*x)*(eqxy-er)
  have simple := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp sq)
  apply three_not_square ((x-r)/r)
  rw [div_pow,simple]
  field_simp

/-- A bound of four on the order of every prime-to-three torsion point, supplied by
the additive-reduction component table, and the explicit halving obstruction force exponent two. -/
theorem three_adic_prime_to_three {D : ℚ_[3]} (dn : D≠0) (P : (curve D).toAffine.Point)
    {m : ℕ} (hm : 0 < m) (small : m ≤ 4) (cop : ¬ (3 ∣ m)) (t : m • P=0) : 2 • P=0 := by
  have cases' : m=1 ∨ m=2 ∨ m=4 := by omega
  rcases cases' with rfl|rfl|rfl
  · rw [one_nsmul] at t; simp [t]
  · exact t
  · rcases e : 2 • P with _|⟨r,y,h⟩
    · rfl
    · exfalso
      have twice : 2 • (2 • P)=0 := by rw [← mul_nsmul]; exact t
      rw [e,two_nsmul] at twice
      have neg := eq_neg_of_add_eq_zero_left twice
      rw [Affine.Point.neg_some,Affine.Point.some.injEq,negY_c] at neg
      have yz : y=0 := by linear_combination neg.2/2
      subst y
      exact three_adic_no_half dn h P e

/-- Membership of an actual affine mark in all neutral 3-power covers over Q₃. -/
def deepThreeMark (a b : ℚ_[3]) : Prop :=
  let D := (-432)*(b^3-a^3)^2
  ∃ h : (curve D).toAffine.Nonsingular (12*gapQ a b) (36*(b+a)*gapQ a b),
    ∀ n : ℕ, ∃ Q : (curve D).toAffine.Point, 3^n • Q=.some _ _ h

/-- The neutral 3-power tower on an affine grid can meet at most three marks when its
local infinitely divisible subgroup has prime-to-three order at most four per element. -/
theorem three_adic_tower_marks (A B : Fin 3 → ℚ_[3]) (z : Cell → ℚ_[3])
    (grid : ∀ i, (z i)^3=A i.1+B i.2)
    (distinct : Function.Injective (fun c : Cell => A c.1+B c.2))
    (deep : ∀ (D : ℚ_[3]), D≠0 → ∀ P : (curve D).toAffine.Point,
      (∀ n : ℕ, ∃ Q : (curve D).toAffine.Point, 3^n • Q=P) →
      ∃ m : ℕ, 0 < m ∧ m ≤ 4 ∧ ¬ (3 ∣ m) ∧ m • P=0)
    (H V : Finset Cell)
    (hm : ∀ v ∈ H, deepThreeMark (z (v.1,v.2+1)) (z (v.1,v.2+2)))
    (vm : ∀ v ∈ V, deepThreeMark (z (v.1+1,v.2)) (z (v.1+2,v.2))) : H.card+V.card≤3 := by
  have opp {u v : Cell} (ne : u≠v) (mark : deepThreeMark (z u) (z v)) : (z u)^3+(z v)^3=0 := by
    let a := z u
    let b := z v
    have neq : b^3≠a^3 := by
      change (z v)^3≠(z u)^3
      rw [grid,grid]
      exact fun e => ne (distinct e).symm
    let D : ℚ_[3] := (-432)*(b^3-a^3)^2
    have dn : D≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr neq))
    obtain ⟨h,hh⟩ := mark
    obtain ⟨m,mp,mb,mc,t⟩ := deep D dn (.some _ _ h) hh
    have two := three_adic_prime_to_three dn _ mp mb mc t
    rw [two_nsmul] at two
    have neg := eq_neg_of_add_eq_zero_left two
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,negY_c] at neg
    have yz : 36*(b+a)*gapQ a b=0 := by linear_combination neg.2/2
    have qne : gapQ a b≠0 := fun h =>
      (sub_ne_zero.mpr neq) (by rw [← (gap_coordinates a b).2,h,mul_zero])
    have ba := (mul_eq_zero.mp ((mul_eq_zero.mp yz).resolve_right qne)).resolve_left (by norm_num)
    change a^3+b^3=0
    linear_combination (b^2-b*a+a^2)*ba
  have sib : ∀ i : Fin 3, i+1≠i ∧ i+2≠i ∧ i+1≠i+2 := by decide
  apply opposite_pairs_le_three A B (by norm_num) (by norm_num) distinct H V
  · intro v hv
    obtain ⟨e,f,g⟩ := sib v.2
    apply (horizontal_iff A B v e f g).mpr
    simpa only [grid] using opp (fun h => g (congrArg Prod.snd h)) (hm v hv)
  · intro v hv
    obtain ⟨e,f,g⟩ := sib v.1
    apply (vertical_iff A B v e f g).mpr
    simpa only [grid] using opp (fun h => g (congrArg Prod.fst h)) (vm v hv)

/-- A fixed compact integral chart turns exclusion of four persistent marks into a finite cutoff. -/
theorem compact_finite_cutoff {X : Type*} [TopologicalSpace X] (S : ℕ → Set X)
    (nested : ∀ n, S (n+1) ⊆ S n) (compact : IsCompact (S 0))
    (closed : ∀ n, IsClosed (S n)) (exclude : ∀ x, ¬ ∀ n, x ∈ S n) :
    ∃ n, S n = ∅ := by
  by_contra! h
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S nested h compact closed
  exact exclude x (Set.mem_iInter.mp hx)

#print axioms compact_finite_cutoff
#print axioms three_not_square
#print axioms three_adic_no_half
#print axioms three_adic_prime_to_three
#print axioms three_adic_tower_marks
end
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
