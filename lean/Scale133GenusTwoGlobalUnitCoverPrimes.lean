import Scale133GenusTwoGlobalUnitCoverValue
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Quadratic reciprocity is unnecessary: multiplicativity at each prime
and four additional nonzero square residues suffice. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitCover
open UnitLocal Polynomial
noncomputable section

theorem three_squares {k : Type} [Field k] [Fintype k] {a b c s : k}
    (hs : s≠0) (h : a*b*c=s^2) : IsSquare a ∨ IsSquare b ∨ IsSquare c := by
  classical
  by_contra! no
  have ha := (quadraticChar_neg_one_iff_not_isSquare.mpr no.1)
  have hb := (quadraticChar_neg_one_iff_not_isSquare.mpr no.2.1)
  have hc := (quadraticChar_neg_one_iff_not_isSquare.mpr no.2.2)
  have e := congrArg (quadraticChar k) h
  rw [map_mul,map_mul,ha,hb,hc,quadraticChar_sq_one' hs] at e
  norm_num at e

theorem hensel_digit {p n : ℕ} [Fact (Nat.Prime p)] (odd : p≠2) (a : ZMod p)
    (ha : a^2=(n:ZMod p)) (hn : (n:ZMod p)≠0) : ∃ w : ℚ_[p], w^2=n := by
  let red := PadicInt.toZMod (p:=p)
  let A : O p := a.val
  have ra : red A=a := (map_natCast red a.val).trans (ZMod.natCast_zmod_val _)
  let f : (O p)[X] := X^2-C (n:O p)
  have fe : aeval A f=A^2-n := by simp [f]
  have fd : aeval A f.derivative=2*A := by
    simp only [f,derivative_sub,derivative_X_pow,derivative_C,sub_zero,Nat.cast_ofNat,Nat.reduceSub,
      pow_one,map_mul,aeval_X,map_ofNat]
  have an : a≠0 := by intro e; exact hn (ha.symm.trans (by simp [e]))
  have two : (2:ZMod p)≠0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp e
    exact odd ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp d)
  have zero : red (aeval A f)=0 := by rw [fe,map_sub,map_pow,ra,map_natCast,ha,sub_self]
  have non : red (aeval A f.derivative)≠0 := by rw [fd,map_mul,map_ofNat,ra]; exact mul_ne_zero two an
  have sm (v : O p) : ‖v‖<1 ↔ red v=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]
  have un : ‖aeval A f.derivative‖=1 := le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (fun z => non ((sm _).mp z)))
  have cond : ‖aeval A f‖<‖aeval A f.derivative‖^2 := by rw [un,one_pow]; exact (sm _).mpr zero
  obtain ⟨w,hw,_⟩ := hensels_lemma cond
  have w2 : w^2=(n:O p) := sub_eq_zero.mp (by simpa [f] using hw)
  exact ⟨w,congrArg (fun z : O p => (z:ℚ_[p])) w2⟩

theorem generic_row {p : ℕ} [Fact (Nat.Prime p)] (odd : p≠2) (good : ¬p∣1105293678366) :
    ∃ i : Fin 4, ∃ w : ℚ_[p], w^2=(row i).d := by
  let d (i : Fin 4) : ZMod p := (row i).d
  have s : (1105293678366:ZMod p)≠0 := fun h => good ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h : d 0*d 1*d 2=(1105293678366:ZMod p)^2 := by
    have eq := congrArg (Nat.castRingHom (ZMod p)) product_square
    simpa only [d,map_mul,map_pow,Nat.coe_castRingHom,Nat.cast_ofNat] using eq
  have nz : d 0*d 1*d 2≠0 := h ▸ pow_ne_zero _ s
  have w (i : Fin 4) (hn : d i≠0) (root : IsSquare (d i)) : ∃ z : ℚ_[p], z^2=(row i).d := by
    obtain ⟨a,ha⟩ := root
    exact hensel_digit odd a ((pow_two a).trans ha.symm) hn
  rcases three_squares s h with ha|hb|hc
  · exact ⟨0,w 0 (left_ne_zero_of_mul (left_ne_zero_of_mul nz)) ha⟩
  · exact ⟨1,w 1 (right_ne_zero_of_mul (left_ne_zero_of_mul nz)) hb⟩
  · exact ⟨2,w 2 (right_ne_zero_of_mul nz) hc⟩

theorem extra17 : (3:ZMod 17)^2=((row 3).d:ZMod 17) ∧ ((row 3).d:ZMod 17)≠0 := by decide +kernel
#print axioms extra17

theorem extra89 : (7:ZMod 89)^2=((row 3).d:ZMod 89) ∧ ((row 3).d:ZMod 89)≠0 := by decide +kernel
#print axioms extra89

theorem extra101 : (4:ZMod 101)^2=((row 3).d:ZMod 101) ∧ ((row 3).d:ZMod 101)≠0 := by decide +kernel
#print axioms extra101

theorem extra1051 : (416:ZMod 1051)^2=((row 3).d:ZMod 1051) ∧ ((row 3).d:ZMod 1051)≠0 := by decide +kernel
#print axioms extra1051

theorem fourth_row {p : ℕ} [Fact (Nat.Prime p)] (e : p=17 ∨ p=89 ∨ p=101 ∨ p=1051) :
    ∃ w : ℚ_[p], w^2=(row 3).d := by
  rcases e with rfl|rfl|rfl|rfl
  · exact hensel_digit (by decide) (3:ZMod 17) extra17.1 extra17.2
  · exact hensel_digit (by decide) (7:ZMod 89) extra89.1 extra89.2
  · exact hensel_digit (by decide) (4:ZMod 101) extra101.1 extra101.2
  · exact hensel_digit (by decide) (416:ZMod 1051) extra1051.1 extra1051.2

theorem every_prime (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ x : ℚ, AffineAt ℚ_[p] (x:ℚ_[p]) := by
  by_cases bad : p∣P
  · refine ⟨abscissa ℚ,?_⟩
    change AffineAt ℚ_[p] (algebraMap ℚ ℚ_[p] (abscissa ℚ))
    rw [abscissa_rat]; exact local_affine bad
  have pn : p≠2 := by rintro rfl; exact bad (by decide)
  suffices ∃ i : Fin 4, ∃ z : ℚ_[p], z^2=(row i).d by
    obtain ⟨i,z,h⟩ := this
    exact ⟨(row i).x,affine_of_root _ i z h⟩
  by_cases exceptional : p∣1105293678366
  · have mem := (Nat.mem_primeFactors.mpr ⟨(Fact.out : Nat.Prime p),exceptional,by decide⟩)
    rw [support] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e|e|e|e|e|e|e
    · exact (pn e).elim
    · subst p; exact (bad (by decide)).elim
    · exact ⟨3,fourth_row (Or.inl e)⟩
    · subst p; exact (bad (by decide)).elim
    · subst p; exact (bad (by decide)).elim
    · exact ⟨3,fourth_row (Or.inr (Or.inl e))⟩
    · exact ⟨3,fourth_row (Or.inr (Or.inr (Or.inl e)))⟩
    · exact ⟨3,fourth_row (Or.inr (Or.inr (Or.inr e)))⟩
  · exact generic_row pn exceptional

#print axioms three_squares
#print axioms hensel_digit
#print axioms generic_row
#print axioms fourth_row
#print axioms every_prime

end
end OMA.SemiMagicCubes.Scale133Global.UnitCover
