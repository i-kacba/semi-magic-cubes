import WholeSquareJointReciprocityMatching
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity

/-- A single positive rational realizes a finitely supported family of local valuations. -/
theorem prescribed_valuations (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (m : ℕ → ℤ) :
    ∃ q : ℚ, 0<q ∧ ∀ p, p.Prime → padicValRat p q=if p∈S then m p else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert l S nl ih =>
    have prime := pr l (Finset.mem_insert_self _ _)
    obtain ⟨q,pos,hq⟩ := ih (fun p hp => pr p (Finset.mem_insert_of_mem hp))
    have lpos : (0:ℚ)<l := by exact_mod_cast prime.pos
    refine ⟨(l:ℚ)^(m l)*q,mul_pos (zpow_pos lpos _) pos,?_⟩
    intro p pp
    let _ : Fact p.Prime := ⟨pp⟩
    rw [padicValRat.mul (zpow_ne_zero _ lpos.ne') pos.ne',padicValRat.zpow,hq p pp,padicValRat.of_nat]
    by_cases pl : p=l
    · subst p
      simp [nl,padicValNat_self]
    · have h : ¬ p∣l := fun d => pl ((Nat.prime_dvd_prime_iff_eq pp prime).mp d)
      simp [pl,padicValNat.eq_zero_of_not_dvd h]

abbrev PrimePlace := {p : ℕ // p.Prime}
local instance placePrime (p : PrimePlace) : Fact p.val.Prime := ⟨p.2⟩

/-- Clear all local root denominators and remove every local common factor with one
global scalar. The input m is the minimum root valuation at each place, zero almost everywhere. -/
theorem primitive_adelic_scale (x : (p : PrimePlace) → Cell → ℚ_[p.val])
    (non : ∀ p i, x p i≠0) (m : ℕ → ℤ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (support : ∀ p : PrimePlace, p.val ∉ S → m p.val=0)
    (lower : ∀ (p : PrimePlace) i, m p.val≤(x p i).valuation)
    (attain : ∀ p : PrimePlace, ∃ i, (x p i).valuation=m p.val) :
    ∃ q : ℚ, 0<q ∧ ∀ p : PrimePlace,
      (∀ i, 0≤((q:ℚ_[p.val])*x p i).valuation) ∧
      ∃ i, ((q:ℚ_[p.val])*x p i).valuation=0 := by
  obtain ⟨q,pos,hq⟩ := prescribed_valuations S pr (fun p => -m p)
  refine ⟨q,pos,fun p => ?_⟩
  have v := hq p.val p.2
  have val : (q:ℚ_[p.val]).valuation = -m p.val := by
    rw [Padic.valuation_ratCast,v]
    split_ifs with h
    · rfl
    · simp [support p h]
  have qn : (q:ℚ_[p.val])≠0 := by exact_mod_cast pos.ne'
  have step i : ((q:ℚ_[p.val])*x p i).valuation = -m p.val + (x p i).valuation := by
    rw [Padic.valuation_mul qn (non p i),val]
  refine ⟨fun i => by rw [step]; linarith [lower p i],?_⟩
  obtain ⟨i,hi⟩ := attain p
  exact ⟨i,by rw [step,hi,neg_add_cancel]⟩

#print axioms prescribed_valuations
#print axioms primitive_adelic_scale
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
