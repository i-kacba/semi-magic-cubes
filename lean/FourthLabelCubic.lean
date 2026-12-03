import ExclusiveDiagonalSignatureRow
import RowDifferenceLabelHeightNorm

/-! Cubic character of the three diagonal coefficients at the fourth label. -/

namespace OMA.SemiMagicCubes.FourthLabelCubic

open RowLabelDenominators Row.Differences ExclusiveDiagonalSieve ExclusiveDiagonalSignature

def coeffProduct {r : Row} (s : r.Differences) := s.twist 0 * s.twist 1 * s.twist 2

theorem t_coprime (r : Row) (s : r.Differences) : s.t.Coprime (r.rootDen 3) := by
  by_contra h
  obtain ⟨p,hp,ht,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have marked := ((r.prime_dvd_rootDen_iff hp 3).mp hd).2.2
  apply marked.2 1 (by decide)
  change p ∣ r.c-r.b
  rw [s.c_eq,Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_left ht _

/-- At every divisor of the full fourth label denominator, the product ABC
is a unit cube. The witness is −t/(P₀P₁P₂). -/
theorem product_unit_cube (r : Row) (s : r.Differences) {m : ℕ} (hm : m ∣ (r.rootDen 3)^3) :
    ∃ u : (ZMod m)ˣ, (coeffProduct s : ZMod m) = (u : ZMod m)^3 := by
  let d := r.rootDen 0*r.rootDen 1*r.rootDen 2
  have dc : d.Coprime (r.rootDen 3) :=
    ((r.rootDen_coprime (i:=0) (j:=3) (by decide)).mul_left
      (r.rootDen_coprime (i:=1) (j:=3) (by decide))).mul_left
      (r.rootDen_coprime (i:=2) (j:=3) (by decide))
  let D := ZMod.unitOfCoprime d ((dc.pow_right 3).coprime_dvd_right hm)
  let T := ZMod.unitOfCoprime s.t (((t_coprime r s).pow_right 3).coprime_dvd_right hm)
  have e0 : s.q = s.twist 0 * r.rootDen 0^3 := s.step_eq_twist 0
  have e1 : s.t = s.twist 1 * r.rootDen 1^3 := s.step_eq_twist 1
  have e2 : s.v = s.twist 2 * r.rootDen 2^3 := s.step_eq_twist 2
  have prod : coeffProduct s*d^3 = s.q*s.t*s.v := by
    unfold coeffProduct d; rw [e0,e1,e2]; ring
  have eq := (ZMod.natCast_eq_zero_iff s.norm m).mpr (hm.trans s.fourth_cube_dvd_norm)
  change ((s.q^2+s.q*s.t+s.t^2:ℕ):ZMod m)=0 at eq
  push_cast at eq
  have h : (s.q:ZMod m)*s.t*s.v = -(s.t:ZMod m)^3 := by
    change (s.q:ZMod m)*s.t*((s.q+s.t:ℕ):ZMod m) = _
    push_cast
    linear_combination (s.t:ZMod m)*eq
  have h' : (coeffProduct s : ZMod m)*(D:ZMod m)^3 = -(T:ZMod m)^3 := by
    change (coeffProduct s : ZMod m)*(d:ZMod m)^3 = -(s.t:ZMod m)^3
    calc _ = (s.q:ZMod m)*s.t*s.v := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod m) prod
         _ = _ := h
  refine ⟨-T*D⁻¹,?_⟩
  have cancel : (D:ZMod m)*((D⁻¹ : (ZMod m)ˣ):ZMod m) = 1 := D.mul_inv
  calc (coeffProduct s : ZMod m) = (coeffProduct s : ZMod m)*((D:ZMod m)*((D⁻¹ : (ZMod m)ˣ):ZMod m))^3 := by rw [cancel]; simp
       _ = ((coeffProduct s : ZMod m)*(D:ZMod m)^3)*((D⁻¹ : (ZMod m)ˣ):ZMod m)^3 := by ring
       _ = _ := by rw [h']; change _ = (-(T:ZMod m)*_ )^3; ring

/-- Euler's necessary criterion at each prime in the fourth exclusive factor. -/
theorem prime_test (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime) (hd : p ∣ r.rootDen 3) :
    cubeEq p (coeffProduct s) 1 = true := by
  let : Fact p.Prime := ⟨hp⟩
  have split := ((r.prime_dvd_rootDen_iff hp 3).mp hd).2.1
  have exp : 3*((p-1)/3) = p-1 := by omega
  obtain ⟨u,hu⟩ := product_unit_cube r s (hd.trans (dvd_pow_self _ (by decide : 3 ≠ 0)))
  have one : (coeffProduct s : ZMod p)^((p-1)/3) = 1 := by
    rw [hu, ← pow_mul, exp]
    exact ZMod.pow_card_sub_one_eq_one u.isUnit.ne_zero
  simp only [cubeEq, beq_iff_eq, ← Nat.pow_mod]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; simpa using one)

def forbidden : List ℕ := [13,37,43,79,151,283,523,733,823,859,967]

private def smallDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

def rejects (p : ℕ) := seven.all (fun (a,b,c) => !cubeEq p (a*b*c) 1)

def eligible (p : ℕ) := 1 < p && p%3 == 1 &&
  smallDivisors.all (fun l => p == l || p%l != 0)

theorem prime_eligible {p : ℕ} (hp : p.Prime) (hs : p%3=1) : eligible p=true := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨hp.one_lt,hs⟩,List.all_eq_true.mpr fun l hl => ?_⟩
  have lo : ∀ l ∈ smallDivisors, 1<l := by decide +kernel
  by_cases h : p=l
  · simp [h]
  · have hn : p%l≠0 := by
      intro e
      rcases hp.eq_one_or_self_of_dvd l (Nat.dvd_of_mod_eq_zero e) with u|u
      · exact (lo l hl).ne' u
      · exact h u.symm
    simp [hn]

set_option maxHeartbeats 0 in
theorem table : (List.range 1001).filter (fun p => eligible p && rejects p) = forbidden := by decide +kernel

/-- Among split primes up to 1000, exactly these eleven fail the product test
for every one of the seven classes. -/
theorem table_iff {p : ℕ} (hp : p.Prime) (hs : p%3=1) (bound : p≤1000) :
    p ∈ forbidden ↔ rejects p=true := by
  rw [←table,List.mem_filter]
  simp only [prime_eligible hp hs, Bool.true_and, List.mem_range, show p<1001 by omega, true_and]

theorem excluded (r : Row) (hH : r.H=152551) (hK : r.K=8727992) {p : ℕ} (mem : p ∈ forbidden) :
    ¬p ∣ r.rootDen 3 := by
  have prime : ∀ l ∈ forbidden, l.Prime := by
    intro l hl
    simp only [forbidden,List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hp := prime p mem
  have bound : p≤1000 := by
    have all : ∀ n ∈ forbidden, n ≤ 1000 := by decide +kernel
    exact all p mem
  intro hd
  have checks := (table_iff hp (((r.prime_dvd_rootDen_iff hp 3).mp hd).2.1) bound).mp mem
  let s := r.differences
  have bad := List.all_eq_true.mp checks _ (ExclusiveDiagonalSignatureRow.row_seven r hH hK)
  have pos := prime_test r s hp hd
  change (!cubeEq p (coeffProduct s) 1)=true at bad
  simp [pos] at bad

#print axioms product_unit_cube
#print axioms prime_test
#print axioms table
#print axioms table_iff
#print axioms excluded

end OMA.SemiMagicCubes.FourthLabelCubic
