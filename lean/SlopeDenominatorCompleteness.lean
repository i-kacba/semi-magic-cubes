import SlopeDenominatorSieve
import SlopeScale133Height

/-! Completeness of the bounded diagonal sieve for actual rational rows. -/

namespace OMA.SemiMagicCubes.SlopeDenominatorSieve

open ThirdRowProduct RowLabelDenominators RowSlopeSquare SlopeScale133Height

private theorem cube_bits (z : ℕ) : cubeBits (z^3)=true := by
  have bit {m mask : ℕ} (hm : 0 < m) (all : ∀ x : Fin m, mask.testBit (x.val^3%m)=true) :
      mask.testBit (z^3%m)=true := by
    rw [Nat.pow_mod]; exact all ⟨z%m,Nat.mod_lt _ hm⟩
  simp only [cubeBits,Bool.and_eq_true]
  exact ⟨⟨bit (by decide) (by decide +kernel),bit (by decide) (by decide +kernel)⟩,
    bit (by decide) (by decide +kernel)⟩

private theorem mem_terms (r : Row) (i : Fin 4) {B a : ℕ} (lo : 97<r.rootDen i)
    (ha : 0<a) (le : a*r.rootDen i^3≤B) :
    (r.rootDen i,a*r.rootDen i^3) ∈ terms B a := by
  apply List.mem_map.mpr
  exact ⟨_,mem_candidates r i lo ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    ((Nat.le_div_iff_mul_le ha).mpr (by simpa only [Nat.mul_comm a] using le))),rfl⟩

private theorem excludes (r : Row) (i : Fin 4) {B a b c x : ℕ} (ha : 0<a)
    (hb : 0<b) (hc : 0<c) (hx : 0<x) (yi : 97<r.rootDen i) (zi : 97<r.rootDen 2)
    (different : r.rootDen 2 ≠ r.rootDen i)
    (eq : a*x^3+b*r.rootDen i^3=c*r.rootDen 2^3)
    (bound : c*r.rootDen 2^3≤B) (cert : check B a b c = true) : False := by
  have pos : 0<a*x^3 := by positivity
  have other : b*r.rootDen i^3<c*r.rootDen 2^3 := by omega
  have out := List.all_eq_true.mp cert _ (mem_terms r 2 zi hc bound)
  have hit := List.all_eq_true.mp out _ (mem_terms r i yi hb (other.le.trans bound))
  have diff : c*r.rootDen 2^3-b*r.rootDen i^3=a*x^3 := by omega
  simp [misses,different,other.not_ge,diff,Nat.mul_div_cancel_left _ ha,
    cube_bits,Nat.nthRoot_pow (by decide : 3≠0)] at hit

/-- Every slope other than the two marked ones exceeds a certified bound.
The numerical checks need no bound on the roots of the original row. -/
theorem den_gt_of_checks {B : ℕ}
    (cert : ∀ t ∈ ExclusiveDiagonalSignature.seven, check B (min t.1 t.2.1) (max t.1 t.2.1) t.2.2 = true)
    {q : ℚ} (row : HasRow 152551 8727992 q 1) (u : q≠1/8) (v : q≠31/182) : B<q.den := by
  obtain ⟨r,hH,hK,_,hn,lo⟩ := third_row row u v
  let s := r.differences
  have data := cert _ (ExclusiveDiagonalSignatureRow.row_seven r hH hK)
  change check B (min (s.twist 0) (s.twist 1)) (max (s.twist 0) (s.twist 1)) (s.twist 2) = true at data
  have e0 : s.q=s.twist 0*r.rootDen 0^3 := s.step_eq_twist 0
  have e1 : s.t=s.twist 1*r.rootDen 1^3 := s.step_eq_twist 1
  have e2 : s.v=s.twist 2*r.rootDen 2^3 := s.step_eq_twist 2
  have eq : s.twist 0*r.rootDen 0^3+s.twist 1*r.rootDen 1^3=s.twist 2*r.rootDen 2^3 := by
    rw [←e0,←e1,←e2]; rfl
  have dp (i : Fin 3) : 0<s.twist i := Nat.gcd_pos_of_pos_left _ (s.step_pos i)
  have ne (i : Fin 4) (hi : 2≠i) : r.rootDen 2≠r.rootDen i := by
    intro e
    have c := r.rootDen_coprime hi
    rw [←e,Nat.coprime_self] at c
    exact (lo 2).ne' c
  obtain ⟨l₀,l₁,l₂⟩ := ThirdRowOnePart.three_large r hH hK lo
  by_contra! h
  have bound : s.twist 2*r.rootDen 2^3≤B := by rw [←e2]; exact hn ▸ h
  rcases le_total (s.twist 0) (s.twist 1) with smaller|smaller
  · rw [min_eq_left smaller,max_eq_right smaller] at data
    exact excludes r 1 (dp 0) (dp 1) (dp 2) (r.rootDen_pos 0) l₁ l₂ (ne 1 (by decide)) eq bound data
  · rw [min_eq_right smaller,max_eq_left smaller] at data
    exact excludes r 0 (dp 1) (dp 0) (dp 2) (r.rootDen_pos 1) l₀ l₂ (ne 0 (by decide))
      ((Nat.add_comm _ _).trans eq) bound data

#print axioms cube_bits
#print axioms mem_terms
#print axioms excludes
#print axioms den_gt_of_checks

end OMA.SemiMagicCubes.SlopeDenominatorSieve
