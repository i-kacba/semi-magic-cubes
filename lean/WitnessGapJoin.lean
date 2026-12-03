import WitnessTaxicabGraphCertified
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Enumeration of all positive integer representations of a consecutive cube gap. -/

namespace OMA.WitnessGapJoin

abbrev Roots := ℕ × ℕ
abbrev Roster := List (ℕ × List Roots)

def gap (b : ℕ) : ℕ := 3*b*(b+1)+1

theorem gap_eq (b : ℕ) : b^3+gap b=(b+1)^3 := by
  unfold gap
  ring

def IsRepresentation (b x y : ℕ) : Prop := 0<x ∧ x<y ∧ x^3+gap b=y^3

instance (b x y : ℕ) : Decidable (IsRepresentation b x y) := by
  unfold IsRepresentation
  infer_instance

def cofactor (x d : ℕ) : ℕ := 3*x*x+3*x*d+d*d

theorem factor (x d : ℕ) : x^3+d*cofactor x d=(x+d)^3 := by
  unfold cofactor
  ring

def lower (b d : ℕ) : ℕ :=
  (Nat.nthRoot 2 ((4*(gap b/d)-d*d)/3)-d)/2

theorem lower_eq {b x d : ℕ} (hd : 0<d) (h : gap b=d*cofactor x d) :
    lower b d=x := by
  have hdiv : gap b/d=cofactor x d := by rw [h,Nat.mul_div_cancel_left _ hd]
  have hsq : 4*cofactor x d=d*d+3*(2*x+d)^2 := by
    unfold cofactor
    ring
  have hsub : 4*cofactor x d-d*d=3*(2*x+d)^2 := by omega
  rw [lower,hdiv,hsub,Nat.mul_div_cancel_left _ (by decide : 0<3),
    Nat.nthRoot_pow (by decide : 2≠0)]
  omega

def candidate (b d : ℕ) : Option Roots :=
  if gap b % d = 0 then
    let x := lower b d
    if IsRepresentation b x (x+d) then some (x,x+d) else none
  else none

def divisors (b : ℕ) : List ℕ :=
  (List.range (Nat.nthRoot 3 (gap b))).map (·+1)

def representations (b : ℕ) : List Roots :=
  ((divisors b).filterMap (candidate b)).reverse

theorem representations_exact {b x y : ℕ} :
    (x,y) ∈ representations b ↔ IsRepresentation b x y := by
  simp only [representations,List.mem_reverse,List.mem_filterMap]
  constructor
  · rintro ⟨d,_,hd⟩
    unfold candidate at hd
    split at hd
    · dsimp only at hd
      split at hd
      · next h => cases hd; exact h
      · contradiction
    · contradiction
  · intro h
    let d := y-x
    have hxy := h.2.1
    have hd : 0<d := by dsimp [d]; exact Nat.sub_pos_of_lt hxy
    have hy : x+d=y := by dsimp [d]; omega
    have hf : gap b=d*cofactor x d := by
      have he := factor x d
      rw [hy] at he
      exact Nat.add_left_cancel (h.2.2.trans he.symm)
    have hpow : d^3≤gap b := by
      calc
        d^3 = d*(d*d) := by ring
        _ ≤ d*cofactor x d := Nat.mul_le_mul_left d (by unfold cofactor; omega)
        _ = gap b := hf.symm
    have hbound : d ≤ Nat.nthRoot 3 (gap b) := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr hpow
    have hidx : d-1 < Nat.nthRoot 3 (gap b) := by omega
    have hmem : d ∈ divisors b := by
      exact List.mem_map.mpr ⟨d-1,List.mem_range.mpr hidx,by omega⟩
    have hm : gap b % d=0 := Nat.mod_eq_zero_of_dvd ⟨cofactor x d,hf⟩
    exact ⟨d,hmem,by simp [candidate,hm,lower_eq hd hf,hy,h]⟩

def scope (start : ℕ) : List ℕ :=
  ((List.range 32).map (fun i => start+i)).filter (fun b => b != 618)

theorem mem_scope {b start : ℕ} :
    b ∈ scope start ↔ start≤b ∧ b<start+32 ∧ b≠618 := by
  simp only [scope,List.mem_filter,List.mem_map,bne_iff_ne,List.mem_range]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hne⟩
    exact ⟨by omega,by omega,hne⟩
  · rintro ⟨hl,hu,hne⟩
    exact ⟨⟨b-start,by omega,by omega⟩,hne⟩

def scan (start : ℕ) : ℕ × Roster :=
  let rows := (scope start).map fun b => (b,representations b)
  ((rows.map (fun e => e.2.length)).sum, rows.filter (fun e => 1<e.2.length))

theorem scan_roster {start b : ℕ} {R : List Roots} :
    (b,R) ∈ (scan start).2 ↔ b ∈ scope start ∧ R=representations b ∧ 1<R.length := by
  simp [scan,List.mem_map,Prod.mk.injEq,eq_comm]
  aesop

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.gap_eq
#print axioms OMA.WitnessGapJoin.lower_eq
#print axioms OMA.WitnessGapJoin.representations_exact
#print axioms OMA.WitnessGapJoin.mem_scope
#print axioms OMA.WitnessGapJoin.scan_roster
