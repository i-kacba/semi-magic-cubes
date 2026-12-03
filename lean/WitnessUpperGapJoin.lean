import WitnessGapJoinFresh

/-! Ordered ratio joins with the upper endpoint of a positive cube difference. -/

namespace OMA.WitnessUpperGapJoin

open OMA.WitnessGapJoin
open OMA.WitnessTaxicabGraph (joined joined_swap)

def input : Roster := catalog ++ [(2241,representations 2241)]

def InScope (b : ℕ) : Prop := WitnessGapJoin.InScope b ∨ b=2241

theorem input_complete {b : ℕ} (h : InScope b) (hlen : 1<(representations b).length) :
    (b,representations b) ∈ input := by
  rcases h with h | rfl
  · exact List.mem_append.mpr (Or.inl (catalog_complete h hlen))
  · exact List.mem_append.mpr (Or.inr (by simp))

theorem primary_complete {b : ℕ} {T : List Roots} {a z : Roots} (hb : InScope b)
    (ht : List.Sublist T (representations b)) (hlen : T.length=3)
    (hm : List.Sublist [a,z] T) : (a,z) ∈ queries input := by
  have hl := ht.length_le
  exact queries_complete (input_complete hb (by omega)) ht hlen hm

theorem secondary_complete {b : ℕ} {a z : Roots} (hb : InScope b)
    (hm : List.Sublist [a,z] (representations b)) : (a,z) ∈ pairs input := by
  have hl : 2≤(representations b).length := hm.length_le
  exact pairs_complete (input_complete hb (by omega)) hm

theorem upper_order {b : ℕ} {a z : Roots} (ha : IsRepresentation b a.1 a.2)
    (hz : IsRepresentation b z.1 z.2) (hlt : a.1<z.1) : a.2<z.2 := by
  have hl : a.1^3<z.1^3 := (Nat.pow_left_strictMono (n := 3) (by decide)) hlt
  have ha' := ha.2.2
  have hz' := hz.2.2
  have hu : a.2^3<z.2^3 := by omega
  exact (Nat.pow_left_strictMono (n := 3) (by decide)).lt_iff_lt.mp hu

def endpoint (upper : Bool) (x : Roots) : ℕ := if upper then x.2 else x.1

def ratioAt (upper : Bool) (m : Mark) : ℚ := (endpoint upper m.2 : ℚ)/endpoint upper m.1

def matching (primary secondary : Bool) (m : Mark) : List Mark :=
  (pairs input).filter (fun n => decide (ratioAt secondary n=ratioAt primary m))

theorem matching_exact {primary secondary : Bool} {m n : Mark} :
    n ∈ matching primary secondary m ↔
      n ∈ pairs input ∧ ratioAt secondary n=ratioAt primary m := by
  simp [matching]

def reverseShift (m : Mark) : ℚ := ((m.1.1 : ℚ)/m.1.2)^3-1

theorem self_upper_repeats {b : ℕ} {a z x : Roots}
    (ha : IsRepresentation b a.1 a.2) (hx : IsRepresentation b x.1 x.2) :
    (x.2 : ℚ)^3 + reverseShift (a,z)*(a.2 : ℚ)^3=(x.1 : ℚ)^3 := by
  have hn : (a.2 : ℕ) ≠ 0 := by
    have h := ha.2.1
    omega
  have hpos : (a.2 : ℚ) ≠ 0 := by exact_mod_cast hn
  have ha' : (a.1 : ℚ)^3 + (gap b : ℚ)=(a.2 : ℚ)^3 := by exact_mod_cast ha.2.2
  have hx' : (x.1 : ℚ)^3 + (gap b : ℚ)=(x.2 : ℚ)^3 := by exact_mod_cast hx.2.2
  have hs : reverseShift (a,z)*(a.2 : ℚ)^3=(a.1 : ℚ)^3-(a.2 : ℚ)^3 := by
    unfold reverseShift
    rw [div_pow]
    field_simp
  rw [hs]
  linarith only [ha',hx']

end OMA.WitnessUpperGapJoin

#print axioms OMA.WitnessUpperGapJoin.input_complete
#print axioms OMA.WitnessUpperGapJoin.primary_complete
#print axioms OMA.WitnessUpperGapJoin.secondary_complete
#print axioms OMA.WitnessUpperGapJoin.upper_order
#print axioms OMA.WitnessUpperGapJoin.matching_exact
#print axioms OMA.WitnessUpperGapJoin.self_upper_repeats
