import WitnessGapJoinCertificate

/-! Quantified coverage and the exclusion of independent joins in R32. -/

namespace OMA.WitnessGapJoin

open OMA.WitnessTaxicabGraph (joined joined_swap)

def InScope (b : ℕ) : Prop := 1≤b ∧ b≤2048 ∧ b≠618

theorem catalog_complete {b : ℕ} (h : InScope b) (hlen : 1<(representations b).length) :
    (b,representations b) ∈ catalog := by
  obtain ⟨hlo,hhi,hne⟩ := h
  let k := (b-1)/32
  have hk : k<64 := by dsimp [k]; omega
  have hl : 1+32*k≤b := by dsimp [k]; omega
  have hu : b<1+32*k+32 := by dsimp [k]; omega
  have hscan : scan (1+32*k) ∈ allScans :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
  rw [scans_exact] at hscan
  exact List.mem_flatMap.mpr ⟨scan (1+32*k),hscan,
    scan_roster.mpr ⟨mem_scope.mpr ⟨hl,hu,hne⟩,rfl,hlen⟩⟩

theorem primary_mark {b : ℕ} {T : List Roots} {a z : Roots} (hb : InScope b)
    (ht : List.Sublist T (representations b)) (htl : T.length=3) (ha : List.Sublist [a,z] T) :
    (a,z) ∈ queries catalog := by
  have hlen := ht.length_le
  exact queries_complete (catalog_complete hb (by omega)) ht htl ha

theorem matched_pair_is_self {b c : ℕ} {T : List Roots} {a z x y : Roots}
    (hb : InScope b) (hc : InScope c) (ht : List.Sublist T (representations b)) (htl : T.length=3)
    (ha : List.Sublist [a,z] T) (hx : List.Sublist [x,y] (representations c)) (hr : ratio (x,y)=ratio (a,z)) :
    (x,y)=(a,z) := by
  have hlen : 2≤(representations c).length := hx.length_le
  exact only_self joins_checked (primary_mark hb ht htl ha)
    (pairs_complete (catalog_complete hc (by omega)) hx) hr

theorem no_taxicab_pair {b : ℕ} {T : List Roots} {a z : Roots}
    (hb : InScope b) (ht : List.Sublist T (representations b)) (htl : T.length=3)
    (ha : List.Sublist [a,z] T) (v : ℚ) : ¬ joined v (ratio (a,z)) := by
  intro hj
  exact no_checkpoint_match joins_checked (primary_mark hb ht htl ha) v (joined_swap hj)

theorem self_shift_repeats {b : ℕ} {a z x : Roots}
    (ha : IsRepresentation b a.1 a.2) (hx : IsRepresentation b x.1 x.2) :
    (x.1 : ℚ)^3 + shift (a,z)*(a.1 : ℚ)^3=(x.2 : ℚ)^3 := by
  have hpos : (a.1 : ℚ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have hg : (a.1 : ℚ)^3 + (gap b : ℚ)=(a.2 : ℚ)^3 := by exact_mod_cast ha.2.2
  have he : shift (a,z)*(a.1 : ℚ)^3=(gap b : ℚ) := by
    calc
      shift (a,z)*(a.1 : ℚ)^3 = (a.2 : ℚ)^3-(a.1 : ℚ)^3 := by
        unfold shift
        rw [div_pow]
        field_simp
        <;> ring
      _ = (gap b : ℚ) := by linarith only [hg]
  rw [he]
  exact_mod_cast hx.2.2

theorem triple_indices : (catalog.filter (fun row => 2<row.2.length)).map Prod.fst =
    [33,225,456] := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.catalog_complete
#print axioms OMA.WitnessGapJoin.primary_mark
#print axioms OMA.WitnessGapJoin.matched_pair_is_self
#print axioms OMA.WitnessGapJoin.no_taxicab_pair
#print axioms OMA.WitnessGapJoin.self_shift_repeats
#print axioms OMA.WitnessGapJoin.triple_indices
