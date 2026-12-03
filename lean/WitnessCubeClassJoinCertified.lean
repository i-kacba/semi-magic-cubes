import WitnessCubeClassJoinBlock0
import WitnessCubeClassJoinBlock1
import WitnessCubeClassJoinBlock2
import WitnessCubeClassJoinBlock3
import WitnessCubeClassJoinBlock4
import WitnessCubeClassJoinBlock5
import WitnessCubeClassJoinBlock6
import WitnessCubeClassJoinBlock7
import WitnessCubeClassJoinBlock8
import WitnessCubeClassJoinBlock9
import WitnessCubeClassJoinBlock10
import WitnessCubeClassJoinBlock11
import WitnessCubeClassJoinBlock12
import WitnessCubeClassJoinBlock13

/-! Completeness of the signature partition and the duplicate-excluding output. -/

namespace OMA.WitnessCubeClassJoin.Certified

open OMA.WitnessCubeClassJoin.Data
open OMA.WitnessRankTwoGap (value)
open OMA.WitnessAnchoredOrbit (flip flip_preserves)

def groups : List Group :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13

theorem all_checked : groups.all (fun g => valid g && exhausted g) = true := by
  simp [groups, List.all_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13]

def directControlMarks (g : Fin 3 → Fin 3 → ℕ) : List Mark :=
  let indices : List (Fin 3) := [0,1,2]
  let rows := indices.map (fun i => indices.map (g i))
  let cols := indices.map (fun j => indices.map (fun i => g i j))
  (rows ++ cols).flatMap fun coords =>
    let s := (coords.filter (· != 0)).insertionSort (· ≤ ·)
    rowMarks (s.map (· / s.foldl Nat.gcd 0))

theorem controlMarks_direct (g : Fin 3 → Fin 3 → ℕ) : controlMarks g = directControlMarks g := by
  have e : List.finRange 3 = [0,1,2] := by decide +kernel
  simp only [controlMarks, directControlMarks, e, List.mergeSort_eq_insertionSort (fun a b : ℕ => a ≤ b)]

def directArchive : List Mark :=
  (OMA.WitnessAnchoredOrbit.Data.rows.flatMap fun a => rowMarks [a.1.toNat,a.2.1.toNat,a.2.2.toNat]) ++
    controls.flatMap directControlMarks

theorem archive_direct : archive = directArchive := by
  have e : controlMarks = directControlMarks := funext controlMarks_direct
  simp only [archive, directArchive, e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem archive_count : archive.length = 1129 := by
  rw [archive_direct]
  decide +kernel

theorem controls_count : controls.length = 68 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem key_order : (groups.map Group.key).SortedLT := by
  rw [List.sortedLT_iff_isChain]
  decide +kernel

def sourceRefs : List (ℕ × Mark) := directArchive.zipIdx.map (fun p => (p.2,p.1))

def radixOrder : ℕ → List (ℕ × Mark) → List (ℕ × Mark)
  | 0, xs => xs
  | n+1, xs =>
    let ys := radixOrder n xs
    ys.filter (fun x => !x.1.testBit n) ++ ys.filter (fun x => x.1.testBit n)

theorem radix_perm (n : ℕ) (xs : List (ℕ × Mark)) : (radixOrder n xs).Perm xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := List.filter_append_perm (fun x : ℕ × Mark => !x.1.testBit n) (radixOrder n xs)
    simpa [radixOrder] using h.trans ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem index_cover : radixOrder 11 (groups.flatMap Group.refs) = sourceRefs := by
  decide +kernel

theorem source_group {m : Mark} (hm : m ∈ archive) :
    ∃ g ∈ groups, ∃ u ∈ g.members, u.mark = m := by
  have hm' : m ∈ sourceRefs.map Prod.snd := by
    simpa [sourceRefs, List.map_map, Function.comp_def, ← archive_direct] using hm
  obtain ⟨⟨i,w⟩,hi,e⟩ := List.mem_map.mp hm'
  change w=m at e
  subst w
  rw [← index_cover] at hi
  have hp := (radix_perm 11 (groups.flatMap Group.refs)).mem_iff.mp hi
  obtain ⟨g,hg,hgu⟩ := List.mem_flatMap.mp hp
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp hgu
  exact ⟨g,hg,u,hu,congrArg Prod.snd eu⟩

theorem unique_group {g h : Group} (hg : g ∈ groups) (hh : h ∈ groups) {u v : Member}
    (hu : u ∈ g.members) (hv : v ∈ h.members)
    (hs : SameClass u.mark.gap v.mark.gap) : g=h := by
  have v₁ := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hg)).1
  have v₂ := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hh)).1
  apply List.inj_on_of_nodup_map key_order.nodup hg hh
  exact same_key v₁ v₂ hu hv hs

theorem equivalent_sources {m n : Mark} (hm : m ∈ archive) (hn : n ∈ archive)
    (hs : SameClass m.gap n.gap) :
    ∃ g ∈ groups, ∃ u ∈ g.members, ∃ v ∈ g.members, u.mark=m ∧ v.mark=n := by
  obtain ⟨g,hg,u,hu,eu⟩ := source_group hm
  obtain ⟨h,hh,v,hv,ev⟩ := source_group hn
  have e := unique_group hg hh hu hv (by simpa only [eu, ev] using hs)
  subst h
  exact ⟨g,hg,u,hu,v,hv,eu,ev⟩

theorem normalized_on_gap {g : Group} (hg : g ∈ groups) {u : Member} (hu : u ∈ g.members) :
    value (1,1) (scaled u) = (g.gap:ℚ) := by
  have v := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hg)).1
  obtain ⟨hd, _, _, hscale⟩ := scales_of_valid v hu
  have hxy : u.mark.x^3 ≤ u.mark.y^3 := by
    exact (Nat.sub_pos_iff_lt.mp hd).le
  have hcast : (u.mark.gap:ℚ) = (u.mark.y:ℚ)^3-(u.mark.x:ℚ)^3 := by
    simp [Mark.gap, Nat.cast_sub hxy]
  rw [hcast] at hscale
  change (1:ℚ)*(u.scale*u.mark.y)^3 - 1*(u.scale*u.mark.x)^3 = g.gap
  linear_combination hscale

theorem chord_on_gap {p q r : Point} {D : ℚ}
    (hp : value (1,1) p=D) (hq : value (1,1) q=D) (b : Bool) (hc : chord p q b=some r) :
    value (1,1) r=D := by
  let q' := if b then flip q else q
  have hq' : value (1,1) q'=D := by
    cases b
    · exact hq
    · exact (flip_preserves q).trans hq
  change (OMA.WitnessRankTwoGap.secant (1,1) p q').map flip = some r at hc
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hc
  have hne : p≠q' := by
    intro e
    rw [← e] at hs
    simp [OMA.WitnessRankTwoGap.secant, OMA.WitnessRankTwoGap.direction, value] at hs
  rw [flip_preserves]
  exact OMA.WitnessRankTwoGap.third_preserves hp hq' (by
    simpa [OMA.WitnessRankTwoGap.third,hne] using hs)

theorem only_saved_lines {g : Group} (hg : g ∈ groups) {u v : Member}
    (hu : u ∈ g.members) (hv : v ∈ g.members) (order : pairLess (scaled u) (scaled v)=true)
    (b : Bool) {r q p : Point} (e : chord (scaled u) (scaled v) b=some r)
    (hq : q ∈ [r,flip r]) (hy : 0 < q.1) (hx : 0 < q.2)
    {z t : ℚ} (hp : (p,z) ∈ profiles g) (ht : 0 < t)
    (hc : t^3=q.2^3+offset p z) : (q,t) ∈ profiles g := by
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hg)).2
  exact returned_line test (chord_enumerated hu hv order b e hq) hy hx hp ht hc

end OMA.WitnessCubeClassJoin.Certified

#print axioms OMA.WitnessCubeClassJoin.Certified.all_checked
#print axioms OMA.WitnessCubeClassJoin.Certified.archive_count
#print axioms OMA.WitnessCubeClassJoin.Certified.controls_count
#print axioms OMA.WitnessCubeClassJoin.Certified.key_order
#print axioms OMA.WitnessCubeClassJoin.Certified.index_cover
#print axioms OMA.WitnessCubeClassJoin.Certified.equivalent_sources
#print axioms OMA.WitnessCubeClassJoin.Certified.normalized_on_gap
#print axioms OMA.WitnessCubeClassJoin.Certified.chord_on_gap
#print axioms OMA.WitnessCubeClassJoin.Certified.only_saved_lines
