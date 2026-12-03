import WitnessCommonSumJoinData0
import WitnessCommonSumJoinData1
import WitnessCommonSumJoinData2
import WitnessCommonSumJoinData3
import WitnessCommonSumJoinData4
import WitnessCommonSumJoinData5
import WitnessCommonSumJoinData6
import WitnessCommonSumJoinData7

/-! Complete input coverage and the projective common-sum join exclusion. -/

namespace OMA.WitnessCommonSumJoin

open OMA.WitnessRationalSupport (line)
open OMA.WitnessFixedSum (powModAux powModAux_eq powMod_eq)

def groups : List Group :=
  groups0 ++ groups1 ++ groups2 ++ groups3 ++ groups4 ++ groups5 ++ groups6 ++ groups7

theorem all_checked : groups.all (classCheck primes)=true := by
  simp only [groups,List.all_append,groups0_checked,groups1_checked,groups2_checked,groups3_checked,
    groups4_checked,groups5_checked,groups6_checked,groups7_checked,Bool.and_self]

theorem all_rematched : groups.all (fun g => rematchesOK g.first)=true := by
  simp only [groups,List.all_append,groups0_rematches,groups1_rematches,groups2_rematches,groups3_rematches,
    groups4_rematches,groups5_rematches,groups6_rematches,groups7_rematches,Bool.and_self]

def indices : List ℕ := groups.flatMap fun g => (g.first :: g.copies).map Saved.index

private def lowHalf (k n : ℕ) : Bool := n / 2^k % 2 == 0

private def radixSort : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k+1, l =>
    radixSort k (l.filter (lowHalf k)) ++ radixSort k (l.filter fun n => !lowHalf k n)

private theorem radixSort_perm (k : ℕ) (l : List ℕ) : (radixSort k l).Perm l := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [radixSort]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm (lowHalf k) l)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem archive_coverage : indices.Perm (List.range 4320) := by
  have he : radixSort 13 indices = List.range 4320 := by decide +kernel
  exact he ▸ (radixSort_perm 13 indices).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem class_count : groups.length=4318 := by decide +kernel

def increasing : List ℕ → Bool
  | a::b::t => decide (a<b) && increasing (b::t)
  | _ => true

theorem increasing_chain {l : List ℕ} (h : increasing l = true) : l.IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

private def fastSignature (n : ℕ) : ℕ :=
  (primes.map (fun p => powModAux 16 n ((p-1)/3) p)).foldl (fun x y => 65536*x+y) 0

private theorem fastSignature_eq (n : ℕ) : fastSignature n = signature primes n := by
  unfold fastSignature signature
  apply congrArg (fun ds : List ℕ => ds.foldl (fun x y => 65536*x+y) 0)
  apply List.map_congr_left
  intro p hp
  have hp_bound := (primes_valid p hp).2.2
  have h16 : (p-1)/3 < 2^16 := by change (p-1)/3 < 65536; omega
  have h64 : (p-1)/3 < 18446744073709551616 := by omega
  rw [powModAux_eq 16 _ _ _ h16, powMod_eq h64]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signatures_checked : increasing (groups.map (fun g => signature primes g.rep)) = true := by
  simp only [← fastSignature_eq]
  decide +kernel

theorem distinct_signatures : (groups.map (fun g => signature primes g.rep)).Nodup := by
  have h := List.isChain_iff_pairwise.mp (increasing_chain signatures_checked)
  exact h.imp (fun hlt => ne_of_lt hlt)

private theorem unique_key {α β : Type} (f : α → β) {L : List α} (h : (L.map f).Nodup)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (he : f a=f b) : a=b := by
  induction L generalizing a b with
  | nil => simp at ha
  | cons c L ih =>
    have hn := List.nodup_cons.mp (show (f c :: L.map f).Nodup from h)
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · exact (hn.1 (List.mem_map.mpr ⟨b,hbt,he.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact (hn.1 (List.mem_map.mpr ⟨a,hat,he⟩)).elim
      · exact ih hn.2 hat hbt he

theorem archived_scale {g : Group} (hg : g ∈ groups) {r : Saved} (hr : r ∈ g.first :: g.copies) :
    0 < r.scale ∧ r.sum=g.rep*r.scale^3 := by
  have h := List.all_eq_true.mp all_checked g hg
  simp only [classCheck,Bool.and_eq_true] at h
  have hok : valid g.rep r = true := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.2
    · have hcpy := List.all_eq_true.mp h.2 r hr
      simp only [Bool.and_eq_true] at hcpy
      exact hcpy.1
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1,hok.1.1.2.1⟩

private theorem separate_by_signature (ps : List ℕ) (L : List Group)
    (hpr : ∀ p ∈ ps, primeOK p) (hcheck : L.all (classCheck ps)=true)
    (hd : (L.map (fun q => signature ps q.rep)).Nodup)
    {g h : Group} (hg : g ∈ L) (hh : h ∈ L) (hRep : CubeClass g.rep h.rep) : g=h := by
  have hu (q : Group) (hq : q ∈ L) : ∀ p ∈ ps, q.rep%p ≠ 0 := by
    have hq' := List.all_eq_true.mp hcheck q hq
    simp only [classCheck,Bool.and_eq_true] at hq'
    intro p hp
    simpa using List.all_eq_true.mp hq'.1.1 p hp
  have hkey : signature ps g.rep = signature ps h.rep := signature_eq hpr (hu g hg) (hu h hh) hRep
  exact @unique_key Group ℕ (fun q => signature ps q.rep) L hd g h hg hh hkey

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem same_class_same_group {g h : Group} (hg : g ∈ groups) (hh : h ∈ groups)
    {r t : Saved} (hr : r ∈ g.first :: g.copies) (ht : t ∈ h.first :: h.copies)
    (hclass : CubeClass r.sum t.sum) : g=h := by
  have a := archived_scale hg hr
  have b := archived_scale hh ht
  have hRep : CubeClass g.rep h.rep := reduce_class a.2 b.2 a.1 b.1 hclass
  exact @separate_by_signature primes groups primes_valid all_checked distinct_signatures g h hg hh hRep

theorem no_trade_on_archived_union {g : Group} (hg : g ∈ groups)
    {m : Fin 3 → Fin 3 → ℚ} (hinj : m.Injective2) (hr : ∀ i, line (m i) ∈ alignedUnion g)
    (hc : ∀ j, line (fun i => m i j) ∈ alignedUnion g) : False :=
  no_trade_in_class (List.all_eq_true.mp all_checked g hg) hinj hr hc

theorem no_full_rematch {g : Group} (hg : g ∈ groups) (b : Bool)
    {s : Fin 3 → Fin 3} (hs : Function.Injective s)
    (hp : ∀ i, 0 < forced g.first.sum (twoLines g.first.roots b).1 (twoLines g.first.roots b).2 s i)
    (hc : ∀ i, ∃ x : ℚ, x^3=
      (forced g.first.sum (twoLines g.first.roots b).1 (twoLines g.first.roots b).2 s i:ℚ)) : False :=
  no_three_rational_cubes (rematch_lookup (List.all_eq_true.mp all_rematched g hg) b hs) hp hc

theorem no_new_eight_rematch {g : Group} (hg : g ∈ groups) (b : Bool)
    {s : Fin 3 → Fin 3} (hs : Function.Injective s)
    (hp : ∀ i, 0 < forced g.first.sum (twoLines g.first.roots b).1 (twoLines g.first.roots b).2 s i)
    (h2 : 2 ≤ (found (forced g.first.sum (twoLines g.first.roots b).1 (twoLines g.first.roots b).2 s)).length)
    (hd : (sixRoots (twoLines g.first.roots b).1 (twoLines g.first.roots b).2 ++
      found (forced g.first.sum (twoLines g.first.roots b).1 (twoLines g.first.roots b).2 s)).Nodup) :
    s=id :=
  two_only_identity (rematch_lookup (List.all_eq_true.mp all_rematched g hg) b hs) hp h2 hd

end OMA.WitnessCommonSumJoin

#print axioms OMA.WitnessCommonSumJoin.all_checked
#print axioms OMA.WitnessCommonSumJoin.all_rematched
#print axioms OMA.WitnessCommonSumJoin.archive_coverage
#print axioms OMA.WitnessCommonSumJoin.class_count
#print axioms OMA.WitnessCommonSumJoin.increasing_chain
#print axioms OMA.WitnessCommonSumJoin.signatures_checked
#print axioms OMA.WitnessCommonSumJoin.distinct_signatures
#print axioms OMA.WitnessCommonSumJoin.archived_scale
#print axioms OMA.WitnessCommonSumJoin.same_class_same_group
#print axioms OMA.WitnessCommonSumJoin.no_trade_on_archived_union
#print axioms OMA.WitnessCommonSumJoin.no_full_rematch
#print axioms OMA.WitnessCommonSumJoin.no_new_eight_rematch
