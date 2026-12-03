import WitnessMovingGapSlopes
import Mathlib.Data.List.Sort

/-! Exact profiles of two-row bands from two moving starts. -/

namespace OMA.WitnessMovingBandCollisions

open OMA.WitnessMovingGapSlopes (Roots Setup charts arm3 pairFirst words3 Mixed3 words3_exact)
open OMA.WitnessMovingEdgeTwists (Pair Word words IsMixed words_exact arm)
open OMA.WitnessOffAxisBandJoin (Triple Band Ordered gap span)

def fresh : List Roots := [
  !![185,744,2796;3218,3231,3807;0,3672,4140],
  !![96,887,3012;1377,1490,3105;4374,0,4806],
  !![357,1134,1498;2004,2115,0;4725,4746,4774],
  !![367,1376,2486;1510,1817,2657;4780,4817,0]]

def move (s : Setup) (w : OMA.WitnessMovingGapSlopes.Word3) : Option Pair :=
  arm3 (pairFirst s.first) (pairFirst s.second) s.thirdMark w

def NewPoint (s : Setup) (p : Pair) : Prop :=
  0<p.1 ∧ p.1<p.2 ∧ p≠pairFirst s.first ∧ p≠pairFirst s.second ∧ p≠s.thirdMark
instance (s : Setup) (p : Pair) : Decidable (NewPoint s p) := by
  unfold NewPoint
  infer_instance

def points (s : Setup) : List Pair :=
  ((words3.filterMap (move s)).filter fun p => decide (NewPoint s p)).eraseDups

theorem point_exact {s : Setup} {p : Pair} :
    p∈points s ↔ NewPoint s p ∧ ∃ w, Mixed3 w ∧ move s w=some p := by
  simp only [points,List.mem_eraseDups,List.mem_filter,List.mem_filterMap,decide_eq_true_eq]
  have e (w : OMA.WitnessMovingGapSlopes.Word3) : w∈words3 ↔ Mixed3 w := by
    rcases w with ⟨i,j,k⟩
    exact words3_exact i j k
  simp only [e]
  tauto

def orderedTriple (a b c : ℚ) : Triple :=
  if c<a then (c,a,b) else if c<b then (a,c,b) else (a,b,c)

def construct (p q : Pair) (w : Word) : Option Band := do
  let (z,t) ← arm (p.1,q.1) (p.2,q.2) w
  if 0<z ∧ 0<t ∧ [p.1,p.2,q.1,q.2,z,t].Nodup then
    some (orderedTriple p.1 p.2 z,orderedTriple q.1 q.2 t)
  else none

def original (s : Setup) : Band :=
  (orderedTriple s.first.1 s.first.2.1 s.first.2.2,
   orderedTriple s.second.1 s.second.2.1 s.second.2.2)

def bands (s : Setup) : List Band := original s ::
  (points s).flatMap (fun p => (points s).flatMap fun q =>
    if p.1<q.1 then words.filterMap (construct p q) else [])

theorem bands_exact {s : Setup} {b : Band} :
    b∈bands s ↔ b=original s ∨
      ∃ p∈points s, ∃ q∈points s, p.1<q.1 ∧
        ∃ w, IsMixed w ∧ construct p q w=some b := by
  have e (w : Word) : w∈words ↔ IsMixed w := by
    rcases w with ⟨i,j⟩
    exact words_exact i j
  simp only [bands,List.mem_cons,List.mem_flatMap]
  constructor
  · rintro (he|⟨p,hp,q,hq,h⟩)
    · exact Or.inl he
    · split at h
      · rename_i hlt
        obtain ⟨w,hw,he⟩ := List.mem_filterMap.mp h
        exact Or.inr ⟨p,hp,q,hq,hlt,w,(e w).mp hw,he⟩
      · simp at h
  · rintro (he|⟨p,hp,q,hq,hlt,w,hw,he⟩)
    · exact Or.inl he
    · refine Or.inr ⟨p,hp,q,hq,?_⟩
      rw [if_pos hlt]
      exact List.mem_filterMap.mpr ⟨w,(e w).mpr hw,he⟩

def setups : List Setup := fresh.flatMap charts
def catalogue : List Band := setups.flatMap bands

theorem catalogue_exact {b : Band} :
    b∈catalogue ↔ ∃ g∈fresh, ∃ s∈charts g, b∈bands s := by
  constructor
  · intro hm
    obtain ⟨s,hs,hb⟩ := List.mem_flatMap.mp hm
    obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp hs
    exact ⟨g,hg,s,hc,hb⟩
  · rintro ⟨g,hg,s,hs,hb⟩
    exact List.mem_flatMap.mpr ⟨s,List.mem_flatMap.mpr ⟨g,hg,hs⟩,hb⟩

def shape (r : Triple) : ℚ := (span r-gap r)/gap r
def start (r : Triple) : ℚ := r.1^3/gap r

def code (r : Triple) : ℕ :=
  let q := shape r
  let p := 1000003
  q.num.natAbs%p+p*(q.den%p)

theorem compatible_code {a b : Triple} (h : shape a=shape b) : code a=code b := by
  unfold code
  rw [h]

def BandOK (b : Band) : Prop :=
  Ordered b.1 ∧ Ordered b.2 ∧ 0<gap b.1 ∧ gap b.1=gap b.2 ∧ shape b.1=shape b.2
instance (b : Band) : Decidable (BandOK b) := by unfold BandOK; infer_instance

def bandCode (b : Band) := code b.1

def radix : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k+1, l =>
    if l.length≤1 then l
    else radix k (l.filter (fun n => !(n.testBit k))) ++ radix k (l.filter (·.testBit k))

theorem radix_perm (k : ℕ) (l : List ℕ) : (radix k l).Perm l := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    unfold radix
    split
    · exact List.Perm.refl _
    · simpa only [Bool.not_not] using
        ((ih _).append (ih _)).trans (List.filter_append_perm (fun n : ℕ => !(n.testBit k)) l)

def increasing : List ℕ → Bool
  | a::b::t => decide (a < b) && increasing (b::t)
  | _ => true

theorem increasing_chain {l : List ℕ} (h : increasing l=true) : l.IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

theorem same_band {L : List Band} (h : (L.map bandCode).Nodup)
    {a b : Band} (ha : a∈L) (hb : b∈L) (e : bandCode a=bandCode b) : a=b := by
  induction L with
  | nil => simp at ha
  | cons c t ih =>
    obtain ⟨hc,ht⟩ := List.nodup_cons.mp (show (bandCode c::t.map bandCode).Nodup from h)
    rcases List.mem_cons.mp ha with he | ha
    · rcases List.mem_cons.mp hb with he' | hb
      · exact he.trans he'.symm
      · exact False.elim (hc (List.mem_map.mpr ⟨b,hb,e.symm.trans (congrArg bandCode he)⟩))
    · rcases List.mem_cons.mp hb with he | hb
      · exact False.elim (hc (List.mem_map.mpr ⟨a,ha,e.trans (congrArg bandCode he)⟩))
      · exact ih ht ha hb

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem domain :
    fresh.length=4 ∧ setups.length=8 ∧
      fresh.all (fun g => decide ((charts g).length=2 ∧
        g∉OMA.WitnessMovingGapSlopes.fresh ∧ g∉OMA.WitnessOffAxisBandJoin.archive))=true := by
  decide +kernel

theorem counts : catalogue.length=1393 ∧
    (setups.map fun s => ((points s).length,(bands s).length))=
      [(7,78),(11,220),(14,349),(11,225),(9,140),(9,147),(9,155),(7,79)] := by
  decide +kernel

theorem valid_bands : catalogue.all (fun b => decide (BandOK b))=true := by
  decide +kernel

theorem ordered_catalogue : increasing (radix 40 (catalogue.map bandCode))=true := by
  decide +kernel

theorem distinct_codes : (catalogue.map bandCode).Nodup := by
  have h := List.isChain_iff_pairwise.mp (increasing_chain ordered_catalogue)
  apply (radix_perm 40 (catalogue.map bandCode)).nodup_iff.mp
  exact h.imp (fun e => e.ne)

theorem band_code_of_row {b : Band} {r : Triple} (hb : b∈catalogue) (hr : r=b.1 ∨ r=b.2) :
    code r=bandCode b := by
  have h := of_decide_eq_true (List.all_eq_true.mp valid_bands b hb)
  rcases hr with rfl|rfl
  · rfl
  · exact (compatible_code h.2.2.2.2).symm

def HasRow (r : Triple) : Prop := ∃ b∈catalogue, r=b.1 ∨ r=b.2

theorem no_three (a b c : Triple) (ha : HasRow a) (hb : HasRow b) (hc : HasRow c)
    (h₁ : shape a=shape b) (h₂ : shape a=shape c)
    (ab : start a≠start b) (ac : start a≠start c) (bc : start b≠start c) : False := by
  obtain ⟨A,hA,hAa⟩ := ha
  obtain ⟨B,hB,hBb⟩ := hb
  obtain ⟨C,hC,hCc⟩ := hc
  have aK := band_code_of_row hA hAa
  have bK := band_code_of_row hB hBb
  have cK := band_code_of_row hC hCc
  have eqB := same_band distinct_codes hA hB (aK.symm.trans ((compatible_code h₁).trans bK))
  have eqC := same_band distinct_codes hA hC (aK.symm.trans ((compatible_code h₂).trans cK))
  rw [←eqB] at hBb
  rw [←eqC] at hCc
  rcases hAa with ea|ea <;> rcases hBb with eb|eb <;> rcases hCc with ec|ec <;>
    first
      | exact ab (congrArg start (ea.trans eb.symm))
      | exact ac (congrArg start (ea.trans ec.symm))
      | exact bc (congrArg start (eb.trans ec.symm))

end OMA.WitnessMovingBandCollisions

#print axioms OMA.WitnessMovingBandCollisions.point_exact
#print axioms OMA.WitnessMovingBandCollisions.bands_exact
#print axioms OMA.WitnessMovingBandCollisions.catalogue_exact
#print axioms OMA.WitnessMovingBandCollisions.compatible_code
#print axioms OMA.WitnessMovingBandCollisions.domain
#print axioms OMA.WitnessMovingBandCollisions.counts
#print axioms OMA.WitnessMovingBandCollisions.valid_bands
#print axioms OMA.WitnessMovingBandCollisions.ordered_catalogue
#print axioms OMA.WitnessMovingBandCollisions.distinct_codes
#print axioms OMA.WitnessMovingBandCollisions.no_three
