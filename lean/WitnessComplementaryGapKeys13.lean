import WitnessComplementaryGapKeys

/-! The two complementary difference rosters for saved seed 13. -/

namespace OMA.WitnessComplementaryGapKeys.Seed13

open OMA.WitnessComplementaryGapKeys
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)
open OMA.WitnessTransposedSecants (Rows Aligned gap offset)

def H : ℕ := 191611
def J : ℕ := 23671872
def seed : Rows := ⟨92,99,291,29,60,288⟩

theorem aligned : Aligned seed ∧ gap seed = (H:ℚ) ∧ offset seed - gap seed = (J:ℚ) := by
  decide +kernel

def at7 : Case :=
  ⟨7,[(7,4),(31,1),(883,1)],[(2,6),(3,3),(7,4),(19,1),(103,1)],[],[(15012,15024)]⟩

def at921 : Case :=
  ⟨921,[(3,3),(7,1),(31,1),(307,3),(883,1)],[(2,6),(3,6),(7,1),(19,1),(103,1),(307,3)],
    [(75232,83179)],[]⟩

def at1748987 : Case :=
  ⟨1748987,[(7,1),(31,1),(191,3),(883,1),(9157,3)],[(2,6),(3,3),(7,1),(19,1),(103,1),(191,3),(9157,3)],
    [(58120623,106895720)],[]⟩

def entries : List Case := [at7,at921,at1748987]

theorem source_keys :
    (keys seed false = [921,1748987] ∨ keys seed false = [1748987,921]) ∧
      keys seed true = [7] := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed13.source_keys

theorem scope {d : ℕ} : d ∈ allKeys seed ↔ d ∈ entries.map Case.den := by
  rw [mem_allKeys]
  obtain ⟨hl,hr⟩ := source_keys
  rcases hl with hl | hl <;>
    simp [hl,hr,entries,at7,at921,at1748987] <;> tauto

#print axioms OMA.WitnessComplementaryGapKeys.Seed13.scope

set_option maxHeartbeats 600000 in
theorem check7 : decide (Check H J at7) = true := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed13.check7

set_option maxHeartbeats 600000 in
theorem check921 : decide (Check H J at921) = true := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed13.check921

set_option maxHeartbeats 600000 in
theorem check1748987 : decide (Check H J at1748987) = true := by decide +kernel

#print axioms OMA.WitnessComplementaryGapKeys.Seed13.check1748987

theorem checked : entries.all (fun c => decide (Check H J c)) = true := by
  simp [entries,check7,check921,check1748987]

theorem no_completion {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : x.den ∈ allKeys seed) :
    ¬ ∃ S, (∀ i, ∑ j, grid seed (x^3) (y^3) (z^3) i j = S) ∧
      (∀ j, ∑ i, grid seed (x^3) (y^3) (z^3) i j = S) :=
  no_completion_on_keys (by decide) (by decide) aligned.1 aligned.2.1 aligned.2.2
    (fun _ hd => scope.mp hd) checked hx hy hz hd

def Y : ℚ := 15012/7
def Z : ℚ := 15024/7
def forced : ℚ := Y^3-H
def roots : List ℚ := [seed.a,seed.b,seed.c,seed.d,seed.e,seed.f,Y,Z]

theorem control :
    roots.Nodup ∧ roots.all (fun r => decide (0 < r)) = true ∧
    0 < forced ∧ Y.den = 7 ∧ Z.den = 7 ∧ Y^3 + (J:ℚ) = Z^3 ∧ cubeRat forced = false := by
  decide +kernel

theorem control_sums :
    ∃ S, (∀ i, ∑ j, grid seed forced (Y^3) (Z^3) i j = S) ∧
      (∀ j, ∑ i, grid seed forced (Y^3) (Z^3) i j = S) := by
  apply (six_sums_iff aligned.1).mpr
  rw [aligned.2.2,aligned.2.1]
  exact ⟨by unfold forced; ring,control.2.2.2.2.2.1⟩

theorem control_noncube : ¬ ∃ x : ℚ, x^3 = forced := by
  rintro ⟨x,hx⟩
  have h := control.2.2.2.2.2.2
  rw [← hx,cubeRat_pow] at h
  contradiction

theorem empty_complement :
    ¬ ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x.den = Y.den ∧ x^3 + (H:ℚ) = y^3 := by
  rintro ⟨x,y,hx,hy,hd,hxy⟩
  rw [control.2.2.2.1] at hd
  have hc := of_decide_eq_true check7
  have hp := pair_of_rational (G := H) (fs := at7.fs) (by decide)
    (fun q hq => prime_of_check (List.all_eq_true.mp hc.1 q (List.mem_append_left _ hq)))
    hc.2.1 hx hy hd hxy
  have hsort : (sortPairs (pairs H 7 at7.fs)).Perm (pairs H 7 at7.fs) :=
    List.mergeSort_perm _ _
  have hm := hsort.mem_iff.mpr hp
  rw [show sortPairs (pairs H 7 at7.fs) = [] from hc.2.2.2.1] at hm
  exact List.not_mem_nil hm

end OMA.WitnessComplementaryGapKeys.Seed13

#print axioms OMA.WitnessComplementaryGapKeys.Seed13.aligned
#print axioms OMA.WitnessComplementaryGapKeys.Seed13.checked
#print axioms OMA.WitnessComplementaryGapKeys.Seed13.no_completion
#print axioms OMA.WitnessComplementaryGapKeys.Seed13.control
#print axioms OMA.WitnessComplementaryGapKeys.Seed13.control_sums
#print axioms OMA.WitnessComplementaryGapKeys.Seed13.control_noncube
#print axioms OMA.WitnessComplementaryGapKeys.Seed13.empty_complement
