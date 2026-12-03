import WitnessDiagonalRatios
import WitnessDiagonalCoverCertified

/-! Complete new ratio boxes and a simultaneous local cube control. -/

namespace OMA.WitnessDiagonalRatios

open OMA.WitnessMovingWeight (cubeResidue cubeResidue_of_cube)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessDiagonalCover (moduli)

def seeds : List Seed :=
  [fromRect 2 9 15 16,fromRect 9 16 33 34,fromRect 17 54 225 226,
   fromRect 24 55 225 226,fromRect 3 22 59 60,fromRect 23 60 95 102]

def row (n : ℕ) : List ℤ :=
  (OMA.WitnessDiagonalCover.row n).filter (fun m => decide ((-32:ℤ) ≤ m ∧ m ≤ 32))

def parameters : List (ℤ × ℤ) :=
  (1,0)::(List.range' 1 32).flatMap (fun n => (row n).map (fun m => (m,(n:ℤ))))

theorem parameter_mem {m : ℤ} {n : ℕ} (hm₀ : (-32:ℤ) ≤ m) (hm₁ : m ≤ 32)
    (hn₀ : 0<n) (hn₁ : n≤32) (hc : m.natAbs.Coprime n) :
    (m,(n:ℤ)) ∈ parameters := by
  have hr : m ∈ row n := List.mem_filter.mpr
    ⟨OMA.WitnessDiagonalCover.row_exact.mpr ⟨by omega,by omega,hc⟩,decide_eq_true ⟨hm₀,hm₁⟩⟩
  have hn : n ∈ List.range' 1 32 := List.mem_range'_1.mpr ⟨hn₀,by omega⟩
  unfold parameters
  apply List.mem_cons.mpr
  right
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨m,hr,rfl⟩⟩

def passes (g : Lift) : Bool := moduli.all (fun p => cubeResidue p g.ninth)

theorem passes_of_cube {g : Lift} (hd : g.den≠0) {z : ℚ} (hz : z^3=g.value) :
    passes g=true := by
  obtain ⟨k,hk⟩ := integer_cube_required hd hz
  apply List.all_eq_true.mpr
  intro p hp
  have hp₀ : p≠0 := by
    intro he
    subst p
    exact (by decide : 0 ∉ moduli) hp
  rw [hk]
  exact cubeResidue_of_cube hp₀ k

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem seed_checks :
    seeds.all (fun s => decide (s.OnConic ∧ 0<s.A ∧ s.A<s.B ∧ 13*s.A≠12*s.B))=true ∧
      (seeds.map (fun s => (s.A:ℚ)/s.B)).Nodup := by decide +kernel

theorem parameter_counts :
    parameters.length=1296 ∧
      seeds.map (fun s => (parameters.filter (fun p => decide (chart s p.1 p.2).Physical)).length)=
        [311,402,342,359,305,371] := by decide +kernel

def checked (s : Seed) : Bool :=
  parameters.all fun p => let g := chart s p.1 p.2; decide (g.den≠0) && !passes g

theorem all_checked : seeds.all checked=true := by decide +kernel

theorem no_cube_in_boxes {s : Seed} (hs : s ∈ seeds) {m n : ℤ} (hm : (m,n) ∈ parameters) :
    ¬ ∃ z : ℚ, z^3=(chart s m n).value := by
  rintro ⟨z,hz⟩
  have he := List.all_eq_true.mp (List.all_eq_true.mp all_checked s hs) (m,n) hm
  obtain ⟨hd,hbad⟩ := Bool.and_eq_true_iff.mp he
  change (!passes (chart s m n))=true at hbad
  rw [passes_of_cube (of_decide_eq_true hd) hz] at hbad
  cases hbad

def source : Seed := fromRect 23 60 95 102
def representative : ℤ := 12349787123131658304113491501272131759364
def modulus : ℤ := 26186797326245402054439272488156594347663
def multipliers : List ℤ := [8,16,32,64]
def offsets : List ℤ := [-2,-1,0,1,2]

def nearTangent (k i : ℤ) : ℤ × ℤ :=
  let n := 1+k*modulus
  let j := (2*(395*n-217*representative)+217*modulus)/(2*217*modulus)
  (representative+modulus*(j+i),n)

def lane : List (ℤ × ℤ) := multipliers.flatMap (fun k => offsets.map (nearTangent k))

theorem lane_exact {p : ℤ × ℤ} : p ∈ lane ↔
    ∃ k ∈ multipliers, ∃ i ∈ offsets, nearTangent k i=p := by
  simp [lane,List.mem_flatMap,List.mem_map]

def unitResidue (g : Lift) (p : ℕ) : Bool :=
  (g.den%(p:ℤ) != 0) && (g.ninth%(p:ℤ) != 0) && cubeResidue p g.ninth

def threeAdic (g : Lift) : Bool :=
  (g.ninth%27 == 0) && (((g.ninth/27)%9 == 1) || ((g.ninth/27)%9 == 8))

def localPass (g : Lift) : Bool := threeAdic g && moduli.tail.all (unitResidue g)

theorem local_primes : moduli.tail.all (fun p => decide (p.Prime ∧ p≠3))=true := by
  decide +kernel

theorem lane_checked :
    lane.length=20 ∧ lane.all (fun p =>
      let g := chart source p.1 p.2
      (decide g.Physical && localPass g) && !cubeRat (g.ninth:ℚ))=true := by
  decide +kernel

theorem no_cube_in_lane {m n : ℤ} (hm : (m,n) ∈ lane) :
    ¬ ∃ z : ℚ, z^3=(chart source m n).value := by
  rintro ⟨z,hz⟩
  have he := List.all_eq_true.mp lane_checked.2 (m,n) hm
  rcases Bool.and_eq_true_iff.mp he with ⟨hpos,hbad⟩
  have hshape : (chart source m n).Physical := of_decide_eq_true (Bool.and_eq_true_iff.mp hpos).1
  obtain ⟨k,hk⟩ := integer_cube_required hshape.1 hz
  have hc : cubeRat ((chart source m n).ninth:ℚ)=true := by
    rw [hk]
    push_cast
    exact cubeRat_of_cube (k:ℚ)
  change (!cubeRat ((chart source m n).ninth:ℚ))=true at hbad
  rw [hc] at hbad
  cases hbad

def control : Lift :=
  chart source 73283008705957766606625197913363423116520438
    46717246430021797265119662118871364316230793

def controlRoots : List ℚ := control.roots.map (fun r => (r:ℚ)/control.den)

theorem control_real :
    control.Physical ∧ controlRoots.Nodup ∧
      controlRoots.all (fun r => decide (0<r))=true ∧ 0<control.value ∧
      control.value ∉ controlRoots.map (·^3) ∧
      controlRoots[1]! - controlRoots[0]! ≠ 37 ∧ controlRoots[3]! - controlRoots[2]! ≠ 7 := by
  decide +kernel

theorem control_local :
    localPass control=true ∧ passes control=true ∧
    control.den%223≠0 ∧ cubeResidue 223 control.ninth=false := by
  decide +kernel

theorem control_no_cube : ¬ ∃ z : ℚ, z^3=control.value := by
  rintro ⟨z,hz⟩
  obtain ⟨k,hk⟩ := integer_cube_required control_real.1.1 hz
  have hc := cubeResidue_of_cube (by decide : (223:ℕ)≠0) k
  rw [←hk,control_local.2.2.2] at hc
  cases hc

def controlCells (i j : Fin 3) : ℚ := (control.vals i j:ℚ)/(control.den:ℚ)^3

theorem control_sums :
    (∀ i, ∑ j, controlCells i j=(∑ j, controlCells 0 j)) ∧
    (∀ j, ∑ i, controlCells i j=(∑ j, controlCells 0 j)) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

end OMA.WitnessDiagonalRatios

#print axioms OMA.WitnessDiagonalRatios.parameter_mem
#print axioms OMA.WitnessDiagonalRatios.passes_of_cube
#print axioms OMA.WitnessDiagonalRatios.seed_checks
#print axioms OMA.WitnessDiagonalRatios.parameter_counts
#print axioms OMA.WitnessDiagonalRatios.all_checked
#print axioms OMA.WitnessDiagonalRatios.no_cube_in_boxes
#print axioms OMA.WitnessDiagonalRatios.lane_exact
#print axioms OMA.WitnessDiagonalRatios.local_primes
#print axioms OMA.WitnessDiagonalRatios.lane_checked
#print axioms OMA.WitnessDiagonalRatios.no_cube_in_lane
#print axioms OMA.WitnessDiagonalRatios.control_real
#print axioms OMA.WitnessDiagonalRatios.control_local
#print axioms OMA.WitnessDiagonalRatios.control_no_cube
#print axioms OMA.WitnessDiagonalRatios.control_sums
