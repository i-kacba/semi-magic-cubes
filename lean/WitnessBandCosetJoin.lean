import WitnessBandCosetArithmetic
import AdditiveGrid

/-! R82: a bounded completion search in a certified new coset. -/

namespace OMA.WitnessBandCosetJoin

open WeierstrassCurve
open OMA.WitnessDriftMordellSearch (Word Pt radius)
open OMA.WitnessMovingEdgeTwists (encode decode)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int equation_c)

def band : Fin 2 → Fin 3 → ℚ := ![![1385534256689463440207661, 5032825602707615283244869, 698107699337221943631183265080913281795688099946154357604560801616565728562830266325879393078584312945537024123442095161872013/82560588750529452172260193326254651168988490512226264764138424798583833280114828691454633994149372686],
  ![10875257822670671054156222, 11216240389882991725473476, 1020432905735691771886036342727683982213282694685892004829687909077214241441717567531858301258426433253696660467177986318375749/82560588750529452172260193326254651168988490512226264764138424798583833280114828691454633994149372686]]

def D : ℤ := 124818301091488233417148773814589777710989031346232022458196809583571341128
def H : ℚ := (band 0 2)^3-(band 0 0)^3

def mark : Fin 3 → Pt := ![(410666292050693898949033634640075827493838687913892, (-7907412133516834083369459507645025295162996607647544396125575772284768640280:ℚ)),
  (4392657446810783212363419266709997055991808586442384, (-291121152403742860110625330662587356564127768449647505939161269796272196960096:ℚ)),
  (953910143199707825983742680904682935316879121146864, (-29347486365831340246413057097842242215750524889465995642426357282385337642784:ℚ))]

def coefficient : ℤ := -432*D^2
abbrev E := (curve (coefficient:ℚ)).toAffine

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem band_verified :
    0 < (D:ℚ) ∧ (D:ℚ) < H ∧
    ∀ k : Fin 2, (band k 1)^3-(band k 0)^3=(D:ℚ) ∧
      (band k 2)^3-(band k 0)^3=H ∧
      mark (Fin.castLE (by decide : 2 ≤ 3) k) = encode D (band k 0,band k 1) := by
  decide +kernel

theorem smooth : (curve (coefficient:ℚ)).Δ ≠ 0 := by decide +kernel

theorem on_curve (i : Fin 3) : (mark i).2^2=(mark i).1^3+(coefficient:ℚ) := by
  fin_cases i <;> decide +kernel

noncomputable def generator (i : Fin 3) : E.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (equation_c (on_curve i)))

theorem generator_coords (i : Fin 3) : affineCoords (generator i)=some (mark i) := rfl

theorem half_relation :
    (2:ℕ) • generator 2 = generator 0 + generator 1 := by
  apply affineCoords_injective
  rw [affineCoords_nsmul (generator_coords 2),affineCoords_add,generator_coords,generator_coords]
  decide +kernel

instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem good : Good 23 (coefficient:ℚ) (coefficient:ZMod 23) := by
  refine ⟨by simp [Intg], by simp, ?_, ?_, ?_⟩ <;> decide +kernel

def reduced : Fin 3 → Option (ℕ × ℕ) := ![some (5,12),some (19,22),some (8,5)]

theorem reduction (i : Fin 3) : coords (redHom good (generator i))=reduced i := by
  have intX : Intg 23 (mark i).1 := by fin_cases i <;> simp [mark,Intg]
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP good (generator i))=_
  unfold generator
  rw [redP_some_int good _ intX]
  change some (((mark i).1 : ZMod 23).val, ((mark i).2 : ZMod 23).val)=reduced i
  fin_cases i <;> decide +kernel

theorem new_class (n j : ℤ) : generator 2 ≠ n • generator 0 + j • generator 1 :=
  outside_marks (by decide) good (reduction 0) (reduction 1) (reduction 2)
    (m := 4) (n := 6) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n j

def coefficients : List ℤ := (List.range 7).map (fun n : ℕ => (n:ℤ)-3)

theorem coefficients_exact (n : ℤ) : n∈coefficients ↔ n.natAbs≤3 := by
  unfold coefficients
  rw [List.mem_map]
  constructor
  · rintro ⟨k,h,rfl⟩
    have := List.mem_range.mp h
    omega
  · intro hn
    exact ⟨(n+3).toNat,List.mem_range.mpr (by omega),by omega⟩

def words : List Word := (coefficients.flatMap fun n => coefficients.map (n,·)).filter
  (fun w => decide (radius w ≤ 3))

theorem words_exact (n j : ℤ) : (n,j)∈words ↔ n.natAbs+j.natAbs≤3 := by
  simp only [words,List.mem_filter,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    radius,coefficients_exact]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    exact ⟨⟨n,by omega,j,by omega,rfl,rfl⟩,decide_eq_true h⟩

noncomputable def groupWord (n j : ℤ) : E.Point := generator 2+(n • generator 0+j • generator 1)

def wordCoords (w : Word) : Option Pt :=
  mordellAdd (some (mark 2)) (mordellAdd (signedCalc (mark 0) w.1) (signedCalc (mark 1) w.2))

theorem calc_group (n j : ℤ) : affineCoords (groupWord n j)=wordCoords (n,j) := by
  unfold groupWord wordCoords
  rw [affineCoords_add,generator_coords,affineCoords_add,
    affineCoords_zsmul (generator_coords 0),affineCoords_zsmul (generator_coords 1)]

def pair (w : Word) : Option Pt := do
  let p ← wordCoords w
  if p.1=0 then none else some (decode D p)

def forced (r : Pt) : ℚ := r.1^3+H

def entries (r : Pt) : List ℚ :=
  [ (band 0 0)^3, (band 0 1)^3, (band 0 2)^3,
    (band 1 0)^3, (band 1 1)^3, (band 1 2)^3,
    r.1^3, r.2^3, forced r ]

def eligible (r : Pt) : Bool := (entries r).all (fun v => decide (0<v)) && decide (entries r).Nodup

def accepts (w : Word) : Bool :=
  ((pair w).map (fun r => eligible r && cubeRat (forced r))).getD false

def squareValues (r : Pt) (i j : Fin 3) : ℚ :=
  let g : Fin 3 → Fin 3 → ℚ :=
    ![![(band 0 0)^3,(band 0 1)^3,(band 0 2)^3],
      ![(band 1 0)^3,(band 1 1)^3,(band 1 2)^3],
      ![r.1^3,r.2^3,forced r]]
  let (a,s) := OMA.SemiMagicCubes.cell (i,j)
  g a s

def sixEqual (r : Pt) : Bool :=
  let total := ∑ j : Fin 3, squareValues r 0 j
  (List.finRange 3).all fun i =>
    decide ((∑ j : Fin 3, squareValues r i j)=total ∧
      (∑ j : Fin 3, squareValues r j i)=total)

theorem search_checked :
    words.length=25 ∧
    (words.filter (fun w => ((pair w).map eligible).getD false)).length=7 ∧
    words.all (fun w => !accepts w)=true := by
  decide +kernel

theorem all_six_sums : words.all (fun w => ((pair w).map sixEqual).getD false)=true := by
  decide +kernel

theorem no_completion (n j : ℤ) (h : n.natAbs+j.natAbs≤3) {x y : ℚ}
    (hp : affineCoords (groupWord n j)=some (x,y)) (hx : x≠0)
    (he : eligible (decode D (x,y))=true) :
    ¬ ∃ z : ℚ, z^3=(decode D (x,y)).1^3+H := by
  rintro ⟨z,hz⟩
  have hpair : pair (n,j)=some (decode D (x,y)) := by
    unfold pair
    rw [← calc_group,hp]
    simp [hx]
  have claim := List.all_eq_true.mp search_checked.2.2 (n,j) ((words_exact n j).mpr h)
  have hc := cubeRat_of_cube z
  rw [hz,← show forced (decode D (x,y))=(decode D (x,y)).1^3+H from rfl] at hc
  simp [accepts,hpair,he,hc] at claim

def control : Pt := (4342482308862921490034664,5912671727410995033105138)

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem control_verified :
    pair (0,0)=some control ∧ eligible control=true ∧
    (forced control).den % 7 ≠ 0 ∧ ((forced control : ℚ) : ZMod 7) = 3 ∧
    ∀ a : ZMod 7, a^3 ≠ 3 := by
  decide +kernel

end OMA.WitnessBandCosetJoin

#print axioms OMA.WitnessBandCosetJoin.band_verified
#print axioms OMA.WitnessBandCosetJoin.half_relation
#print axioms OMA.WitnessBandCosetJoin.new_class
#print axioms OMA.WitnessBandCosetJoin.words_exact
#print axioms OMA.WitnessBandCosetJoin.search_checked
#print axioms OMA.WitnessBandCosetJoin.all_six_sums
#print axioms OMA.WitnessBandCosetJoin.no_completion
#print axioms OMA.WitnessBandCosetJoin.control_verified

