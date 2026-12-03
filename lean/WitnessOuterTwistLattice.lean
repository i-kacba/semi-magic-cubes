import WitnessBandCosetJoin

/-! Exact outer-gap lifts on the two fertile R88 bands. -/

namespace OMA.WitnessOuterTwistLattice

open WeierstrassCurve
open OMA.WitnessMovingEdgeTwists (Pair Word encode decode)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessBandCosetJoin
  (affineCoords affineCoords_add affineCoords_injective affineCoords_nsmul affineCoords_zsmul
    signedCalc outside_marks)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int equation_c)

def D : ℤ := 12523828672
def coefficient : ℤ := -432*D^2
abbrev E := (curve (coefficient:ℚ)).toAffine

def rows : Fin 2 → Fin 2 → Fin 3 → ℚ :=
  ![![![708,253183112764028394320472/137354842051680797173,2344],
    ![2732940484320/1926731177,283166235905124645927564/137354842051680797173,4791275441276/1926731177]],
   ![![95824024977/2413271525,400367739431750855481627/1560799693504721267500,5604273024977/2413271525],
    ![708,1122231002369171378481627/1560799693504721267500,2344]]]

def donors : Fin 2 → Fin 4 → Pair :=
  ![![(99712775684108978277440/68273648130470467087,170735373864172323304356/68273648130470467087),
    (2354,2946),
    (3812,4080),
    (55743215206157448304936/7284059260988485841,56257673618272474495932/7284059260988485841)],
   ![(99712775684108978277440/68273648130470467087,170735373864172323304356/68273648130470467087),
    (2354,2946),
    (3812,4080),
    (55743215206157448304936/7284059260988485841,56257673618272474495932/7284059260988485841)]]

def J (k : Fin 2) : ℚ := (rows k 0 1)^3-(rows k 0 0)^3

def outer (k : Fin 2) (i : Fin 2) : Pair := (rows k i 0,rows k i 2)

def marks (k : Fin 2) : Fin 6 → Pair :=
  ![outer k 0,outer k 1,donors k 0,donors k 1,donors k 2,donors k 3]

def marked (k : Fin 2) (i : Fin 6) : Pair := encode D (marks k i)

def common : Fin 3 → Pair := ![(708,2344),(2354,2946),(3812,4080)]
def commonMark (i : Fin 3) : Pair := encode D (common i)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem band_checked (k : Fin 2) :
    0 < J k ∧ J k < (D:ℚ) ∧ ∀ i : Fin 2,
      (rows k i 2)^3-(rows k i 0)^3=(D:ℚ) ∧
      (rows k i 1)^3-(rows k i 0)^3=J k := by
  fin_cases k <;> decide +kernel

theorem smooth : (curve (coefficient:ℚ)).Δ ≠ 0 := by decide +kernel

def asPoint (p : Pair) (h : p.2^2=p.1^3+(coefficient:ℚ)) : E.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (equation_c h))

theorem mark_equation (k : Fin 2) (i : Fin 6) :
    (marked k i).2^2=(marked k i).1^3+(coefficient:ℚ) := by
  fin_cases k <;> fin_cases i <;> decide +kernel

theorem common_equation (i : Fin 3) :
    (commonMark i).2^2=(commonMark i).1^3+(coefficient:ℚ) := by
  fin_cases i <;> decide +kernel

def generator (k : Fin 2) (i : Fin 6) : E.Point :=
  asPoint (marked k i) (mark_equation k i)

def commonPoint (i : Fin 3) : E.Point := asPoint (commonMark i) (common_equation i)

theorem coords_common (i : Fin 3) : affineCoords (commonPoint i)=some (commonMark i) := rfl
theorem coords_mark (k : Fin 2) (i : Fin 6) : affineCoords (generator k i)=some (marked k i) := rfl

theorem common_relation : commonPoint 0=commonPoint 1+commonPoint 2 := by
  apply affineCoords_injective
  rw [coords_common,affineCoords_add,coords_common,coords_common]
  decide +kernel

theorem halved_marks :
    (2:ℕ) • commonPoint 2=generator 0 1 ∧ (2:ℕ) • commonPoint 1=generator 1 0 := by
  constructor
  · apply affineCoords_injective
    rw [affineCoords_nsmul (coords_common 2),coords_mark]
    decide +kernel
  · apply affineCoords_injective
    rw [affineCoords_nsmul (coords_common 1),coords_mark]
    decide +kernel

instance : Fact (Nat.Prime 47) := ⟨by decide⟩

theorem good47 : Good 47 (coefficient:ℚ) (coefficient:ZMod 47) := by
  refine ⟨by simp [Intg],by simp,?_,?_,?_⟩ <;> decide +kernel

def mark47 (k : Fin 2) (i : Fin 6) : Option (ℕ × ℕ) :=
  some (((marked k i).1 : ZMod 47).val,((marked k i).2 : ZMod 47).val)

theorem reduces47 (k : Fin 2) (i : Fin 6) :
    coords (redHom good47 (generator k i))=mark47 k i := by
  have intX : Intg 47 (marked k i).1 := by fin_cases k <;> fin_cases i <;> decide +kernel
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP good47 (generator k i))=_
  unfold generator asPoint
  rw [redP_some_int good47 _ intX]
  rfl

def donorIndex (i : Fin 4) : Fin 6 := ⟨i.val+2,by omega⟩

def donorWords : Fin 4 → Word := ![(2,-1),(1,0),(0,1),(-1,2)]

theorem donors_in_common_subgroup (k : Fin 2) (i : Fin 4) :
    generator k (donorIndex i) =
      (donorWords i).1 • commonPoint 1+(donorWords i).2 • commonPoint 2 := by
  apply affineCoords_injective
  rw [coords_mark,affineCoords_add,affineCoords_zsmul (coords_common 1),
    affineCoords_zsmul (coords_common 2)]
  fin_cases k <;> fin_cases i <;> decide +kernel

open OMA.SemiMagicCubes.ExclusiveDiagonalMW (addN mulN)

theorem orders47 (k : Fin 2) :
    mulN 47 (mark47 k 0) 24=none ∧ mulN 47 (mark47 k 1) 24=none := by
  fin_cases k <;> decide +kernel

theorem excluded47 (k : Fin 2) (i : Fin 4) (m n : Fin 24) :
    mark47 k (donorIndex i) ≠ addN 47 (mulN 47 (mark47 k 0) m.val)
      (mulN 47 (mark47 k 1) n.val) := by
  revert m n
  fin_cases k <;> fin_cases i <;> decide +kernel

theorem donor_outside (k : Fin 2) (i : Fin 4) (m n : ℤ) :
    generator k (donorIndex i) ≠ m • generator k 0+n • generator k 1 :=
  outside_marks (by decide) good47 (reduces47 k 0) (reduces47 k 1) (reduces47 k (donorIndex i))
    (m := 24) (n := 24) (by decide) (by decide) (orders47 k).1 (orders47 k).2
    (excluded47 k i) m n

def forced (k : Fin 2) (p : Pair) : ℚ := p.1^3+J k

def values (k : Fin 2) (p : Pair) : Fin 3 → Fin 3 → ℚ :=
  ![![ (rows k 0 0)^3, (rows k 0 1)^3, (rows k 0 2)^3],
    ![ (rows k 1 0)^3, (rows k 1 1)^3, (rows k 1 2)^3],
    ![p.1^3,forced k p,p.2^3]]

def eligible (k : Fin 2) (p : Pair) : Bool :=
  let v := (List.finRange 3).flatMap (fun i => (List.finRange 3).map (values k p i))
  v.all (fun a => decide (0 < a)) && decide v.Nodup

def sixEqual (k : Fin 2) (p : Pair) : Bool :=
  let g := fun i j =>
    let (a,b) := OMA.SemiMagicCubes.cell (i,j)
    values k p a b
  let total := ∑ j : Fin 3, g 0 j
  (List.finRange 3).all fun i => decide ((∑ j : Fin 3, g i j)=total ∧ (∑ j : Fin 3, g j i)=total)

def rejects (k : Fin 2) (p : Pair) : Bool :=
  sixEqual k p && !cubeRat (forced k p)

theorem donor_check (k : Fin 2) :
    (List.finRange 4).all (fun i => eligible k (donors k i) && rejects k (donors k i))=true := by
  fin_cases k <;> decide +kernel

def moves (k : Fin 2) (a : Bool) (w : Word) : Option Pair := do
  let h := if k=0 then commonMark 2 else commonMark 1
  let r := if a then commonMark 0 else if k=0 then commonMark 1 else commonMark 2
  let p ← mordellAdd (some r) (mordellAdd (signedCalc (commonMark 0) w.1) (signedCalc h w.2))
  if p.1=0 then none else some (decode D p)

def testedWords (all : Bool) : List Word :=
  OMA.WitnessBandCosetJoin.words.filter (fun w => all || decide (w.2%2=1))

theorem tested_exact (a : Bool) (n j : ℤ) :
    (n,j)∈testedWords a ↔ n.natAbs+j.natAbs≤3 ∧ (a=true ∨ j%2=1) := by
  simp [testedWords,OMA.WitnessBandCosetJoin.words_exact]

def eligibleWord (k : Fin 2) (a : Bool) (w : Word) : Bool :=
  ((moves k a w).map (eligible k)).getD false

theorem lattice_checked (k : Fin 2) (a : Bool) :
    (testedWords a).length=(if a then 25 else 12) ∧
    ((testedWords a).filter (eligibleWord k a)).length=
      (![![2,5],![1,4]] : Fin 2 → Fin 2 → ℕ) k (if a then 1 else 0) ∧
    (testedWords a).all (fun w => ((moves k a w).map (fun p =>
      !eligible k p || rejects k p)).getD true)=true := by
  fin_cases k <;> cases a <;> decide +kernel

theorem no_completion (k : Fin 2) (a : Bool) (n j : ℤ)
    (h : n.natAbs+j.natAbs≤3 ∧ (a=true ∨ j%2=1)) {p : Pair}
    (hm : moves k a (n,j)=some p) (hp : eligible k p=true) :
    ¬ ∃ z : ℚ, z^3=forced k p := by
  rintro ⟨z,hz⟩
  have hcheck := List.all_eq_true.mp (lattice_checked k a).2.2 (n,j) ((tested_exact a n j).mpr h)
  have hc := cubeRat_of_cube z
  rw [hz] at hc
  simp [hm,hp,rejects,hc] at hcheck

theorem cross_control :
    moves 1 false (1,-1)=some (outer 0 1) ∧
      eligible 1 (outer 0 1)=true ∧ rejects 1 (outer 0 1)=true := by decide +kernel

end OMA.WitnessOuterTwistLattice

#print axioms OMA.WitnessOuterTwistLattice.common_relation
#print axioms OMA.WitnessOuterTwistLattice.halved_marks
#print axioms OMA.WitnessOuterTwistLattice.donors_in_common_subgroup
#print axioms OMA.WitnessOuterTwistLattice.donor_outside
#print axioms OMA.WitnessOuterTwistLattice.donor_check
#print axioms OMA.WitnessOuterTwistLattice.tested_exact
#print axioms OMA.WitnessOuterTwistLattice.lattice_checked
#print axioms OMA.WitnessOuterTwistLattice.no_completion
#print axioms OMA.WitnessOuterTwistLattice.cross_control
