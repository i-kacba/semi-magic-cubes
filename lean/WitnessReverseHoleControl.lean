import WitnessReverseHole

/-! Two eight-cell arrays retaining the six roots of a single transposed strip. -/

namespace OMA.WitnessReverseHole.Control

open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)

def sample : Strip :=
  ⟨(74,333,1251069123/2131343),(555,592,1533947924/2131343),(291,394),
    2192800200616978279472660696/9681887697839410607⟩

def C : Placement := (0,2,1)
def W : Point := (3918469825181806/4542622983649,3455079310399347/4542622983649)

theorem from_R47 : sample ∈ strips := by decide +kernel
theorem reversed : W ∈ candidates (attempt sample C) := by decide +kernel

def ninthValue : ℚ := W.2^3+(attempt sample C).other

theorem exact_ninth :
    ninthValue=44668684272476273505526421014445204747500003960/93738949393574122266993814325144108449 := by
  decide +kernel

def roots (p : Point) : List ℚ :=
  [sample.first.1,sample.first.2.1,sample.first.2.2,sample.second.1,sample.second.2.1,
    sample.second.2.2,p.1,p.2]

def cubeRow (r : Row) : Row := (r.1^3,r.2.1^3,r.2.2^3)

def values (c : Row) : Fin 3 → Fin 3 → ℚ :=
  let a := cubeRow sample.first
  let b := cubeRow sample.second
  ![![b.2.2,a.2.1,c.1],![a.1,c.2.2,b.2.1],![c.2.1,b.1,a.2.2]]

def oldValues : Fin 3 → Fin 3 → ℚ := values (291^3,394^3,sample.oldMissing)
def movedValues : Fin 3 → Fin 3 → ℚ := values (W.2^3,ninthValue,W.1^3)

def EqualSums (g : Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ i, ∑ j, g i j = (∑ j, g 0 j)) ∧ (∀ j, ∑ i, g i j = (∑ j, g 0 j))

theorem both_sums : EqualSums oldValues ∧ EqualSums movedValues := by
  unfold EqualSums
  constructor <;> (constructor <;> intro i <;> fin_cases i <;> decide +kernel)

theorem both_eight :
    (roots sample.prior).Nodup ∧ (roots sample.prior).all (fun q => decide (0<q))=true ∧
    (roots W).Nodup ∧ (roots W).all (fun q => decide (0<q))=true := by decide +kernel

theorem both_noncube : ∀ n ∈ [sample.oldMissing,ninthValue], 0<n ∧ ¬ ∃ t : ℚ, t^3=n := by
  have e : [sample.oldMissing,ninthValue].all (fun n => decide (0<n) && !(cubeRat n))=true := by
    decide +kernel
  intro n hn
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp e n hn)
  refine ⟨of_decide_eq_true hp,?_⟩
  rintro ⟨t,ht⟩
  rw [←ht,cubeRat_of_cube] at hc
  exact Bool.noConfusion hc

end OMA.WitnessReverseHole.Control

#print axioms OMA.WitnessReverseHole.Control.from_R47
#print axioms OMA.WitnessReverseHole.Control.reversed
#print axioms OMA.WitnessReverseHole.Control.exact_ninth
#print axioms OMA.WitnessReverseHole.Control.both_sums
#print axioms OMA.WitnessReverseHole.Control.both_eight
#print axioms OMA.WitnessReverseHole.Control.both_noncube
