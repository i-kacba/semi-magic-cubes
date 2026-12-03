import WitnessProductProjection

/-! Complete two-round product-curve searches at two marked crossings. -/

namespace OMA.WitnessProductProjection

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)

structure Crossing where
  total : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  p : ℚ
  d : ℚ
  r : ℚ
  e : ℚ
  h : ℚ

def rankTwo : Crossing := ⟨549215659,72,678,619,618,115,178,675,165⟩
def boyer : Crossing := ⟨241801435,165,619,51,162,72,115,618,178⟩
def A (C : Crossing) : ℚ := C.total-C.p^3
def B (C : Crossing) : ℚ := C.total-C.c^3

def seeds (C : Crossing) : List Point :=
  [(0,0),(A C,0),(B C,0),(C.e^3,C.e*C.r*C.h),(C.b^3,C.b*C.a*C.d)]

def roundOne (C : Crossing) : List Point := advance (A C) (B C) (seeds C)
def roundTwo (C : Crossing) : List Point := advance (A C) (B C) (roundOne C)

theorem roundTwo_on_curve {C : Crossing} (ht : A C*B C-3*((A C+B C)/3)^2 ≠ 0)
    (hs : (seeds C).all (fun p => decide (curve (A C) (B C) p=0)) = true) :
    ∀ p ∈ roundTwo C, curve (A C) (B C) p=0 :=
  advance_on_curve ht (advance_on_curve ht (fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hs p hp)))

def positiveFactors (C : Crossing) (x : ℚ) : Prop := 0 < x ∧ 0 < A C-x ∧ 0 < B C-x
instance (C : Crossing) (x : ℚ) : Decidable (positiveFactors C x) :=
  inferInstanceAs (Decidable (0 < x ∧ 0 < A C-x ∧ 0 < B C-x))

def check (C : Crossing) (P : Point) : Bool :=
  if positiveFactors C P.1 then
    P.1 == C.e^3 || P.1 == C.b^3 ||
      !(cubeRat P.1 || cubeRat (A C-P.1) || cubeRat (B C-P.1))
  else true

/-- Every generated positive point with even one cubic factor has a marked abscissa. -/
theorem only_marked {C : Crossing} (hc : (roundTwo C).all (check C)=true)
    {P : Point} (hp : P ∈ roundTwo C) (hpos : positiveFactors C P.1)
    (hCube : (cubeRat P.1 || cubeRat (A C-P.1) || cubeRat (B C-P.1))=true) :
    P.1=C.e^3 ∨ P.1=C.b^3 := by
  have h := List.all_eq_true.mp hc P hp
  rw [check, if_pos hpos,hCube] at h
  simpa using h

def corner (C : Crossing) (r : ℚ) : ℚ := C.total-r^3-C.a^3

def sixSums (C : Crossing) (e r h : ℚ) : Prop :=
  C.a^3+C.b^3+C.c^3=C.total ∧ r^3+C.p^3+e^3=C.total ∧
  corner C r+C.d^3+h^3=C.total ∧ C.a^3+r^3+corner C r=C.total ∧
  C.b^3+C.p^3+C.d^3=C.total ∧ C.c^3+e^3+h^3=C.total

theorem six_sums_of_lift {C : Crossing} {e r h : ℚ}
    (ha : C.a^3+C.b^3+C.c^3=C.total) (hb : C.b^3+C.p^3+C.d^3=C.total)
    (hr : r^3=A C-e^3) (hh : h^3=B C-e^3) : sixSums C e r h := by
  dsimp only [A] at hr
  dsimp only [B] at hh
  refine ⟨ha,?_,?_,?_,hb,?_⟩
  · linear_combination hr
  · unfold corner
    linear_combination hb-ha+hh-hr
  · unfold corner
    ring
  · linear_combination hh

theorem no_complete {C : Crossing} (hcheck : (roundTwo C).all (check C)=true)
    (hseed : C.r^3=A C-C.e^3) (hcorner : cubeRat (corner C C.r)=false)
    {P : Point} {e r z : ℚ} (hp : P ∈ roundTwo C) (hpos : positiveFactors C P.1) (he : e^3=P.1)
    (hr : r^3=A C-P.1) (hz : z^3=corner C r) (hne : e ≠ C.b) : False := by
  have hc : (cubeRat P.1 || cubeRat (A C-P.1) || cubeRat (B C-P.1))=true := by
    simp [← he,cubeRat_pow]
  rcases only_marked hcheck hp hpos hc with e0 | e0
  · have er : r^3=C.r^3 := by rw [hr,e0,← hseed]
    have eq : corner C r=corner C C.r := by unfold corner; rw [er]
    rw [← eq,← hz,cubeRat_pow] at hcorner
    contradiction
  · exact hne ((Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective (he.trans e0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rankTwo_checked : (roundTwo rankTwo).all (check rankTwo)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem boyer_checked : (roundTwo boyer).all (check boyer)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem search_counts : (roundOne rankTwo).length=20 ∧ (roundTwo rankTwo).length=116 ∧
    ((roundTwo rankTwo).filter (fun p => decide (positiveFactors rankTwo p.1))).length=38 ∧
    (roundOne boyer).length=20 ∧ (roundTwo boyer).length=116 ∧
    ((roundTwo boyer).filter (fun p => decide (positiveFactors boyer p.1))).length=34 := by decide +kernel

def commonNoncubeClass (C : Crossing) (P : Point) : Bool :=
    decide (positiveFactors C P.1) && !cubeRat P.1 &&
      cubeRat ((A C-P.1)/P.1) && cubeRat ((B C-P.1)/P.1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem class_counts :
    ((roundTwo rankTwo).filter (commonNoncubeClass rankTwo)).length=10 ∧
      ((roundTwo boyer).filter (commonNoncubeClass boyer)).length=6 := by decide +kernel

def classControl (C : Crossing) (P : Point) (u v : ℚ) : Prop :=
    P ∈ roundOne C ∧ positiveFactors C P.1 ∧ curve (A C) (B C) P=0 ∧
      u^3=(A C-P.1)/P.1 ∧ v^3=(B C-P.1)/P.1 ∧
      cubeRat P.1=false ∧ cubeRat (A C-P.1)=false ∧ cubeRat (B C-P.1)=false

theorem rankTwo_class_control : classControl rankTwo
    (1446184184045884515435307/5204436867169569,361535082893214684320386/5204436867169569)
    (24179558/48094279) (23914721/48094279) := by
  unfold classControl
  decide +kernel

theorem boyer_class_control : classControl boyer
    (2245976281250200286765579/10547515526646897,561120753256233086914970/10547515526646897)
    (33347290/68459813) (35112523/68459813) := by
  unfold classControl
  decide +kernel

theorem rankTwo_on_curve : ∀ p ∈ roundTwo rankTwo, curve (A rankTwo) (B rankTwo) p=0 :=
  roundTwo_on_curve (by decide +kernel) (by decide +kernel)

theorem boyer_on_curve : ∀ p ∈ roundTwo boyer, curve (A boyer) (B boyer) p=0 :=
  roundTwo_on_curve (by decide +kernel) (by decide +kernel)

theorem rankTwo_lifts : sixSums rankTwo 675 178 165 ∧ sixSums rankTwo 678 115 72 ∧
    corner rankTwo 178=543202659 ∧ cubeRat (corner rankTwo 178)=false ∧
    corner rankTwo 115=547321536 ∧ cubeRat (corner rankTwo 115)=false := by
  unfold sixSums
  decide +kernel

theorem boyer_lifts : sixSums boyer 618 115 178 ∧ sixSums boyer 619 72 165 ∧
    corner boyer 115=235788435 ∧ cubeRat (corner boyer 115)=false ∧
    corner boyer 72=236936062 ∧ cubeRat (corner boyer 72)=false := by
  unfold sixSums
  decide +kernel

theorem no_rankTwo {P : Point} {e r z : ℚ} (hp : P ∈ roundTwo rankTwo)
    (hpos : positiveFactors rankTwo P.1) (he : e^3=P.1)
    (hr : r^3=A rankTwo-P.1) (hz : z^3=corner rankTwo r) (hne : e ≠ rankTwo.b) : False :=
  no_complete rankTwo_checked (by decide +kernel) (by decide +kernel) hp hpos he hr hz hne

theorem no_boyer {P : Point} {e r z : ℚ} (hp : P ∈ roundTwo boyer)
    (hpos : positiveFactors boyer P.1) (he : e^3=P.1)
    (hr : r^3=A boyer-P.1) (hz : z^3=corner boyer r) (hne : e ≠ boyer.b) : False :=
  no_complete boyer_checked (by decide +kernel) (by decide +kernel) hp hpos he hr hz hne

end OMA.WitnessProductProjection

#print axioms OMA.WitnessProductProjection.roundTwo_on_curve
#print axioms OMA.WitnessProductProjection.only_marked
#print axioms OMA.WitnessProductProjection.six_sums_of_lift
#print axioms OMA.WitnessProductProjection.no_complete
#print axioms OMA.WitnessProductProjection.rankTwo_checked
#print axioms OMA.WitnessProductProjection.boyer_checked
#print axioms OMA.WitnessProductProjection.search_counts
#print axioms OMA.WitnessProductProjection.class_counts
#print axioms OMA.WitnessProductProjection.rankTwo_class_control
#print axioms OMA.WitnessProductProjection.boyer_class_control
#print axioms OMA.WitnessProductProjection.rankTwo_on_curve
#print axioms OMA.WitnessProductProjection.boyer_on_curve
#print axioms OMA.WitnessProductProjection.rankTwo_lifts
#print axioms OMA.WitnessProductProjection.boyer_lifts
#print axioms OMA.WitnessProductProjection.no_rankTwo
#print axioms OMA.WitnessProductProjection.no_boyer
