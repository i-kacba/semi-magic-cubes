import WitnessScoreFibres

/-! Fixed matching models from the old and moved holes in the R48 control. -/

namespace OMA.WitnessScoreFibres.Marked

open OMA.WitnessScoreFibres
open OMA.WitnessCubeClassJoin (Point cubeRat)
open OMA.WitnessReverseHole.Control (sample W)

structure Model where
  m : ℚ
  n : ℚ
  t : ℚ

def marked (a b c d f g : ℚ) : Model :=
  let r := a*f/(b*d)
  let s := a*g/(c*d)
  ⟨r/s,1/r,1-(a/b)^3⟩

def original : Model := marked sample.first.1 sample.prior.1 sample.second.1
  sample.first.2.1 sample.prior.2 sample.second.2.1

def moved : Model := marked sample.first.1 sample.second.1 W.2
  sample.first.2.2 sample.second.2.2 W.1

def models : List Model := [original,moved]

def weights (s : Model) : Point := (s.m^3-1,1-s.n^3)
def sections (s : Model) : List Point := [(s.n,1),(1,s.m)]

def firstRound (s : Model) : List Point := OMA.WitnessRankTwoGap.advance (weights s) (sections s)
def secondRound (s : Model) : List Point := OMA.WitnessRankTwoGap.advance (weights s) (firstRound s)
def fresh (s : Model) : List Point := (secondRound s).filter fun p => !(sections s).contains p

theorem fresh_scope {s : Model} {p : Point} : p ∈ fresh s ↔ p ∉ sections s ∧
    (p ∈ firstRound s ∨ ∃ u ∈ firstRound s, ∃ v ∈ firstRound s,
      OMA.WitnessRankTwoGap.third (weights s) u v=some p) := by
  simp [fresh,secondRound,OMA.WitnessRankTwoGap.mem_advance,and_comm]

theorem section_on_curve (s : Model) (p : Point) (h : p ∈ sections s) :
    OMA.WitnessRankTwoGap.value (weights s) p=(s.m*s.n)^3-1 := by
  simp [sections] at h
  rcases h with rfl | rfl <;> unfold OMA.WitnessRankTwoGap.value weights <;> ring

theorem on_curve {s : Model} {p : Point} (h : p ∈ fresh s) : scores s.m s.n p.1 p.2 := by
  have e := (List.mem_filter.mp h).1
  have ep := OMA.WitnessRankTwoGap.advance_preserves
    (OMA.WitnessRankTwoGap.advance_preserves (fun p hp => section_on_curve s p hp)) p e
  unfold scores
  unfold OMA.WitnessRankTwoGap.value weights at ep
  dsimp only at ep
  linear_combination ep

def positive (s : Model) : List Point := (fresh s).filter fun p => decide (0<p.1 ∧ 0<p.2)
def trialShapes (s : Model) : List Shape := (positive s).map fun (x,y) => fixedShape s.m s.n x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : (models.map (fun s => (fresh s).length))=[10,10] ∧
    (models.map (fun s => (positive s).length))=[3,4] ∧
    models.all (fun s => (trialShapes s).all (fun t => fails t s.t))=true := by
  decide +kernel

theorem no_marked_lift {s : Model} (hs : s ∈ models) {p : Point} (hp : p ∈ fresh s)
    (hx : 0<p.1) (hy : 0<p.2) :
    ¬ ∀ q ∈ fibre (fixedShape s.m s.n p.1 p.2) s.t, ∃ r : ℚ, 0<r ∧ r^3=q := by
  have hm : fixedShape s.m s.n p.1 p.2 ∈ trialShapes s := by
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true ⟨hx,hy⟩⟩,rfl⟩
  exact failure_sound (List.all_eq_true.mp (List.all_eq_true.mp checked.2.2 _ hs) _ hm)

end OMA.WitnessScoreFibres.Marked

#print axioms OMA.WitnessScoreFibres.Marked.fresh_scope
#print axioms OMA.WitnessScoreFibres.Marked.on_curve
#print axioms OMA.WitnessScoreFibres.Marked.checked
#print axioms OMA.WitnessScoreFibres.Marked.no_marked_lift
