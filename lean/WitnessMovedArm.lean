import WitnessDoubleArmControl

/-! Move the open cell along either incident axis of the R50 control. -/

namespace OMA.WitnessMovedArm

open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)
open OMA.WitnessReverseHole (Placement Row atCol)
open OMA.WitnessMixedDoubles (add signed)
open OMA.WitnessDoubleArm (numeratorPass numeratorPass_of_cube)
open OMA.WitnessDoubleArm.Control (sample P Q)

def fixed (transpose : Bool) : Row × Row :=
  if transpose then
    ((sample.a,sample.d,P.2),(sample.b,sample.e,P.1))
  else
    ((sample.a,sample.b,Q.2),(sample.d,sample.e,Q.1))

def labels : List Placement := [(0,2,1),(1,2,0)]

theorem moved_label {i k : Fin 3} (hi : i ≠ 2) (hk : k ≠ 2) (hne : i ≠ k) :
    (i,2,k) ∈ labels := by
  fin_cases i <;> fin_cases k <;> simp_all [labels]

structure Lane where
  first : Row
  second : Row
  lo : Fin 3
  hi : Fin 3
  hole : Fin 3

def lane (transpose : Bool) (c : Placement) : Lane :=
  let (a,b) := fixed transpose
  let (i,j,k) := c
  if atCol a i < atCol a j then ⟨a,b,i,j,k⟩ else ⟨a,b,j,i,k⟩

def lanes : List Lane :=
  [false,true].flatMap fun t => labels.map (lane t)

theorem lane_covered (t : Bool) {i k : Fin 3} (hi : i ≠ 2) (hk : k ≠ 2) (hne : i ≠ k) :
    lane t (i,2,k) ∈ lanes :=
  List.mem_flatMap.mpr ⟨t,by cases t <;> simp,List.mem_map.mpr ⟨_,moved_label hi hk hne,rfl⟩⟩

def marks (l : Lane) : List Point :=
  [(atCol l.first l.hi,atCol l.first l.lo),(atCol l.second l.hi,atCol l.second l.lo)]

def signedSums (p q : Point) : List Point :=
  (signed q).flatMap fun t => (add p t).toList.flatMap signed

def stage (L R prior : List Point) : List Point :=
  (L.flatMap fun p => R.flatMap (signedSums p)).eraseDups.filter
    (fun p => !(prior.contains p))

theorem stage_exact {L R prior : List Point} {w : Point} :
    w ∈ stage L R prior ↔ w ∉ prior ∧ ∃ p ∈ L, ∃ q ∈ R, w ∈ signedSums p q := by
  simp [stage,List.mem_flatMap,and_comm]

def firstStage (l : Lane) : List Point := stage (marks l) (marks l) (marks l)

def secondStage (l : Lane) : List Point :=
  stage (marks l) (firstStage l) (marks l ++ firstStage l)

def points (l : Lane) : List Point := firstStage l ++ secondStage l

def gap (l : Lane) : ℚ := (atCol l.first l.hi)^3-(atCol l.first l.lo)^3
def offset (l : Lane) : ℚ := (atCol l.first l.hole)^3-(atCol l.first l.lo)^3
def ninth (l : Lane) (p : Point) : ℚ := p.2^3+offset l

def eight (l : Lane) (p : Point) : List ℚ :=
  [l.first.1,l.first.2.1,l.first.2.2,l.second.1,l.second.2.1,l.second.2.2,p.1,p.2]

def eligible (l : Lane) (p : Point) : Bool :=
  decide (0 < p.1 ∧ 0 < p.2 ∧ 0 < ninth l p ∧ (eight l p).Nodup) &&
    !((eight l p).map (fun r => r^3)).contains (ninth l p)

def reject (l : Lane) (p : Point) : Bool :=
  !(eligible l p) || !(numeratorPass (ninth l p)) || !(cubeRat (ninth l p))

def checked (l : Lane) : Bool :=
  (points l).all (reject l)

theorem no_completion {l : Lane} (hl : checked l=true) {p : Point}
    (hp : p ∈ points l) (he : eligible l p=true) :
    ¬ ∃ z : ℚ, z^3=ninth l p := by
  have ht := List.all_eq_true.mp hl p hp
  rintro ⟨z,hz⟩
  simp [reject,he,←hz,numeratorPass_of_cube,cubeRat_of_cube] at ht

open OMA.WitnessSearch (rectGrid rectangle_completion official_of_rat_grid)

def roots (l : Lane) (p : Point) (z : ℚ) : Fin 3 → Fin 3 → ℚ :=
  rectGrid (atCol l.first l.lo) (atCol l.first l.hi)
    (atCol l.second l.lo) (atCol l.second l.hi) p.2 p.1
    (atCol l.first l.hole) (atCol l.second l.hole) z

theorem rational_witness {l : Lane} {p : Point} {z : ℚ}
    (hg : p.1^3-p.2^3=gap l) (hz : z^3=ninth l p)
    (hrect : (atCol l.first l.lo)^3 + (atCol l.second l.hi)^3 =
      (atCol l.first l.hi)^3 + (atCol l.second l.lo)^3)
    (hs : (atCol l.second l.hole)^3-(atCol l.first l.hole)^3 =
      (atCol l.second l.lo)^3-(atCol l.first l.lo)^3)
    (hpos : ∀ i j, 0 < roots l p z i j)
    (hinj : Function.Injective2 fun i j => roots l p z i j ^ 3) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  apply official_of_rat_grid _ hpos hinj
  refine (rectangle_completion hrect).mpr ⟨hg,hs,?_⟩
  unfold ninth offset at hz
  linear_combination hz

open OMA.WitnessRankTwoGap (value third_preserves)
open OMA.WitnessAnchoredOrbit (flip_preserves)

theorem signed_on {D : ℚ} {p u : Point} (hp : value (1,1) p = D) (hu : u ∈ signed p) :
    value (1,1) u = D := by
  simp [signed] at hu
  rcases hu with rfl | rfl
  · exact hp
  · rw [flip_preserves]
    exact hp

theorem sum_on {D : ℚ} {p q r : Point} (hp : value (1,1) p = D)
    (hq : value (1,1) q = D) (hr : r ∈ signedSums p q) : value (1,1) r = D := by
  obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,hr'⟩ := List.mem_flatMap.mp ht'
  have e : add p t = some u := by
    cases h : add p t <;> simp_all
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
  apply signed_on _ hr'
  rw [flip_preserves]
  exact third_preserves hp (signed_on hq ht) hv

theorem stage_on {D : ℚ} {L R old : List Point} {w : Point}
    (hL : ∀ p ∈ L, value (1,1) p = D)
    (hR : ∀ q ∈ R, value (1,1) q = D)
    (hw : w ∈ stage L R old) : value (1,1) w = D := by
  obtain ⟨_,p,hp,q,hq,hw'⟩ := stage_exact.mp hw
  exact sum_on (hL p hp) (hR q hq) hw'

theorem points_on {l : Lane} {p : Point}
    (h : ∀ t ∈ marks l, value (1,1) t = gap l) (hp : p ∈ points l) :
    p.1^3-p.2^3=gap l := by
  have first : ∀ t ∈ firstStage l, value (1,1) t = gap l :=
    fun _ e => stage_on h h e
  have second : ∀ t ∈ secondStage l, value (1,1) t = gap l :=
    fun _ e => stage_on h first e
  rcases List.mem_append.mp hp with he | he
  · simpa [value] using first p he
  · simpa [value] using second p he

end OMA.WitnessMovedArm

#print axioms OMA.WitnessMovedArm.moved_label
#print axioms OMA.WitnessMovedArm.lane_covered
#print axioms OMA.WitnessMovedArm.stage_exact
#print axioms OMA.WitnessMovedArm.no_completion
#print axioms OMA.WitnessMovedArm.rational_witness

#print axioms OMA.WitnessMovedArm.points_on
