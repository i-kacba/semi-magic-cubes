import WitnessForcedHoleColumns
import WitnessOffAxisBandJoin
import WitnessCrossAssembly

/-! Moving both projections of a two-gap fibre on fresh archived bands. -/

namespace OMA.WitnessMovingGapSlopes

open OMA.WitnessOffAxisBandJoin (I Triple pairLo pairHi gap span)
open OMA.WitnessCrossAssembly (Lane lanes)
open OMA.WitnessMovingEdgeTwists
  (Grid Pair Word IsMixed words words_exact coeffs coeffs_exact encode decode multiple arm)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessTwoMovingRows (SixSums)
open OMA.WitnessFixedDiagonalGapRatio (passes passes_cube)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

abbrev Roots := I → I → ℚ
abbrev Word3 := ℤ × ℤ × ℤ

def fresh : List Roots := [
  !![135,500,2400;508,633,0;760,825,2425],
  !![405,725,1500;1524,0,1899;2280,2300,2475],
  !![62,243,2763;285,334,2764;309,352,0],
  !![144,729,1740;906,1041,1818;2512,0,2764],
  !![74,333,1221;555,592,1258;3123,0,3184],
  !![1348,1566,2869;2466,2540,0;3474,3512,3981],
  !![256,729,4104;1228,1305,4140;0,2700,4455],
  !![504,805,2004;1155,1246,2115;4326,4333,0]
]

def residual (x x₀ z₀ m : ℚ) : ℚ :=
  (x-x₀)^2*m^3+3*z₀*(x-x₀)*m^2+3*z₀^2*m-(x^2+x*x₀+x₀^2)

theorem slope_identity (x x₀ z₀ m : ℚ) :
    (z₀+m*(x-x₀))^3-(x^3+z₀^3-x₀^3)=(x-x₀)*residual x x₀ z₀ m := by
  unfold residual
  ring

theorem slope_iff {x x₀ z₀ : ℚ} (h : x≠x₀) :
    (∃ z : ℚ, z^3=x^3+z₀^3-x₀^3) ↔ ∃ m : ℚ, residual x x₀ z₀ m=0 := by
  constructor
  · rintro ⟨z,e⟩
    let m := (z-z₀)/(x-x₀)
    have hm : z₀+m*(x-x₀)=z := by
      dsimp [m]
      field_simp [sub_ne_zero.mpr h]
      ring
    have H := slope_identity x x₀ z₀ m
    rw [hm,e,sub_self] at H
    exact ⟨m,(mul_eq_zero.mp H.symm).resolve_left (sub_ne_zero.mpr h)⟩
  · rintro ⟨m,e⟩
    exact ⟨_,sub_eq_zero.mp (by simpa [e] using slope_identity x x₀ z₀ m)⟩

structure Setup where
  first : Triple
  second : Triple
  thirdMark : Pair

def line (g : Roots) (tr : Bool) (r c : I) : Triple :=
  let v := if tr then fun j => g j r else g r
  (v (pairLo c),v (pairHi c),v c)

def read (g : Roots) (tr : Bool) (l : Lane) (c : I) : Option Setup :=
  let A := line g tr l.first c
  let B := line g tr l.second c
  let C := line g tr l.other c
  if C.2.2=0 ∧ [A.1,A.2.1,A.2.2,B.1,B.2.1,B.2.2,C.1,C.2.1].all
      (fun r => decide (0<r))=true ∧ gap A≠0 ∧ span A≠0 ∧
      gap A=gap B ∧ span A=span B ∧ gap A=gap C then
    some ⟨A,B,(C.1,C.2.1)⟩
  else none

def charts (g : Roots) : List Setup :=
  [false,true].flatMap fun tr => lanes.flatMap fun l => (List.finRange 3).filterMap (read g tr l)

theorem charts_exact {g : Roots} {s : Setup} :
    s∈charts g ↔ ∃ tr l, l∈lanes ∧ ∃ c, read g tr l c=some s := by
  constructor
  · intro hm
    obtain ⟨tr,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨c,_,he⟩ := List.mem_filterMap.mp hm
    exact ⟨tr,l,hl,c,he⟩
  · rintro ⟨tr,l,hl,c,he⟩
    exact List.mem_flatMap.mpr ⟨tr,by cases tr <;> simp,List.mem_flatMap.mpr
      ⟨l,hl,List.mem_filterMap.mpr ⟨c,by simp,he⟩⟩⟩

def Mixed3 (w : Word3) : Prop :=
  w.1≠0 ∧ w.2.1≠0 ∧ w.2.2≠0 ∧ w.1.natAbs+w.2.1.natAbs+w.2.2.natAbs≤4

instance (w : Word3) : Decidable (Mixed3 w) := by unfold Mixed3; infer_instance

def words3 : List Word3 :=
  (coeffs.flatMap fun i => coeffs.flatMap fun j => coeffs.map fun k => (i,j,k)).filter
    (fun w => decide (Mixed3 w))

theorem words3_exact (i j k : ℤ) : (i,j,k)∈words3 ↔ Mixed3 (i,j,k) := by
  constructor
  · intro hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro h
    obtain ⟨hi,hj,hk,hs⟩ := h
    change i≠0 at hi
    change j≠0 at hj
    change k≠0 at hk
    change i.natAbs+j.natAbs+k.natAbs≤4 at hs
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨i,(coeffs_exact i).mpr (by omega),
      List.mem_flatMap.mpr ⟨j,(coeffs_exact j).mpr (by omega),
      List.mem_map.mpr ⟨k,(coeffs_exact k).mpr (by omega),rfl⟩⟩⟩,
      decide_eq_true (show Mixed3 (i,j,k) from ⟨hi,hj,hk,hs⟩)⟩

def arm3 (a b c : Pair) (w : Word3) : Option Pair :=
  let D := a.2^3-a.1^3
  if D=0 then none else
    (mordellAdd (mordellAdd (multiple (encode D a) w.1) (multiple (encode D b) w.2.1))
      (multiple (encode D c) w.2.2)).bind fun P =>
        if P.1=0 then none else some (decode D P)

def pairFirst (t : Triple) : Pair := (t.1,t.2.1)
def pairSecond (t : Triple) : Pair := (t.1,t.2.2)
def swap (t : Triple) : Triple := (t.1,t.2.2,t.2.1)

def takeTrial (A B : Triple) (p : Pair) : Grid :=
  ⟨A.1,A.2.1,A.2.2,p.1,p.2,B.1,B.2.1,B.2.2⟩

def firstTrial (s : Setup) (w : Word3) : Option Grid :=
  (arm3 (pairFirst s.first) (pairFirst s.second) s.thirdMark w).map
    (takeTrial s.first s.second)

def secondTrial (s : Setup) (w : Word) : Option Grid :=
  (arm (pairSecond s.first) (pairSecond s.second) w).map
    (takeTrial (swap s.first) (swap s.second))

def firstTrials (s : Setup) := words3.filterMap (firstTrial s)
def secondTrials (s : Setup) := words.filterMap (secondTrial s)

theorem first_covered (s : Setup) (w : Word3) (hw : Mixed3 w)
    (G : Grid) (h : firstTrial s w=some G) : G∈firstTrials s := by
  rcases w with ⟨i,j,k⟩
  exact List.mem_filterMap.mpr ⟨(i,j,k),(words3_exact i j k).mpr hw,h⟩

theorem second_covered (s : Setup) (w : Word) (hw : IsMixed w)
    (G : Grid) (h : secondTrial s w=some G) : G∈secondTrials s := by
  rcases w with ⟨i,j⟩
  exact List.mem_filterMap.mpr ⟨(i,j),(words_exact i j).mpr hw,h⟩

def good (G : Grid) : Bool :=
  !G.positive || ((!passes G.ninth || !cubeRat G.ninth) && decide (SixSums G))

def combined (s : Setup) := firstTrials s++secondTrials s

def metrics (s : Setup) :=
  (((firstTrials s).filter Grid.positive).length,((secondTrials s).filter Grid.positive).length)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem domain :
    fresh.length=8 ∧ words3.length=32 ∧ words.length=12 ∧
    fresh.all (fun g => decide ((charts g).length=2 ∧ g∉OMA.WitnessOffAxisBandJoin.archive))=true := by
  decide +kernel

theorem counts : (fresh.flatMap charts).map metrics=[
    (8,4),(11,3),(8,3),(9,3),(8,4),(9,4),(14,3),(12,4),
    (9,3),(9,4),(10,2),(10,3),(9,2),(11,3),(9,4),(10,5)] := by
  decide +kernel

theorem all_valid : fresh.all (fun g => (charts g).all (fun s => (combined s).all good))=true := by
  decide +kernel

theorem exclusion (g : Roots) (hg : g∈fresh) (s : Setup) (hs : s∈charts g)
    (G : Grid) (hm : (∃ w, Mixed3 w ∧ firstTrial s w=some G) ∨
      (∃ w, IsMixed w ∧ secondTrial s w=some G)) (hp : G.positive=true) :
    SixSums G ∧ ¬∃ m : ℚ, residual G.k G.r G.v m=0 := by
  have ht : G∈combined s := by
    rcases hm with ⟨w,hw,h⟩ | ⟨w,hw,h⟩
    · exact List.mem_append_left _ (first_covered s w hw G h)
    · exact List.mem_append_right _ (second_covered s w hw G h)
  have he := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_valid g hg) s hs) G ht
  have hr : (passes G.ninth=false ∨ cubeRat G.ninth=false) ∧ SixSums G := by
    simpa [good,hp] using he
  refine ⟨hr.2,?_⟩
  rintro ⟨m,hm⟩
  have hz : (G.v+m*(G.k-G.r))^3=G.ninth := by
    unfold Grid.ninth
    have E := slope_identity G.k G.r G.v m
    rw [hm,mul_zero] at E
    linarith only [E]
  have h₁ := passes_cube (G.v+m*(G.k-G.r))
  have h₂ := cubeRat_of_cube (G.v+m*(G.k-G.r))
  rw [hz] at h₁ h₂
  rcases hr.1 with h|h
  · simp [h] at h₁
  · simp [h] at h₂

end OMA.WitnessMovingGapSlopes

#print axioms OMA.WitnessMovingGapSlopes.slope_identity
#print axioms OMA.WitnessMovingGapSlopes.slope_iff
#print axioms OMA.WitnessMovingGapSlopes.charts_exact
#print axioms OMA.WitnessMovingGapSlopes.words3_exact
#print axioms OMA.WitnessMovingGapSlopes.first_covered
#print axioms OMA.WitnessMovingGapSlopes.second_covered
#print axioms OMA.WitnessMovingGapSlopes.domain
#print axioms OMA.WitnessMovingGapSlopes.counts
#print axioms OMA.WitnessMovingGapSlopes.all_valid
#print axioms OMA.WitnessMovingGapSlopes.exclusion
