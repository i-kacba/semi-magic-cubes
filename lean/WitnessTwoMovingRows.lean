import WitnessMovingEdgeTwists

/-! Two independently generated rows on each anchor define the gap of the third column. -/

namespace OMA.WitnessTwoMovingRows

open OMA.WitnessMovingEdgeTwists (Pair Word Grid IsMixed words words_exact arm values)
open OMA.WitnessFixedDiagonalGapRatio (moduli passes passes_cube)
open OMA.WitnessMovingWeight (cubeResidue)

abbrev Rectangle := ℚ × ℚ × ℚ × ℚ

def anchors : List Rectangle := [
  (402559,554360,1105480,1133441), (144364,388745,1127455,1141886),
  (502004,825111,1021601,1145082), (660280,835361,1084639,1162520),
  (206100,536233,1143383,1179324), (180386,545310,1148265,1186489),
  (611943,839965,1096025,1188807), (699048,859561,1131095,1202904),
  (164885,465246,1181840,1204371), (6899,708350,1161150,1243101),
  (112933,820485,1124190,1253942), (2271,932155,1093295,1283979)]

def isAnchor : Rectangle → Bool
  | (a,b,d,e) => decide (0<a ∧ a<b ∧ b<d ∧ d<e ∧ a^3+e^3=b^3+d^3)

def orient (axis : Bool) : Rectangle → Pair × Pair
  | (a,b,d,e) => if axis then ((a,d),(b,e)) else ((a,b),(d,e))

def Before (x y : Word) : Prop := x.1<y.1 ∨ (x.1=y.1 ∧ x.2<y.2)
instance (x y : Word) : Decidable (Before x y) := by unfold Before; infer_instance

def pairs : List (Word × Word) :=
  words.flatMap fun x => (words.filter fun y => decide (Before x y)).map fun y => (x,y)

theorem pairs_exact (x y : Word) :
    (x,y)∈pairs ↔ IsMixed x ∧ IsMixed y ∧ Before x y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨m,n⟩
  constructor
  · intro hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hb,hord⟩ := List.mem_filter.mp hb
    exact ⟨(words_exact i j).mp ha,(words_exact m n).mp hb,of_decide_eq_true hord⟩
  · rintro ⟨ha,hb,hord⟩
    exact List.mem_flatMap.mpr ⟨(i,j),(words_exact i j).mpr ha,List.mem_map.mpr
      ⟨(m,n),List.mem_filter.mpr ⟨(words_exact m n).mpr hb,decide_eq_true hord⟩,rfl⟩⟩

def rowPair (marks : Pair × Pair) (x y : Word) : Option (Pair × Pair) := do
  let (r,s) ← arm marks.1 marks.2 x
  let (g,h) ← arm marks.1 marks.2 y
  if 0<r ∧ 0<s ∧ 0<g ∧ 0<h ∧ [r,s,g,h].Nodup then
    return ((r,s),(g,h))
  else none

def extend (marks rows : Pair × Pair) (z : Word) : List Grid :=
  let ((r,s),(g,h)) := rows
  match arm (r,g) (s,h) z with
  | none => []
  | some (v,w) => [marks.1,marks.2].map fun (k,l) => ⟨r,s,v,k,l,g,h,w⟩

def make (a : Rectangle) (axis : Bool) (x y z : Word) : List Grid :=
  let marks := orient axis a
  match rowPair marks x y with
  | none => []
  | some rs => extend marks rs z

def trials (a : Rectangle) : List Grid :=
  [false,true].flatMap fun axis =>
    pairs.flatMap fun (x,y) =>
      let marks := orient axis a
      match rowPair marks x y with
      | none => []
      | some rs => words.flatMap (extend marks rs)

theorem in_trials (a : Rectangle) (axis : Bool) (x y z : Word)
    (hx : IsMixed x) (hy : IsMixed y) (hz : IsMixed z) (hxy : Before x y)
    (G : Grid) (hg : G∈make a axis x y z) : G∈trials a := by
  unfold trials
  apply List.mem_flatMap.mpr
  refine ⟨axis,by cases axis <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(x,y),(pairs_exact x y).mpr ⟨hx,hy,hxy⟩,?_⟩
  unfold make at hg
  dsimp only
  cases h : rowPair (orient axis a) x y with
  | none => simp [h] at hg
  | some rs =>
    simp [h] at hg
    rcases z with ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨(i,j),(words_exact i j).mpr hz,hg⟩

def SixSums (G : Grid) : Prop :=
  (∀ i : Fin 3, ∑ j, values G i j=(∑ j, values G 0 j)) ∧
  (∀ j : Fin 3, ∑ i, values G i j=(∑ i, values G i 0)) ∧
  (∑ j, values G 0 j)=(∑ i, values G i 0)

instance (G : Grid) : Decidable (SixSums G) := by unfold SixSums; infer_instance

def labelsPerAnchor : ℕ := 2*pairs.length*words.length*2

def positiveTrials (a : Rectangle) : List Grid := (trials a).filter Grid.positive

def validTrial (G : Grid) : Bool := !passes G.ninth && decide (SixSums G)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem anchor_domain : anchors.Nodup ∧ anchors.all isAnchor=true ∧
    anchors.length=12 ∧ labelsPerAnchor=3168 := by decide +kernel

theorem counts : anchors.length*labelsPerAnchor=38016 ∧
    (anchors.map fun a => (positiveTrials a).length)=[109,57,45,68,43,43,63,70,41,59,54,69] := by
  decide +kernel

theorem all_valid : anchors.all (fun a => (positiveTrials a).all validTrial)=true := by
  decide +kernel

theorem no_completion (a : Rectangle) (ha : a∈anchors) (axis : Bool) (x y z : Word)
    (hx : IsMixed x) (hy : IsMixed y) (hz : IsMixed z) (hxy : Before x y)
    (G : Grid) (hg : G∈make a axis x y z) (hp : G.positive=true) :
    SixSums G ∧ ¬ ∃ root : ℚ, root^3=G.ninth := by
  have ht := in_trials a axis x y z hx hy hz hxy G hg
  have hv := List.all_eq_true.mp (List.all_eq_true.mp all_valid a ha) G
    (List.mem_filter.mpr ⟨ht,hp⟩)
  have he : passes G.ninth=false ∧ SixSums G := by simpa [validTrial] using hv
  refine ⟨he.2,?_⟩
  rintro ⟨root,hr⟩
  have hr' := passes_cube root
  rw [hr,he.1] at hr'
  cases hr'

def controls : List Grid :=
  make (402559,554360,1105480,1133441) true (-1,2) (2,-1) (1,-1)

def trace (G : Grid) (places : List ℕ) : List Bool :=
  places.map fun p => cubeResidue p G.ninth.num && cubeResidue p G.ninth.den

theorem control_verified :
    controls.length=2 ∧ controls.all (fun G => G.positive && validTrial G)=true ∧
    ¬ (controls.map fun G => (G.r,G.s,G.v,G.g,G.h,G.w)).Nodup ∧
    (moduli.take 15).getLast?=some 139 ∧ moduli.head?=some 7 ∧
    (controls.map fun G => trace G (moduli.take 15)).head?=
      some (List.replicate 14 true++[false]) ∧
    ((controls.map fun G => trace G (moduli.take 1)).getLast?)=some [false] := by
  decide +kernel

end OMA.WitnessTwoMovingRows

#print axioms OMA.WitnessTwoMovingRows.pairs_exact
#print axioms OMA.WitnessTwoMovingRows.in_trials
#print axioms OMA.WitnessTwoMovingRows.anchor_domain
#print axioms OMA.WitnessTwoMovingRows.counts
#print axioms OMA.WitnessTwoMovingRows.all_valid
#print axioms OMA.WitnessTwoMovingRows.no_completion
#print axioms OMA.WitnessTwoMovingRows.control_verified
