import WitnessIndependentAxes
import WitnessCubeClassJoin

/-! Scale-normalized rectangles and an independent two-axis cross. -/

namespace OMA.WitnessCrossAssembly

open OMA.WitnessIndependentAxes (Key Code Mask MaskOK FourCubes encode compatible all_cubes_pass)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

abbrev Grid := Fin 3 → Fin 3 → ℕ

structure Lane where
  first : Fin 3
  second : Fin 3
  other : Fin 3
  deriving DecidableEq

def lanes : List Lane := [⟨0,1,2⟩,⟨0,2,1⟩,⟨1,2,0⟩]

theorem lanes_cover : ∀ i j k : Fin 3, i<j → k≠i → k≠j → (⟨i,j,k⟩ : Lane) ∈ lanes := by
  decide +kernel

structure Mark where
  key : ℚ × ℚ × ℚ
  row : Option Key
  col : Option Key

def divRoot (a x : ℕ) : ℚ := (x:ℚ)/a

def arm (a x y : ℕ) : Option Key :=
  if x=0 ∨ y=0 then none else some (divRoot a x,divRoot a y)

def readMark (g : Grid) (r c : Lane) : Option Mark :=
  let a := g r.first c.first
  let b := g r.first c.second
  let d := g r.second c.first
  let e := g r.second c.second
  if a=0 ∨ b=0 ∨ d=0 ∨ e=0 then none else
    let row := arm a (g r.other c.first) (g r.other c.second)
    let col := arm a (g r.first c.other) (g r.second c.other)
    if b<d then some ⟨(divRoot a b,divRoot a d,divRoot a e),row,col⟩
    else some ⟨(divRoot a d,divRoot a b,divRoot a e),col,row⟩

def marks (g : Grid) : List Mark :=
  lanes.flatMap fun r => lanes.filterMap (readMark g r)

theorem marks_cover {g : Grid} {r c : Lane} {m : Mark} (hr : r ∈ lanes) (hc : c ∈ lanes)
    (hm : readMark g r c=some m) : m ∈ marks g := by
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_filterMap.mpr ⟨c,hc,hm⟩⟩

def fingerprint (k : ℚ × ℚ × ℚ) : ℕ :=
  let p := 1000003
  let digit (x : ℚ) := x.num.natAbs%p+p*(x.den%p)
  digit k.1+p^2*digit k.2.1+p^4*digit k.2.2

def bandFingerprint : List ℚ → ℕ
  | [] => 0
  | x :: xs =>
    let p := 1000003
    x.num.natAbs%p+p*(x.den%p)+p^2*bandFingerprint xs

theorem aligned_has_same_code {g h : Grid} {r c r' c' : Lane} {m n : Mark}
    (_hm : readMark g r c=some m) (_hn : readMark h r' c'=some n) (eq : m.key=n.key) :
    fingerprint m.key=fingerprint n.key := congrArg fingerprint eq

def forced (r c : Key) : ℚ := r.1^3+c.1^3-1

theorem forced_by_pivot {z r c : ℚ} (h : z^3+1=r^3+c^3) :
    z^3=forced (r,0) (c,0) := by
  unfold forced
  linear_combination h

def values (k : ℚ × ℚ × ℚ) (r c : Key) : List ℚ :=
  [1,k.1^3,k.2.1^3,k.2.2^3,r.1^3,r.2^3,c.1^3,c.2^3,forced r c]

def ruled (k : ℚ × ℚ × ℚ) (r c : Key) : Bool :=
  !(decide ((values k r c).Nodup) &&
      (values k r c).all (fun v => decide (0<v)) && cubeRat (forced r c))

theorem ruled_sound {k : ℚ × ℚ × ℚ} {r c : Key} (test : ruled k r c=true)
    (distinct : (values k r c).Nodup) (pos : ∀ v ∈ values k r c, 0<v) :
    ¬ ∃ x : ℚ, x^3=forced r c := by
  have hp : (values k r c).all (fun v => decide (0<v)) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (pos x hx))
  rintro ⟨x,hx⟩
  unfold ruled at test
  rw [←hx,cubeRat_of_cube,decide_eq_true distinct,hp] at test
  cases test

def lineKey (g : Grid) (i : Fin 3) : Option Key :=
  if g i 0=0 ∨ g i 1=0 ∨ g i 2=0 then none else
    some (divRoot (g i 0) (g i 1),divRoot (g i 0) (g i 2))

def axisKeys (g : Grid) : List Key :=
  (List.finRange 3).filterMap (lineKey g) ++
  (List.finRange 3).filterMap (lineKey fun i j => g j i)

theorem axes_cover {g : Grid} {i : Fin 3} {k : Key} :
    lineKey g i=some k ∨ lineKey (fun i j => g j i) i=some k → k ∈ axisKeys g := by
  intro h
  simp only [axisKeys,List.mem_append,List.mem_filterMap,List.mem_finRange,true_and]
  exact h.imp (fun e => ⟨i,e⟩) (fun e => ⟨i,e⟩)

def exactCubes (a b : Key) : Bool :=
  cubeRat (forced a b) && cubeRat (forced a (b.2,0)) &&
  cubeRat (forced (a.2,0) b) && cubeRat (forced (a.2,0) (b.2,0))

theorem exactCubes_of_four {a b : Key} (h : FourCubes a b) : exactCubes a b=true := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩ := h
  unfold OMA.WitnessIndependentAxes.force at hx hy hz hw
  unfold exactCubes forced
  simp [←hx,←hy,←hz,←hw,cubeRat_of_cube]

structure Record where
  site : ℕ
  shape : ℕ
  row : ℕ
  col : ℕ
  deriving DecidableEq

def admissible (a b : Record) : Prop :=
  a.site≠b.site ∧ a.shape=b.shape ∧ 0<a.row ∧ 0<b.col

instance (a b : Record) : Decidable (admissible a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def replay (a b c : Record) : Prop := a.shape=c.shape ∧ a.row=c.row ∧ b.col=c.col

instance (a b c : Record) : Decidable (replay a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def pairing (L : List Record) (a b : Record) : Bool :=
  !decide (admissible a b) || L.any (fun c => decide (replay a b c))

theorem resolve_pairing {L : List Record} {a b : Record}
    (h : pairing L a b=true) (hp : admissible a b) :
    ∃ c ∈ L, replay a b c := by
  simpa [pairing,hp,List.any_eq_true] using h

def shapeOf (shapes : List (ℚ × ℚ × ℚ)) (r : Record) : Option (ℚ × ℚ × ℚ) :=
  shapes[r.shape]?

def armOf (arms : List Key) (n : ℕ) : Option Key :=
  if n=0 then none else arms[n-1]?

theorem replay_coordinates {a b c : Record} (h : replay a b c)
    (shapes : List (ℚ × ℚ × ℚ)) (arms : List Key) :
    shapeOf shapes a=shapeOf shapes c ∧
      armOf arms a.row=armOf arms c.row ∧ armOf arms b.col=armOf arms c.col := by
  exact ⟨congrArg (fun i => shapes[i]?) h.1,
    congrArg (armOf arms) h.2.1,congrArg (armOf arms) h.2.2⟩

theorem same_shape_id {shapes : List (ℚ × ℚ × ℚ)} (hd : shapes.Nodup)
    {a b : Record} {k : ℚ × ℚ × ℚ}
    (ha : shapeOf shapes a=some k) (hb : shapeOf shapes b=some k) : a.shape=b.shape := by
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp hb
  exact (hd.getElem_inj_iff (hi:=hi) (hj:=hj)).mp (ei.trans ej.symm)

end OMA.WitnessCrossAssembly

#print axioms OMA.WitnessCrossAssembly.lanes_cover
#print axioms OMA.WitnessCrossAssembly.marks_cover
#print axioms OMA.WitnessCrossAssembly.aligned_has_same_code
#print axioms OMA.WitnessCrossAssembly.forced_by_pivot
#print axioms OMA.WitnessCrossAssembly.ruled_sound
#print axioms OMA.WitnessCrossAssembly.axes_cover
#print axioms OMA.WitnessCrossAssembly.exactCubes_of_four
#print axioms OMA.WitnessCrossAssembly.resolve_pairing
#print axioms OMA.WitnessCrossAssembly.replay_coordinates
#print axioms OMA.WitnessCrossAssembly.same_shape_id
