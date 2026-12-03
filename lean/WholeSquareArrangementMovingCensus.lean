import WholeSquareArrangementMovingCensusData

/-! Kernel replay of the finite rational direction census. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell Box boxes bit)
open WholeSquareArrangementCubicStationary (pack localPatterns)
open WholeSquareArrangementMovingCubics (sumPair diffPair)

abbrev Profile := Cell → Ray
abbrev State := Ray × Ray × Ray × Ray × Ray × Ray × Ray × Ray × Ray

def blankState : State := (.blank,.blank,.blank,.blank,.blank,.blank,.blank,.blank,.blank)

def view (p : State) (i : Cell) : Ray :=
  let ⟨α0,α1,α2,α3,α4,α5,α6,α7,α8⟩ := p
  match i.val with
  | 0 => α0
  | 1 => α1
  | 2 => α2
  | 3 => α3
  | 4 => α4
  | 5 => α5
  | 6 => α6
  | 7 => α7
  | _ => α8

def setState (p : State) (i : Cell) (v : Ray) : State :=
  let ⟨α0,α1,α2,α3,α4,α5,α6,α7,α8⟩ := p
  match i.val with
  | 0 => (v,α1,α2,α3,α4,α5,α6,α7,α8)
  | 1 => (α0,v,α2,α3,α4,α5,α6,α7,α8)
  | 2 => (α0,α1,v,α3,α4,α5,α6,α7,α8)
  | 3 => (α0,α1,α2,v,α4,α5,α6,α7,α8)
  | 4 => (α0,α1,α2,α3,v,α5,α6,α7,α8)
  | 5 => (α0,α1,α2,α3,α4,v,α6,α7,α8)
  | 6 => (α0,α1,α2,α3,α4,α5,v,α7,α8)
  | 7 => (α0,α1,α2,α3,α4,α5,α6,v,α8)
  | _ => (α0,α1,α2,α3,α4,α5,α6,α7,v)

private theorem view_set (p : State) (i j : Cell) (v : Ray) :
    view (setState p i v) j = if j=i then v else view p j := by
  rcases p with ⟨α0,α1,α2,α3,α4,α5,α6,α7,α8⟩
  fin_cases i <;> fin_cases j <;> rfl


def minor (u v w : Vec) : ℤ :=
  u.1*(v.2.1*w.2.2.1-v.2.2.1*w.2.1) -
  u.2.1*(v.1*w.2.2.1-v.2.2.1*w.1) + u.2.2.1*(v.1*w.2.1-v.2.1*w.1)

def omit0 (v : Vec) : Vec := (v.2.1,v.2.2.1,v.2.2.2,0)
def omit1 (v : Vec) : Vec := (v.1,v.2.2.1,v.2.2.2,0)
def omit2 (v : Vec) : Vec := (v.1,v.2.1,v.2.2.2,0)

def cross (u v w : Vec) : Vec :=
  (minor (omit0 u) (omit0 v) (omit0 w),
   -minor (omit1 u) (omit1 v) (omit1 w),
   minor (omit2 u) (omit2 v) (omit2 w),-minor u v w)

def nonzero (v : Vec) : Bool := v != (0,0,0,0)

def rankTest (a b c d : Vec) : Bool :=
  let x := cross a b c
  let y := cross a b d
  let z := cross a c d
  let w := cross b c d
  if nonzero x || nonzero y || nonzero z || nonzero w then
    nonzero x && nonzero y && nonzero z && nonzero w && dot x d == 0
  else true

def label : Ray → ℕ
  | .mixed n => n
  | _ => 0

def corners (b : Box) : List Cell := [b.1,b.2.1,b.2.2.1,b.2.2.2]

inductive Guard where
  | pair (i j : Cell) (isSum : Bool)
  | mixedTriple (i j k : Cell)
  | rectangle (b : Box)

def Guard.indices : Guard → List Cell
  | .pair i j _ => [i,j]
  | .mixedTriple i j k => [i,j,k]
  | .rectangle b => corners b

def Guard.test (p : Profile) : Guard → Bool
  | .pair i j s =>
    if s then sumPair (label (p i)) (label (p j))
    else diffPair (label (p i)) (label (p j))
  | .mixedTriple i j k =>
    !(label (p i) == label (p j) && label (p i) == label (p k))
  | .rectangle b =>
    let a := p b.1
    let w := p b.2.1
    let x := p b.2.2.1
    let y := p b.2.2.2
    if (corners b).all (fun i => (label (p i)) != 0) then
      localPatterns.contains (pack (label a) (label w) (label x) (label y))
    else rankTest (coeff a) (coeff w) (coeff x) (coeff y)

def guards (m : ℕ) : List Guard := boxes.flatMap fun b =>
  let pair :=
    match (corners b).filter (bit m) with
    | [i,j] =>
      [.pair i j ((i==b.1 && j==b.2.2.2) || (i==b.2.1 && j==b.2.2.1))]
    | [i,j,k] => [.mixedTriple i j k]
    | _ => []
  .rectangle b :: pair

abbrev GuardLists := List (List Guard)

def guardLists (m : ℕ) : GuardLists :=
  List.ofFn fun i : Cell => (guards m).filter (fun g => g.indices.contains i)

def permit (gs : GuardLists) (i : Cell) (p : Profile) : Bool :=
  (gs[i.val]?.getD []).all fun g =>
    if g.indices.all (fun j => p j != .blank) then g.test p else true

def stepKey (p : Profile) (s : Step) : Triple :=
  (p s.2.1,p s.2.2.1,p s.2.2.2)

def lookup (rs : MenuBuckets) (key : Triple) : Option MenuRecord :=
  (rs[keyHash key]?.getD []).find? (fun r => r.key == key)

def checkBuckets (rs : MenuBuckets) : Bool := rs.all (·.all menuCheck)

def promising (rs : MenuBuckets) (steps : List Step) (i : Cell) (p : State) : Bool :=
  match steps with
  | [] => true
  | s :: _ =>
    if i == s.2.1 || i == s.2.2.1 || i == s.2.2.2 then
      let key := stepKey (view p) s
      if key.1 == .blank || key.2.1 == .blank || key.2.2 == .blank then true
      else match lookup rs key with
        | none => true
        | some r => !r.options.isEmpty
    else true

abbrev Output := List (List Ray)

def extend (gs : GuardLists) (i : Cell) (p : State) (v : Ray) (go : State → Output) : Output :=
  let q := setState p i v
  if permit gs i (view q) then go q else []

/-- An empty output profile records an incomplete certificate. -/
def fillPure (rs : MenuBuckets) (gs : GuardLists) : List Step → State → Output
  | [], p => if (List.ofFn (view p)).contains .blank then [[]] else [List.ofFn (view p)]
  | s::ss, p =>
    let key := stepKey (view p) s
    if key.1 == .blank || key.2.1 == .blank || key.2.2 == .blank then [[]]
    else match lookup rs key with
      | none => [[]]
      | some r => r.options.flatMap (fun x => extend gs s.1 p x (fillPure rs gs ss))

def fillMixed (rs : MenuBuckets) (gs : GuardLists) (m : ℕ) (steps : List Step) :
    List Cell → State → Output
  | [], p => fillPure rs gs steps p
  | i::is, p =>
    if bit m i then
      mixedLabels.flatMap (fun n => extend gs i p (.mixed n) (fun q =>
        if promising rs steps i q then fillMixed rs gs m steps is q else []))
    else [[]]

def run (rs : MenuBuckets) (s : Schedule) : Output :=
  fillMixed rs (guardLists s.mask) s.mask s.pureSteps s.mixedOrder blankState

def stepsOfBox (b : Box) : List Step :=
  [(b.1,b.2.1,b.2.2.1,b.2.2.2), (b.2.1,b.1,b.2.2.1,b.2.2.2),
   (b.2.2.1,b.1,b.2.1,b.2.2.2), (b.2.2.2,b.1,b.2.1,b.2.2.1)]

def allSteps : List Step := boxes.flatMap stepsOfBox

def evalVec (v : Vec) (k : Fin 4) : ℤ := ![v.1,v.2.1,v.2.2.1,v.2.2.2] k

def FourRelations (p : Profile) (am : Cell → ℚ) : Prop :=
  ∀ b ∈ boxes, ∀ k,
    (evalVec (coeff (p b.1)) k:ℚ)*am b.1 +
      (evalVec (coeff (p b.2.2.2)) k:ℚ)*am b.2.2.2 =
    (evalVec (coeff (p b.2.1)) k:ℚ)*am b.2.1 +
      (evalVec (coeff (p b.2.2.1)) k:ℚ)*am b.2.2.1

def RespectsTests (m : ℕ) (p : Profile) : Prop :=
  ∀ g ∈ guards m, g.test p = true

def Shape (m : ℕ) (p : Profile) : Prop :=
  ∀ i, if bit m i then ∃ n ∈ mixedLabels, p i = .mixed n
       else ∃ a b : ℤ, normalised a b ∧ p i = .pure a b

private theorem guard_congr {p q : Profile} {g : Guard}
    (h : ∀ i ∈ g.indices, p i = q i) : g.test p = g.test q := by
  cases g with
  | pair i j s =>
    have ei := h i (by simp [Guard.indices])
    have ej := h j (by simp [Guard.indices])
    simp [Guard.test,ei,ej]
  | mixedTriple i j k =>
    have ei := h i (by simp [Guard.indices])
    have ej := h j (by simp [Guard.indices])
    have ek := h k (by simp [Guard.indices])
    simp [Guard.test,ei,ej,ek]
  | rectangle b =>
    have h₀ := h b.1 (by simp [Guard.indices,corners])
    have h₁ := h b.2.1 (by simp [Guard.indices,corners])
    have h₂ := h b.2.2.1 (by simp [Guard.indices,corners])
    have h₃ := h b.2.2.2 (by simp [Guard.indices,corners])
    simp [Guard.test,corners,h₀,h₁,h₂,h₃]

def Agrees (p q : Profile) : Prop :=
  ∀ i, p i ≠ .blank → p i = q i

def GuardListsValid (m : ℕ) (gs : GuardLists) : Prop :=
  ∀ i : Cell, ∀ g ∈ gs[i.val]?.getD [], g ∈ guards m

private theorem guardLists_valid (m : ℕ) : GuardListsValid m (guardLists m) := by
  intro i g hg
  have lt : i.val < (guardLists m).length := by simp [guardLists]
  simp only [List.getElem?_eq_getElem lt, Option.getD_some] at hg
  have hg' : g ∈ (guards m).filter (fun g => g.indices.contains i) := by
    simpa only [guardLists,List.getElem_ofFn] using hg
  exact (List.mem_filter.mp hg').1

private theorem permit_of_agrees {m : ℕ} {gs : GuardLists} (gsOk : GuardListsValid m gs)
    {p q : Profile} (h : Agrees p q)
    (ok : RespectsTests m q) (i : Cell) : permit gs i p := by
  apply List.all_eq_true.mpr
  intro g hg
  split
  next yes =>
    rw [guard_congr (p:=p) (q:=q) (fun j hj => h j (by
      have ne := List.all_eq_true.mp yes j hj
      simpa using ne))]
    exact ok g (gsOk i g hg)
  next => rfl

private theorem update_agrees {p : State} {q : Profile} (ag : Agrees (view p) q) (i : Cell) :
    Agrees (view (setState p i (q i))) q := by
  intro j hj
  by_cases e : j=i
  · subst j
    simp [view_set]
  · simp [view_set,e] at hj ⊢
    exact ag j hj

private theorem lookup_sound {rs : MenuBuckets} (checked : checkBuckets rs)
    {key : Triple} {r : MenuRecord} (found : lookup rs key = some r) :
    menuCheck r ∧ r.key = key := by
  unfold lookup at found
  cases h : rs[keyHash key]? with
  | none => simp [h] at found
  | some l =>
    simp only [h,Option.getD_some] at found
    have hc := List.all_eq_true.mp checked _ (List.mem_of_getElem? h)
    exact ⟨List.all_eq_true.mp hc _ (List.mem_of_find?_eq_some found),
      eq_of_beq (List.find?_some (p:=fun (r : MenuRecord) => r.key == key) found)⟩

private theorem dot_relation {p : Profile} {am : Cell → ℚ} (rels : FourRelations p am)
    (b : Box) (hb : b ∈ boxes) (n : Vec) :
    (dot n (coeff (p b.1)):ℚ)*am b.1 +
      (dot n (coeff (p b.2.2.2)):ℚ)*am b.2.2.2 =
    (dot n (coeff (p b.2.1)):ℚ)*am b.2.1 +
      (dot n (coeff (p b.2.2.1)):ℚ)*am b.2.2.1 := by
  have e0 := rels b hb 0
  have e1 := rels b hb 1
  have e2 := rels b hb 2
  have e3 := rels b hb 3
  simp [evalVec] at e0 e1 e2 e3
  unfold dot
  push_cast
  linear_combination (n.1:ℚ)*e0+(n.2.1:ℚ)*e1+(n.2.2.1:ℚ)*e2+(n.2.2.2:ℚ)*e3

theorem step_annihilator {p : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0)
    (rels : FourRelations p am) {s : Step} (ok : s ∈ allSteps) (n : Vec)
    (h₁ : dot n (coeff (p s.2.1)) = 0) (h₂ : dot n (coeff (p s.2.2.1)) = 0)
    (h₃ : dot n (coeff (p s.2.2.2)) = 0) :
    dot n (coeff (p s.1)) = 0 := by
  obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp ok
  have e := dot_relation rels b hb n
  simp only [stepsOfBox,List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  all_goals simpa [h₁,h₂,h₃,an] using e

private theorem promising_of_agrees {rs : MenuBuckets} (checked : checkBuckets rs)
    {m : ℕ} {u : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0)
    (rels : FourRelations u am) (shape : Shape m u)
    (steps : List Step) (stepsOk : ∀ s ∈ steps, s ∈ allSteps ∧ bit m s.1 = false)
    (i : Cell) (p : State) (ag : Agrees (view p) u) : promising rs steps i p := by
  cases steps with
  | nil => rfl
  | cons s ss =>
    simp only [promising]
    split
    · split
      · rfl
      next known =>
        have h1 : view p s.2.1 ≠ .blank := by
          intro e; apply known; simp [stepKey,e]
        have h2 : view p s.2.2.1 ≠ .blank := by
          intro e; apply known; simp [stepKey,e]
        have h3 : view p s.2.2.2 ≠ .blank := by
          intro e; apply known; simp [stepKey,e]
        have k : stepKey (view p) s = stepKey u s := by
          simp [stepKey,ag _ h1,ag _ h2,ag _ h3]
        split
        · rfl
        next r found =>
          obtain ⟨auth,key⟩ := lookup_sound checked found
          obtain ⟨valid,isPure⟩ := stepsOk s (by simp)
          obtain ⟨a,b,norm,ray⟩ : ∃ a b : ℤ, normalised a b ∧ u s.1 = .pure a b := by
            simpa [isPure] using shape s.1
          have mem : Ray.pure a b ∈ r.options := by
            apply menu_complete auth norm
            intro n hn
            have h := menu_annihilates auth hn
            rw [key,k] at h
            rw [← ray]
            exact step_annihilator an rels valid n h.1 h.2.1 h.2.2
          cases he : r.options with
          | nil => simp [he] at mem
          | cons x xs => rfl
    · rfl

def Covered (out : Output) (u : Profile) : Prop := [] ∈ out ∨ List.ofFn u ∈ out

private theorem covered_extend {m : ℕ} {gs : GuardLists}
    {i : Cell} {p : State} {u : Profile} {go : State → Output}
    (gsOk : GuardListsValid m gs) (ok : RespectsTests m u) (h : Agrees (view p) u)
    (part : Covered (go (setState p i (u i))) u) :
    Covered (extend gs i p (u i) go) u := by
  simp [extend,permit_of_agrees gsOk (update_agrees h i) ok i]
  exact part

private theorem covered_flatMap {T : Type*} {l : List T} {a : T} (ha : a ∈ l)
    {f : T → Output} {u : Profile} (h : Covered (f a) u) : Covered (l.flatMap f) u :=
  h.imp (fun h => List.mem_flatMap.mpr ⟨a,ha,h⟩)
    (fun h => List.mem_flatMap.mpr ⟨a,ha,h⟩)

private theorem fillPure_complete {rs : MenuBuckets} (checked : checkBuckets rs)
    {m : ℕ} {gs : GuardLists} (gsOk : GuardListsValid m gs)
    {u : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0)
    (rels : FourRelations u am) (shape : Shape m u) (ok : RespectsTests m u)
    (steps : List Step) (stepsOk : ∀ s ∈ steps, s ∈ allSteps ∧ bit m s.1 = false)
    (p : State) (ag : Agrees (view p) u) : Covered (fillPure rs gs steps p) u := by
  induction steps generalizing p with
  | nil =>
    unfold fillPure
    split
    · exact Or.inl (by simp)
    next h =>
      have eq : view p=u := by
        funext i
        apply ag
        intro blank
        apply h
        exact List.contains_iff_mem.mpr (List.mem_ofFn.mpr ⟨i,blank⟩)
      exact Or.inr (by simp [eq])
  | cons s ss ih =>
    obtain ⟨valid,isPure⟩ := stepsOk s (by simp)
    obtain ⟨a,b,norm,ray⟩ : ∃ a b : ℤ, normalised a b ∧ u s.1 = .pure a b := by
      simpa [isPure] using shape s.1
    unfold fillPure
    dsimp only
    split
    · exact Or.inl (by simp)
    next allKnown =>
      have eqKey : stepKey (view p) s = stepKey u s := by
        have h1 : view p s.2.1 ≠ .blank := by
          intro e
          apply allKnown
          simp [stepKey,e]
        have h2 : view p s.2.2.1 ≠ .blank := by
          intro e
          apply allKnown
          simp [stepKey,e]
        have h3 : view p s.2.2.2 ≠ .blank := by
          intro e
          apply allKnown
          simp [stepKey,e]
        simp [stepKey,ag _ h1,ag _ h2,ag _ h3]
      split
      · exact Or.inl (by simp)
      next r found =>
        obtain ⟨auth,key⟩ := lookup_sound checked found
        have option : u s.1 ∈ r.options := by
          rw [ray]
          apply menu_complete auth norm
          intro n hn
          have h := menu_annihilates auth hn
          rw [key,eqKey] at h
          rw [← ray]
          exact step_annihilator an rels valid n h.1 h.2.1 h.2.2
        apply covered_flatMap option
        apply covered_extend gsOk ok ag
        exact ih (fun s hs => stepsOk s (by simp [hs])) _ (update_agrees ag _)

private theorem fillMixed_complete {rs : MenuBuckets} (checked : checkBuckets rs)
    {m : ℕ} {gs : GuardLists} (gsOk : GuardListsValid m gs)
    {u : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0)
    (rels : FourRelations u am) (shape : Shape m u) (ok : RespectsTests m u)
    (steps : List Step) (stepsOk : ∀ s ∈ steps, s ∈ allSteps ∧ bit m s.1 = false)
    (order : List Cell) (p : State) (ag : Agrees (view p) u) :
    Covered (fillMixed rs gs m steps order p) u := by
  induction order generalizing p with
  | nil => exact fillPure_complete checked gsOk an rels shape ok steps stepsOk p ag
  | cons i is ih =>
    unfold fillMixed
    split
    next hm =>
      obtain ⟨n,mem,eq⟩ : ∃ n ∈ mixedLabels, u i = .mixed n := by
        simpa [hm] using shape i
      apply covered_flatMap mem
      rw [← eq]
      apply covered_extend gsOk ok ag
      simp only [promising_of_agrees checked an rels shape steps stepsOk i _ (update_agrees ag i),
        if_true]
      exact ih _ (update_agrees ag _)
    next => exact Or.inl (by simp)

theorem run_complete {rs : MenuBuckets} (checked : checkBuckets rs) (s : Schedule)
    (stepsOk : ∀ q ∈ s.pureSteps, q ∈ allSteps ∧ bit s.mask q.1 = false)
    {u : Profile} {am : Cell → ℚ} (an : ∀ i, am i ≠ 0) (rels : FourRelations u am)
    (shape : Shape s.mask u) (ok : RespectsTests s.mask u) :
    Covered (run rs s) u :=
  fillMixed_complete checked (guardLists_valid _) an rels shape ok s.pureSteps stepsOk s.mixedOrder _
    (by intro i; fin_cases i <;> simp [view,blankState])

def connectedMasks : List ℕ := [87,94,95,119,127,238,239,255]
def disconnectedMasks : List ℕ := [27,29,31,63,84,85,118]

def firstProfile : List Ray :=
  [.pure 1 1,.mixed 7,.mixed 14,.mixed 14,.pure 1 1,.mixed 7,.mixed 7,.mixed 14,.pure 1 1]
def secondProfile : List Ray :=
  [.pure 1 1,.mixed 14,.mixed 7,.mixed 7,.pure 1 1,.mixed 14,.mixed 14,.mixed 7,.pure 1 1]

def outputFor (m : ℕ) : Output := if m=238 then [firstProfile,secondProfile] else []

set_option maxRecDepth 8192 in
theorem records_checked : checkBuckets records := by decide +kernel

theorem schedules_cover : schedules.map Schedule.mask = connectedMasks := by decide +kernel

def scheduleCheck (s : Schedule) : Bool :=
  s.pureSteps.all fun q => allSteps.contains q && !(bit s.mask q.1)

theorem schedules_supported : schedules.all scheduleCheck := by decide +kernel

def outputCheck (s : Schedule) : Bool :=
  let out := run records s
  out == outputFor s.mask || out == (outputFor s.mask).reverse

def branch5 (n : ℕ) : Output :=
  let s := schedules[5]
  extend (guardLists s.mask) 1 blankState (.mixed n)
    (fillMixed records (guardLists s.mask) s.mask s.pureSteps [3,2,6,5,7])

theorem run5_branches :
    run records schedules[5] = mixedLabels.flatMap branch5 := rfl

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
