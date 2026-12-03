import WholeSquareRarityMaskedCensusFace

/-! The complete primitive exposure on the original caps, with the shared eight-position mask. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

private theorem cube_strict : StrictMono cube := by
  intro i j h
  unfold cube
  gcongr

def cubeCut (B v : ℕ) := cut (B+1) (fun i => decide (v ≤ cube i))

def hit (B v : ℕ) : Bool :=
  let x := cubeCut B v
  decide (0 < x ∧ x ≤ B ∧ cube x = v)

theorem hit_exact {B : ℕ} (hB : B ≤ 700) (v : ℕ) :
    hit B v = true ↔ ∃ z, 0 < z ∧ z ≤ B ∧ cube z = v := by
  simp only [hit,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨cubeCut B v,h⟩
  · intro ⟨z,zp,zb,ze⟩
    have up : Increasing (fun i => decide (v ≤ cube i)) (B+1) := by
      intro i j ij jb
      simp only [decide_eq_true_eq]
      exact fun he => he.trans (cube_strict.monotone ij)
    have h := (cut_spec (show B+1 ≤ 701 by omega) up).2
    have zn : z < B+1 := by omega
    have hz : cubeCut B v ≤ z := (h z zn).mp (by simp [ze])
    have eq : cubeCut B v = z := by
      apply le_antisymm hz
      by_contra hn
      have hh := cube_strict (show cubeCut B v < z by omega)
      have hcap : cubeCut B v < B+1 := by omega
      have hh' : v ≤ cube (cubeCut B v) := by
        exact of_decide_eq_true ((h (cubeCut B v) hcap).mpr
          (show cubeCut B v ≤ cubeCut B v from le_rfl))
      omega
    rw [eq]
    exact ⟨zp,zb,ze⟩

def coreValues (k : Core) : List ℕ := [cube k.a,cube k.b,cube k.d,cube k.e]

def armOK (B : ℕ) (k : Core) (above delta x : ℕ) : Bool :=
  let v := cube x
  let w := v+delta
  decide (above < x ∧ w ≤ cube B) && spaced v w &&
    (coreValues k).all (fun u => spaced u v && spaced u w)

def lefts8 (B : ℕ) (k : Core) : List ℕ :=
  (roots B).filter (armOK B k k.b k.vertical)

def rights8 (B : ℕ) (k : Core) (g : ℕ) (wantHit : Bool) : List ℕ :=
  (roots B).filter fun y =>
    armOK B k k.d k.horizontal y && decide (g.gcd y = 1) &&
      (!wantHit || hit B (cube y+k.horizontal))

theorem left_complete {B : ℕ} {k : Core} {x : ℕ} :
    x ∈ lefts8 B k ↔ 0 < x ∧ x ≤ B ∧ armOK B k k.b k.vertical x = true := by
  simp [lefts8,mem_roots,and_assoc]

theorem right_complete {B : ℕ} {k : Core} {g y : ℕ} {wantHit : Bool} :
    y ∈ rights8 B k g wantHit ↔
      0 < y ∧ y ≤ B ∧ armOK B k k.d k.horizontal y = true ∧
        g.gcd y = 1 ∧ (wantHit = true → hit B (cube y+k.horizontal) = true) := by
  cases wantHit <;> simp [rights8,mem_roots,and_assoc]

theorem arm_scope {B : ℕ} {k : Core} {above delta x : ℕ} :
    armOK B k above delta x = true ↔
      above < x ∧ cube x+delta ≤ cube B ∧
      1 ≤ |(x:ℝ)-root (cube x+delta)| ∧
      (∀ w∈coreValues k, 1 ≤ |root w-(x:ℝ)| ∧ 1 ≤ |root w-root (cube x+delta)|) := by
  simp [armOK,spaced_spec,root_of_cube,and_assoc]

private theorem ordered_right (B : ℕ) (k : Core) (g : ℕ) (h : Bool) :
    Ordered ((rights8 B k g h).toArray) := by
  have ro : (roots B).Pairwise (· < ·) := by
    unfold roots
    exact List.Pairwise.map _ (fun a b (h : a < b) => Nat.add_lt_add_right h 1)
      (List.pairwise_lt_range (n := B))
  have so : (rights8 B k g h).Pairwise (· < ·) := by
    unfold rights8
    exact ro.filter _
  intro i j ij jn
  have jj : j < (rights8 B k g h).length := by simpa using jn
  have ii : i < (rights8 B k g h).length := ij.trans_lt jj
  have ord := List.pairwise_iff_getElem.mp so
  simp only [valueAt, List.getElem?_toArray, List.getElem?_eq_getElem ii,
    List.getElem?_eq_getElem jj,Option.getD_some]
  rcases Nat.eq_or_lt_of_le ij with eq|lt
  · subst i
    rfl
  · exact (ord i j ii jj lt).le

private theorem right_cap {B : ℕ} (hB : B ≤ 700) (k : Core) (g : ℕ) (h : Bool) :
    ((rights8 B k g h).toArray).size ≤ 701 := by
  simp only [List.size_toArray]
  unfold rights8
  have rb : (roots B).length ≤ 701 := by simp [roots]; omega
  exact (List.length_filter_le _ _).trans rb

structure Counts where
  pretest : ℕ
  anyHit : ℕ
  bothHits : ℕ
  deriving DecidableEq, Repr

def Counts.add (u v : Counts) : Counts :=
  ⟨u.pretest+v.pretest,u.anyHit+v.anyHit,u.bothHits+v.bothHits⟩

def Counts.zero : Counts := ⟨0,0,0⟩

def tally (xs : List Counts) : Counts := xs.foldr Counts.add Counts.zero

def stage (a : Bool) (all rightHits : ℕ) : Counts :=
  if a then ⟨all,all,rightHits⟩ else ⟨all,rightHits,0⟩

def FaceReader := Array ℕ → ℕ → ℕ → ℕ → Region → ℕ

def scanFace : FaceReader := fun ys d c t s =>
  ((Finset.range ys.size).filter (fun i =>
    locate t (uCube ys d i) s && goodPair ys d c t i)).card

def countCoreWith (read : FaceReader) (B : ℕ) (k : Core) (s : Region) : Counts := Id.run do
  let lefts := lefts8 B k
  let groups := (lefts.map (k.content.gcd ·)).dedup
  return tally (groups.map fun g =>
    let ys := (rights8 B k g false).toArray
    let hs := (rights8 B k g true).toArray
    tally ((lefts.filter fun x => k.content.gcd x == g).map fun x =>
      let c := cube x
      let t := c+k.vertical
      let a := hit B t
      stage a (read ys k.horizontal c t s) (read hs k.horizontal c t s)))

def countCore := countCoreWith faceCount

def scanCore := countCoreWith scanFace

theorem core_count_exact {B : ℕ} (hB : B ≤ 700) (k : Core) (s : Region) :
    countCore B k s = scanCore B k s := by
  unfold countCore scanCore countCoreWith
  simp only [Id.run, pure]
  congr 1
  apply List.map_congr_left
  intro g _
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [scanFace,face_count_exact (right_cap hB k g false) (ordered_right B k g false),
    face_count_exact (right_cap hB k g true) (ordered_right B k g true)]

def countList (B : ℕ) (ks : List Core) (s : Region) := tally (ks.map fun k => countCore B k s)
def scanList (B : ℕ) (ks : List Core) (s : Region) := tally (ks.map fun k => scanCore B k s)

theorem count_exact {B : ℕ} (hB : B ≤ 700) (ks : List Core) (s : Region) :
    countList B ks s = scanList B ks s := by
  simp [countList,scanList,core_count_exact hB]

theorem tally_append (xs ys : List Counts) : tally (xs++ys) = (tally xs).add (tally ys) := by
  induction xs with
  | nil =>
    change tally ys = Counts.zero.add (tally ys)
    cases tally ys
    simp [Counts.zero,Counts.add]
  | cons x xs ih =>
    simp only [List.cons_append,tally,List.foldr_cons]
    have eq := ih
    simp only [tally] at eq
    rw [eq]
    cases x
    cases List.foldr Counts.add Counts.zero xs
    cases List.foldr Counts.add Counts.zero ys
    simp [Counts.add,Nat.add_assoc]

theorem tally_perm {xs ys : List Counts} (h : xs.Perm ys) : tally xs = tally ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [tally] at ih ⊢; rw [ih]
  | swap x y zs =>
    cases x
    cases y
    cases tally zs
    simp [tally,Counts.add,Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem count_append (B : ℕ) (xs ys : List Core) (s : Region) :
    countList B (xs++ys) s = (countList B xs s).add (countList B ys s) := by
  simp only [countList,List.map_append,tally_append]

#print axioms hit_exact
#print axioms left_complete
#print axioms right_complete
#print axioms arm_scope
#print axioms core_count_exact
#print axioms count_exact
#print axioms count_append
#print axioms tally_perm

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus
