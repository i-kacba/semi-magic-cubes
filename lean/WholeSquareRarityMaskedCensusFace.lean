import WholeSquareRarityMaskedCensusRanges

/-! Exact per-arm counts by slicing the increasing right-arm array. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

def valueAt (ys : Array ℕ) (i : ℕ) : ℕ := ys[i]?.getD 0

def Ordered (ys : Array ℕ) : Prop :=
  ∀ i j, i ≤ j → j < ys.size → valueAt ys i ≤ valueAt ys j

def Inc (ys : Array ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → j < ys.size → f i ≤ f j

def pairCuts (n : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ × ℕ :=
  (cut n (fun i => !(apart (f i) m)), cut n (fun i => apart m (f i)))

theorem pairCuts_spec {n : ℕ} (h : n ≤ 701) {f : ℕ → ℕ}
    (mono : ∀ i j, i ≤ j → j < n → f i ≤ f j) (m : ℕ) {i : ℕ} (hi : i < n) :
    (i < (pairCuts n f m).1 ∨ max (pairCuts n f m).1 (pairCuts n f m).2 ≤ i)
      ↔ spaced m (f i) = true := by
  let L := fun i => !(apart (f i) m)
  let R := fun i => apart m (f i)
  have ul : Increasing L n := by
    intro i j ij jn hii
    have rr := root_mono (mono i j ij jn)
    simp only [L, Bool.not_eq_true'] at hii ⊢
    by_cases hj : apart (f j) m = true
    · have h' := (apart_spec _ _).mp hj
      have ei := (apart_spec _ _).mpr (show root (f i)+1 ≤ root m by linarith)
      simp [ei] at hii
    · exact Bool.eq_false_iff.mpr hj
  have ur : Increasing R n := by
    intro i j ij jn hii
    exact (apart_spec _ _).mpr ((apart_spec _ _).mp hii |>.trans
      (root_mono (mono i j ij jn)))
  obtain ⟨lcap, ls⟩ := cut_spec h ul
  obtain ⟨rcap, rs⟩ := cut_spec h ur
  have lr : cut n L ≤ cut n R := by
    by_contra hlr
    have rlt : cut n R < n := by omega
    have hn : L (cut n R) ≠ true := by
      intro ht
      exact hlr ((ls _ rlt).mp ht)
    have hr := (rs (cut n R) rlt).mpr le_rfl
    have ha : apart (f (cut n R)) m = true := by
      cases ht : apart (f (cut n R)) m <;> simp [L,ht] at hn ⊢
    exact apart_cannot_both _ _ ⟨ha,hr⟩
  change (i < cut n L ∨ max (cut n L) (cut n R) ≤ i) ↔ _
  rw [max_eq_right lr, ← rs i hi, ← not_le, ← ls i hi]
  cases hl : apart (f i) m <;> cases hr : apart m (f i) <;> simp [L,R,spaced,hl,hr]

inductive Region where
  | row | column | interior
  deriving DecidableEq, Repr

def locate (t u : ℕ) : Region → Bool
  | .row => decide (4*t ≤ u)
  | .column => decide (4*u ≤ t)
  | .interior => decide (u < 4*t ∧ t < 4*u)

def sectorCuts (n : ℕ) (f : ℕ → ℕ) (t : ℕ) : Region → ℕ × ℕ
  | .row => (cut n (fun i => decide (4*t ≤ f i)), n)
  | .column => (0, cut n (fun i => decide (t < 4*f i)))
  | .interior => (cut n (fun i => decide (t < 4*f i)), cut n (fun i => decide (4*t ≤ f i)))

theorem sectorCuts_spec {n : ℕ} (h : n ≤ 701) {f : ℕ → ℕ}
    (mono : ∀ i j, i ≤ j → j < n → f i ≤ f j) (t : ℕ) (s : Region) (i : ℕ) :
    i ∈ Finset.Ico (sectorCuts n f t s).1 (sectorCuts n f t s).2 ↔
      i < n ∧ locate t (f i) s = true := by
  let L := fun i => decide (t < 4*f i)
  let R := fun i => decide (4*t ≤ f i)
  have hl : Increasing L n := by
    intro i j ij jn
    simp only [L,decide_eq_true_eq]
    have := mono i j ij jn
    omega
  have hr : Increasing R n := by
    intro i j ij jn
    simp only [R,decide_eq_true_eq]
    have := mono i j ij jn
    omega
  obtain ⟨lcap,ls⟩ := cut_spec h hl
  obtain ⟨rcap,rs⟩ := cut_spec h hr
  change cut n (fun i => decide (t < 4*f i)) ≤ n at lcap
  change cut n (fun i => decide (4*t ≤ f i)) ≤ n at rcap
  have l (hi : i < n) : t < 4*f i ↔ cut n (fun i => decide (t < 4*f i)) ≤ i := by
    simpa only [L, decide_eq_true_eq] using ls i hi
  have r (hi : i < n) : 4*t ≤ f i ↔ cut n (fun i => decide (4*t ≤ f i)) ≤ i := by
    simpa only [R, decide_eq_true_eq] using rs i hi
  cases s with
  | row =>
    simp only [sectorCuts, locate, Finset.mem_Ico, decide_eq_true_eq]
    constructor
    · rintro ⟨hl,hn⟩
      exact ⟨hn,(r hn).mpr hl⟩
    · rintro ⟨hn,hr⟩
      exact ⟨(r hn).mp hr,hn⟩
  | column =>
    simp only [sectorCuts, locate, Finset.mem_Ico, Nat.zero_le, true_and, decide_eq_true_eq]
    constructor
    · intro hi
      have hn := lt_of_lt_of_le hi lcap
      exact ⟨hn, by have := l hn; omega⟩
    · rintro ⟨hn,hl⟩
      have := l hn
      omega
  | interior =>
    simp only [sectorCuts, locate, Finset.mem_Ico, decide_eq_true_eq]
    constructor
    · rintro ⟨lo,hi⟩
      have hn := lt_of_lt_of_le hi rcap
      exact ⟨hn, by have := r hn; omega, (l hn).mpr lo⟩
    · rintro ⟨hn,hu,ht⟩
      exact ⟨(l hn).mp ht, by have := r hn; omega⟩

def yCube (ys : Array ℕ) (i : ℕ) : ℕ := cube (valueAt ys i)

def uCube (ys : Array ℕ) (d i : ℕ) : ℕ := yCube ys i + d

def avoidList (ys : Array ℕ) (d c t : ℕ) : List (ℕ × ℕ) :=
  [pairCuts ys.size (yCube ys) c, pairCuts ys.size (uCube ys d) c,
   pairCuts ys.size (yCube ys) t, pairCuts ys.size (uCube ys d) t]

def goodPair (ys : Array ℕ) (d c t i : ℕ) : Bool :=
  spaced c (yCube ys i) && spaced c (uCube ys d i) &&
    spaced t (yCube ys i) && spaced t (uCube ys d i)

def faceCount (ys : Array ℕ) (d c t : ℕ) (s : Region) : ℕ :=
  let bounds := sectorCuts ys.size (uCube ys d) t s
  pieces (avoidList ys d c t) bounds.1 bounds.2

theorem face_count_exact {ys : Array ℕ} (yscap : ys.size ≤ 701) (ord : Ordered ys)
    (d c t : ℕ) (s : Region) :
    faceCount ys d c t s =
      ((Finset.range ys.size).filter (fun i =>
        locate t (uCube ys d i) s && goodPair ys d c t i)).card := by
  have ymono (i j : ℕ) (ij : i ≤ j) (jn : j < ys.size) : yCube ys i ≤ yCube ys j := by
    unfold yCube cube
    exact Nat.pow_le_pow_left (ord i j ij jn) _
  have umono (i j : ℕ) (ij : i ≤ j) (jn : j < ys.size) : uCube ys d i ≤ uCube ys d j :=
    Nat.add_le_add_right (ymono i j ij jn) _
  unfold faceCount
  rw [pieces_exact]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, sectorCuts_spec yscap umono]
  by_cases hi : i < ys.size
  · simp only [hi,true_and]
    simp only [Avoids,avoidList,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
      decide_eq_true_eq,goodPair]
    rw [pairCuts_spec yscap ymono c hi, pairCuts_spec yscap umono c hi,
      pairCuts_spec yscap ymono t hi, pairCuts_spec yscap umono t hi]
    tauto
  · simp [hi]

#print axioms pairCuts_spec
#print axioms sectorCuts_spec
#print axioms face_count_exact

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus
