import WholeSquareArrangementMovingCensusCoverage

/-! Combination of the connected census and the final disconnected coefficient tests. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCubicExclusion

open WholeSquareArrangementMovingCensus
open WholeSquareArrangementMovingCubics
open WholeSquareArrangementConics (Cell bit)

/-- In a rectangle with three copies of a mixed direction their span
cannot contain a nonzero pure section. -/
theorem pure_not_on_mixed_ray {n : ℕ} (hn : n ∈ mixedLabels) {a b : ℤ}
    {u v : ℚ} (un : u ≠ 0) (vn : v ≠ 0)
    (h : ∀ k, (evalVec (coeff (.pure a b)) k:ℚ)*u =
      (evalVec (coeff (.mixed n)) k:ℚ)*v) : False := by
  have za (hz : evalVec (coeff (.mixed n)) 0=0) : a=0 := by
    have e := h 0
    rw [hz,Int.cast_zero,zero_mul] at e
    have f : evalVec (coeff (.pure a b)) 0=0 := by
      exact_mod_cast (mul_eq_zero.mp e).resolve_right un
    change a^3=0 at f
    exact (pow_eq_zero_iff (by norm_num)).mp f
  have zb (hz : evalVec (coeff (.mixed n)) 3=0) : b=0 := by
    have e := h 3
    rw [hz,Int.cast_zero,zero_mul] at e
    have f : evalVec (coeff (.pure a b)) 3=0 := by
      exact_mod_cast (mul_eq_zero.mp e).resolve_right un
    change b^3=0 at f
    exact (pow_eq_zero_iff (by norm_num)).mp f
  have nonzero (k : Fin 4) (hm : evalVec (coeff (.mixed n)) k ≠ 0)
      (hp : evalVec (coeff (.pure a b)) k=0) : False := by
    have e := h k
    rw [hp,Int.cast_zero,zero_mul] at e
    exact (mul_ne_zero (by exact_mod_cast hm) vn) e.symm
  simp [mixedLabels] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply nonzero 1 (by decide)
    change 3*a^2*b=0
    simp [zb (by decide)]
  · apply nonzero 1 (by decide)
    change 3*a^2*b=0
    simp [zb (by decide)]
  · apply nonzero 2 (by decide)
    change 3*a*b^2=0
    simp [za (by decide)]
  · apply nonzero 2 (by decide)
    change 3*a*b^2=0
    simp [za (by decide)]
  · apply nonzero 1 (by decide)
    change 3*a^2*b=0
    simp [zb (by decide)]
  · apply nonzero 2 (by decide)
    change 3*a*b^2=0
    simp [za (by decide)]
  · apply nonzero 1 (by decide)
    change 3*a^2*b=0
    simp [zb (by decide)]

private def signed (flip : Bool) (x : ℝ) : ℝ := if flip then x else -x

private theorem signed_eq_of_pos {x y : ℝ} (px : 0 < x) (py : 0 < y)
    {a b : Bool} (h : signed a x = signed b y) : x=y := by
  cases a <;> cases b <;> simp [signed] at h <;> linarith

private def readingFor (i k : ℕ) (x : ℝ) : ℝ := if i=k then x else 0

/-- In the disconnected calculations the geometric reductions deliver one
of these coefficient tests. The constructors record the terminal hypotheses,
including the positivity or distinctness needed for each test. -/
inductive DisconnectedTest : Prop
  | triangle (i j k : Fin 15)
      (a : sumPair i j) (b : sumPair j k) (c : sumPair i k)
  | threeMixedInLine (i j k : Fin 15)
      (a : diffPair i j) (b : diffPair i k) (ne : j ≠ k)
  | independentNeighbours (i j k l : ℕ) (a b c d : ℝ)
      (pa : 0 < a) (pd : 0 < d) (ij : i≠j) (ik : i≠k)
      (same : ∀ e, readingFor i e a + readingFor l e d =
         readingFor j e b + readingFor k e c)
  | samePureJet (a b c d : ℝ)
      (nz : b ≠ 0) (e0 : b^3=d^3) (e1 : 3*a*b^2=3*c*d^2)
      (ne : a ≠ c ∨ b ≠ d)
  | sameGap (a b : ℝ) (sa sb : Bool)
      (pa : 0 < a) (pb : 0 < b) (same : signed sa a = signed sb b) (ne : a ≠ b)
  | differentGaps (a b c d s t u v w z : ℝ) (qa ra : Bool)
      (apos : 0 < a) (bpos : 0 < b) (dpos : 0 < d) (sp : 0 < s) (tp : 0 < t)
      (first : 0 < u*s+v*t) (second : 0 < w*s+z*t)
      (e : cube u v = (qPair qa a b).2 + (rPair ra c d).2 - (rPair ra c d).1)
      (f : cube w z = (rPair ra c d).1 + (qPair qa a b).1 - (qPair qa a b).2)

theorem disconnected_test_excluded (h : DisconnectedTest) : False := by
  cases h with
  | triangle i j k a b c =>
    have e := sum_pairs_triangle_free i j k a b
    rw [e] at c
    contradiction
  | threeMixedInLine i j k a b ne =>
    exact ne (difference_pairs_disjoint i j k a b)
  | independentNeighbours i j k l a b c d pa pd ij ik same =>
    have h := same i
    by_cases li : l=i <;> simp [readingFor,ij.symm,ik.symm,li] at h <;> linarith
  | samePureJet a b c d nz e0 e1 ne =>
    obtain ⟨eq,eq'⟩ := pure_first_jet nz e0 e1
    exact ne.elim (fun h => h eq) (fun h => h eq')
  | sameGap a b sa sb pa pb same ne =>
    exact ne (signed_eq_of_pos pa pb same)
  | differentGaps a b c d s t u v w z qa ra apos bpos dpos sp tp first second e f =>
    exact different_gap_pairs qa ra apos bpos dpos sp tp first second e f

private theorem masks_split :
    WholeSquareArrangementMovingCubics.mixedMaskReps = connectedMasks ++ disconnectedMasks := by
  decide +kernel

private theorem mixed_label {m : ℕ} {p : Profile} (shape : Shape m p)
    {i : Cell} (hb : bit m i) : ∃ n : Fin 15, label (p i) = n.val := by
  obtain ⟨n,hn,eq⟩ : ∃ n ∈ mixedLabels, p i = .mixed n := by
    simpa [hb] using shape i
  have lt : n < 15 := by
    simp [mixedLabels] at hn
    omega
  exact ⟨⟨n,lt⟩,by simp [eq,label]⟩

private theorem three_edge_mask_excluded {p : Profile} (shape : Shape 84 p)
    (ok : RespectsTests 84 p) : False := by
  obtain ⟨a,ha⟩ := mixed_label shape (i:=2) (by decide)
  obtain ⟨b,hb⟩ := mixed_label shape (i:=4) (by decide)
  obtain ⟨c,hc⟩ := mixed_label shape (i:=6) (by decide)
  have ab : sumPair a.val b.val := by
    simpa [Guard.test,ha,hb] using ok (.pair 2 4 true) (by decide)
  have bc : sumPair b.val c.val := by
    simpa [Guard.test,hb,hc] using ok (.pair 4 6 true) (by decide)
  have ac : sumPair a.val c.val := by
    simpa [Guard.test,ha,hc] using ok (.pair 2 6 true) (by decide)
  exact disconnected_test_excluded (.triangle a b c ab bc ac)

private theorem no_same_diff : ∀ i : Fin 15, diffPair i.val i.val = false := by decide +kernel

private theorem three_in_row_excluded {m : ℕ} (hm : m=31 ∨ m=63)
    {p : Profile} (shape : Shape m p) (ok : RespectsTests m p) : False := by
  have b0 : bit m 0 := by rcases hm with rfl|rfl <;> decide
  have b1 : bit m 1 := by rcases hm with rfl|rfl <;> decide
  have b2 : bit m 2 := by rcases hm with rfl|rfl <;> decide
  have g01 : Guard.pair 0 1 false ∈ guards m := by rcases hm with rfl|rfl <;> decide
  have g02 : Guard.pair 0 2 false ∈ guards m := by rcases hm with rfl|rfl <;> decide
  have g12 : Guard.pair 1 2 false ∈ guards m := by rcases hm with rfl|rfl <;> decide
  obtain ⟨a,ha⟩ := mixed_label shape b0
  obtain ⟨b,hb⟩ := mixed_label shape b1
  obtain ⟨c,hc⟩ := mixed_label shape b2
  have ab : diffPair a.val b.val := by
    simpa [Guard.test,ha,hb] using ok _ g01
  have ac : diffPair a.val c.val := by
    simpa [Guard.test,ha,hc] using ok _ g02
  have bc : diffPair b.val c.val := by
    simpa [Guard.test,hb,hc] using ok _ g12
  have e := difference_pairs_disjoint a b c ab ac
  rw [← e,no_same_diff] at bc
  contradiction

def remainingDisconnectedMasks : List ℕ := [27,29,85,118]

/-- Exclusion in a normalized chart. The connected certificate is complete
for rational directions passing the stated rectangle tests. In a disconnected
chart the input is one of the recorded terminal coefficient tests. -/
theorem normalized_cubic_excluded_of_replay (replay : ReplayOutputs) {m : ℕ}
    (hm : m ∈ WholeSquareArrangementMovingCubics.mixedMaskReps)
    {p : Profile} {am : WholeSquareArrangementConics.Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations p am) (shape : Shape m p)
    (ok : RespectsTests m p) (noBasepoint : ∃ i, commonZero (p i) = false)
    (disconnected : m ∈ remainingDisconnectedMasks → DisconnectedTest) : False := by
  rw [masks_split,List.mem_append] at hm
  rcases hm with connected|disc
  · obtain ⟨i,hi⟩ := noBasepoint
    have h := connected_basepoint_of_replay replay connected an rels shape ok i
    rw [hi] at h
    contradiction
  · have cases : m=31 ∨ m=63 ∨ m=84 ∨ m ∈ remainingDisconnectedMasks := by
      simp [disconnectedMasks] at disc
      simp [remainingDisconnectedMasks]
      tauto
    rcases cases with h|h|rfl|h
    · exact three_in_row_excluded (Or.inl h) shape ok
    · exact three_in_row_excluded (Or.inr h) shape ok
    · exact three_edge_mask_excluded shape ok
    · exact disconnected_test_excluded (disconnected h)

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCubicExclusion

open OMA.SemiMagicCubes.WholeSquareArrangementMovingCubicExclusion
#print axioms pure_not_on_mixed_ray
#print axioms disconnected_test_excluded
#print axioms normalized_cubic_excluded_of_replay
