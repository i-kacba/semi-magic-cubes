import ThirdColumnCompletion

/-!
# Sparse completion of axial gaps below 10^7

Every axial cube gap of a sorted root grid is at least `10^7` (`axial_gap_ge`), and exactly 42
gaps below `10^7` have three increasing starts (`threeStarts_below_iff`).

Method.  A pair `x < x + h` with gap `D < L` has `h < steps` (`h³ < D`) and `x < starts`
(`3x² ≤ D`).  The range `[0, L)` is cut into pieces `[a, b)`, each checked by its own kernel
declaration to bound memory.  In a piece, every step `h` gives one increasing run of gaps in
`[a, b)` from a bisected first start (`startsOk` checks that no earlier start reaches `a`);
`mergeRounds` merges the runs pairwise and `groupRuns` groups the merged list by gap.  Only
membership is proved for these functions (`group_of_pair`): every pair is recorded under its gap
in the piece containing it.  The kernel then evaluates `checkGroups`, which checks that the group
keys strictly decrease (so equal gaps share one group) and that every three members with
increasing starts have a listed gap and pass one of two exclusions:

* `PerpExcluded`: a perpendicular gap between the starts is below `L` and not listed, so by
  `ThirdColumn.grid_columns` it would itself need three starts;
* `ThirdColumn.thirdExcluded`: no third column completes the two columns (all pairs of one
  perpendicular gap are listed through `divisor_square_iff`, then the last entry is cube-tested).

The listed gaps are realized by explicit witnesses, which makes `threeStarts_below_iff` exact.
The cost is about `N log steps` kernel steps for the `N` pairs below `L`, not a scan of grid
entries.  `Certificate` packages the closed kernel facts; another cutoff needs only new data from
`sparse_gap_completion.py`, whose output is re-checked here and is not trusted.

The original check used the pinned Formal Conjectures environment for the modules
`ResearchClaims AxialGapSearch ThirdColumnCompletion SparseGapCompletion`.
-/

namespace OMA.SemiMagicCubes.SparseGapCompletion

open ResearchClaims AxialSearch ThirdColumn

/-! ## Gaps of root pairs -/

/-- The cube gap `(x + h)³ − x³` of the pair with start `x` and step `h`. -/
def gap (h x : ℕ) : ℕ := h * (3 * x * x + 3 * x * h + h * h)

theorem cube_add_step (h x : ℕ) : (x + h) ^ 3 = x ^ 3 + gap h x := by unfold gap; ring

theorem gap_le_gap {h x u : ℕ} (hxu : x ≤ u) : gap h x ≤ gap h u := by unfold gap; gcongr

theorem cube_lt_gap {h x : ℕ} (hh : 0 < h) (hx : 0 < x) : h ^ 3 < gap h x := by
  unfold gap; nlinarith [Nat.mul_pos hx hh, Nat.mul_pos (Nat.mul_pos hx hh) hh]

theorem three_sq_le_gap {h x : ℕ} (hh : 0 < h) : 3 * x ^ 2 ≤ gap h x := by
  unfold gap; nlinarith [Nat.zero_le (3 * x * h + h * h)]

/-- A pair `x < y` with `y³ = x³ + D` has step `y − x`. -/
theorem rep_of_pair {x y D : ℕ} (hxy : x < y) (he : y ^ 3 = x ^ 3 + D) :
    0 < y - x ∧ gap (y - x) x = D := by
  obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, by omega⟩
  rw [cube_add_step] at he
  rw [Nat.add_sub_cancel_left]
  exact ⟨by omega, by omega⟩

/-! ## The sparse enumeration -/

/-- A pair, tagged with its gap. -/
structure Tag where
  D : ℕ
  h : ℕ
  x : ℕ

/-- The pairs `(x, h), (x + 1, h), …` while the gap stays below `L`, for at most `n` starts. -/
def run (L h : ℕ) : ℕ → ℕ → List Tag
  | 0, _ => []
  | n + 1, x => if gap h x < L then ⟨gap h x, h, x⟩ :: run L h n (x + 1) else []

/-- Bisection for the first start in `[lo, hi]` whose gap reaches `a`.  Never trusted: see
`startsOk`. -/
def firstStart (a h : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | n + 1, lo, hi =>
    if hi ≤ lo then hi
    else if a ≤ gap h ((lo + hi) / 2) then firstStart a h n lo ((lo + hi) / 2)
    else firstStart a h n ((lo + hi) / 2 + 1) hi

def start (a h X : ℕ) : ℕ := firstStart a h 64 1 X

/-- No start before `start a h X` has a gap of at least `a`. -/
def startsOk (a H X : ℕ) : Bool :=
  (List.range' 1 (H - 1)).all fun h => decide (start a h X ≤ 1 ∨ gap h (start a h X - 1) < a)

/-- One run per step `1 ≤ h < H` with gaps in `[a, b)`, each with at most `X` starts. -/
def runs (a b H X : ℕ) : List (List Tag) :=
  (List.range' 1 (H - 1)).map fun h => run b h X (start a h X)

/-- Merge by gap; when the fuel runs out the rest is appended unmerged. -/
def merge : ℕ → List Tag → List Tag → List Tag
  | 0, l, l' => l ++ l'
  | _ + 1, [], l' => l'
  | _ + 1, a :: l, [] => a :: l
  | n + 1, a :: l, b :: l' =>
    if a.D ≤ b.D then a :: merge n l (b :: l') else b :: merge n (a :: l) l'

def mergePairs (F : ℕ) : List (List Tag) → List (List Tag)
  | l :: l' :: ls => merge F l l' :: mergePairs F ls
  | [l] => [l]
  | [] => []

def mergeRounds (F : ℕ) : ℕ → List (List Tag) → List Tag
  | 0, ls => ls.flatten
  | n + 1, ls => mergeRounds F n (mergePairs F ls)

/-- Maximal runs of equal gaps, as `(gap, [(step, start)])`, prepended to `acc`; for a list sorted
by gap the keys come out decreasing.  Tail recursive, so long lists stay within kernel depth. -/
def groupRuns : List Tag → List (ℕ × List (ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ))
  | [], acc => acc
  | a :: l, [] => groupRuns l [(a.D, [(a.h, a.x)])]
  | a :: l, g :: acc =>
    if a.D = g.1 then groupRuns l ((g.1, (a.h, a.x) :: g.2) :: acc)
    else groupRuns l ((a.D, [(a.h, a.x)]) :: g :: acc)

/-- Some perpendicular gap between sorted starts `a < b < c` is below `L` and not in `triples`. -/
abbrev PerpExcluded (L : ℕ) (triples : List ℕ) (a b c : ℕ) : Prop :=
  (b ^ 3 - a ^ 3 < L ∧ b ^ 3 - a ^ 3 ∉ triples) ∨ (c ^ 3 - a ^ 3 < L ∧ c ^ 3 - a ^ 3 ∉ triples) ∨
    (c ^ 3 - b ^ 3 < L ∧ c ^ 3 - b ^ 3 ∉ triples)

/-- Three members `(step, start)` of a group with increasing starts: the gap is listed and the
starts pass the perpendicular test or the third-column test. -/
def groupOk (L : ℕ) (triples : List ℕ) (g : ℕ × List (ℕ × ℕ)) : Bool :=
  g.2.all fun m1 => g.2.all fun m2 => !decide (m1.2 < m2.2) || g.2.all fun m3 =>
    !decide (m2.2 < m3.2) || (decide (g.1 ∈ triples) &&
      (decide (PerpExcluded L triples m1.2 m2.2 m3.2) ||
        thirdExcluded m1.2 (m1.2 + m1.1) m2.2 m3.2))

/-- Every group passes `groupOk` and the keys strictly decrease. -/
def checkGroups (L : ℕ) (triples : List ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | g :: gs =>
    groupOk L triples g && (match gs with | [] => true | g' :: _ => decide (g'.1 < g.1)) &&
      checkGroups L triples gs

/-- The groups of the piece `[a, b)`. -/
def pieceGroups (H X F R a b : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  groupRuns (mergeRounds F R (runs a b H X)) []

def pieceOk (L : ℕ) (triples : List ℕ) (H X F R a b : ℕ) : Bool :=
  startsOk a H X && checkGroups L triples (pieceGroups H X F R a b)

/-! ### Membership through the pipeline -/

theorem mem_run {L h : ℕ} : ∀ {n x u}, x ≤ u → u < x + n → gap h u < L →
    (⟨gap h u, h, u⟩ : Tag) ∈ run L h n x := by
  intro n
  induction n with
  | zero => intro x u h1 h2 _; omega
  | succ n ih =>
    intro x u h1 h2 h3
    simp only [run]
    split_ifs with c
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hlt (by omega) h3)
    · have := gap_le_gap (h := h) h1; omega

theorem mem_merge {t : Tag} : ∀ {n l l'}, t ∈ l ∨ t ∈ l' → t ∈ merge n l l' := by
  intro n
  induction n with
  | zero => intro l l' h; simpa [merge] using h
  | succ n ih =>
    intro l l' h
    match l, l', h with
    | [], l', h => simpa [merge] using h
    | a :: l, [], h => simpa [merge] using h
    | a :: l, b :: l', h =>
      simp only [merge]
      split_ifs
      · rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (Or.inl h))
        · exact List.mem_cons_of_mem _ (ih (Or.inr h))
      · rcases h with h | h
        · exact List.mem_cons_of_mem _ (ih (Or.inl h))
        · rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (Or.inr h))

theorem mem_mergePairs {F : ℕ} {t : Tag} :
    ∀ {ls : List (List Tag)}, t ∈ ls.flatten → t ∈ (mergePairs F ls).flatten
  | l :: l' :: ls, h => by
    simp only [mergePairs, List.flatten_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (mem_merge (Or.inl h))
    · exact Or.inl (mem_merge (Or.inr h))
    · exact Or.inr (mem_mergePairs h)
  | [_], h => by simpa [mergePairs] using h
  | [], h => by simp at h

theorem mem_mergeRounds {F : ℕ} {t : Tag} :
    ∀ {n} {ls : List (List Tag)}, t ∈ ls.flatten → t ∈ mergeRounds F n ls
  | 0, _, h => h
  | n + 1, _, h => mem_mergeRounds (n := n) (mem_mergePairs h)

/-- A pair recorded under its gap in one of the groups. -/
def Recorded (G : List (ℕ × List (ℕ × ℕ))) (t : Tag) : Prop := ∃ g ∈ G, g.1 = t.D ∧ (t.h, t.x) ∈ g.2

theorem mem_groupRuns {t : Tag} :
    ∀ {l : List Tag} {acc}, t ∈ l ∨ Recorded acc t → Recorded (groupRuns l acc) t
  | [], _, h => by simpa [groupRuns] using h
  | a :: l, [], h => by
    rw [groupRuns]
    apply mem_groupRuns
    rcases h with h | ⟨g, hg, -⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨_, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩
      · exact Or.inl h
    · simp at hg
  | a :: l, g :: acc, h => by
    rw [groupRuns]
    split_ifs with c <;> apply mem_groupRuns
    · rcases h with h | ⟨g', hg', k, m⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨_, List.mem_cons_self, c.symm, List.mem_cons_self⟩
        · exact Or.inl h
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact Or.inr ⟨_, List.mem_cons_self, k, List.mem_cons_of_mem _ m⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', k, m⟩
    · rcases h with h | ⟨g', hg', k, m⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨_, List.mem_cons_self, rfl, List.mem_singleton_self _⟩
        · exact Or.inl h
      · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', k, m⟩

theorem checkGroups_cons {L : ℕ} {triples : List ℕ} {g : ℕ × List (ℕ × ℕ)} {gs} :
    checkGroups L triples (g :: gs) = (groupOk L triples g &&
      (match gs with | [] => true | g' :: _ => decide (g'.1 < g.1)) &&
        checkGroups L triples gs) := rfl

theorem checkGroups_head {L : ℕ} {triples : List ℕ} :
    ∀ {g : ℕ × List (ℕ × ℕ)} {gs}, checkGroups L triples (g :: gs) = true →
      ∀ g' ∈ gs, g'.1 < g.1
  | _, [], _ => by simp
  | g, g₁ :: gs, hc => by
    rw [checkGroups_cons] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, hrest⟩ := hc
    have ih := checkGroups_head hrest
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact hlt
    · exact (ih g' hg').trans hlt

theorem checkGroups_spec {L : ℕ} {triples : List ℕ} :
    ∀ {G : List (ℕ × List (ℕ × ℕ))}, checkGroups L triples G = true →
      (∀ g ∈ G, groupOk L triples g = true) ∧ ∀ g ∈ G, ∀ g' ∈ G, g.1 = g'.1 → g = g'
  | [], _ => by simp
  | g :: gs, hc => by
    have hh := checkGroups_head hc
    rw [checkGroups_cons] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hg, -⟩, hrest⟩ := hc
    obtain ⟨ih1, ih2⟩ := checkGroups_spec hrest
    refine ⟨fun g' hg' => ?_, fun a ha b hb hab => ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hg
      · exact ih1 g' hg'
    · rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
      · rw [h1, h2]
      · rw [h1] at hab; exact absurd hab.symm (hh b h2).ne
      · rw [h2] at hab; exact absurd hab (hh a h1).ne
      · exact ih2 a h1 b h2 hab

theorem groupOk_spec {L : ℕ} {triples : List ℕ} {g : ℕ × List (ℕ × ℕ)}
    (hg : groupOk L triples g = true) {m1 m2 m3 : ℕ × ℕ} (h1 : m1 ∈ g.2) (h2 : m2 ∈ g.2)
    (h3 : m3 ∈ g.2) (o1 : m1.2 < m2.2) (o2 : m2.2 < m3.2) :
    g.1 ∈ triples ∧ (PerpExcluded L triples m1.2 m2.2 m3.2 ∨
      thirdExcluded m1.2 (m1.2 + m1.1) m2.2 m3.2 = true) := by
  simp only [groupOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hg
  rcases hg m1 h1 m2 h2 with h | h
  · exact absurd o1 h
  · rcases h m3 h3 with h | h
    · exact absurd o2 h
    · exact h

/-! ### Witnesses for the listed triple gaps -/
/-! ### Witnesses for the listed triple gaps -/

/-- Three explicit pairs `xᵢ < yᵢ` with `yᵢ³ = xᵢ³ + D` and increasing starts. -/
structure Witness where
  D : ℕ
  x0 : ℕ
  y0 : ℕ
  x1 : ℕ
  y1 : ℕ
  x2 : ℕ
  y2 : ℕ

def Witness.ok (w : Witness) : Prop :=
  0 < w.x0 ∧ w.x0 < w.x1 ∧ w.x1 < w.x2 ∧ w.x0 < w.y0 ∧ w.x1 < w.y1 ∧ w.x2 < w.y2 ∧
    w.y0 ^ 3 = w.x0 ^ 3 + w.D ∧ w.y1 ^ 3 = w.x1 ^ 3 + w.D ∧ w.y2 ^ 3 = w.x2 ^ 3 + w.D

instance (w : Witness) : Decidable w.ok := by unfold Witness.ok; infer_instance

theorem Witness.threeStarts {w : Witness} (hw : w.ok) : ThreeStarts w.D := by
  obtain ⟨p, a, b, c0, c1, c2, e0, e1, e2⟩ := hw
  refine ⟨![w.x0, w.x1, w.x2], ![w.y0, w.y1, w.y2],
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simpa, fun t => ?_⟩
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    exact ⟨by omega, by assumption, by assumption⟩

/-! ## Certificates -/

/-- Consecutive cuts cover every `D` from the first cut up to the last. -/
theorem exists_piece {D : ℕ} : ∀ {c : ℕ} {cs : List ℕ} {e : ℕ}, c ≤ D →
    (c :: cs).getLast? = some e → D < e → ∃ p ∈ (c :: cs).zip cs, p.1 ≤ D ∧ D < p.2
  | c, [], e, hc, he, hD => by
    simp at he
    omega
  | c, c' :: cs, e, hc, he, hD => by
    by_cases h : D < c'
    · exact ⟨(c, c'), by simp, hc, h⟩
    · obtain ⟨p, hp, h1, h2⟩ := exists_piece (c := c') (cs := cs) (by omega)
        (by simpa [List.getLast?_cons_cons] using he) hD
      exact ⟨p, by simp [hp], h1, h2⟩

/-- Finite data for the cutoff `L`; the Prop fields are closed kernel computations, one
declaration per piece of `cuts`. -/
structure Certificate (L : ℕ) where
  steps : ℕ
  starts : ℕ
  fuel : ℕ
  rounds : ℕ
  triples : List ℕ
  witnesses : List Witness
  cuts : List ℕ
  steps_cube : L ≤ steps ^ 3
  starts_sq : L ≤ 3 * starts ^ 2
  cuts_head : cuts.head? = some 0
  cuts_last : cuts.getLast? = some L
  pieces : ∀ p ∈ cuts.zip cuts.tail, pieceOk L triples steps starts fuel rounds p.1 p.2 = true
  realized : ∀ D ∈ triples, ∃ w ∈ witnesses, w.D = D ∧ w.ok

namespace Certificate

variable {L : ℕ} (c : Certificate L)

theorem piece_of_lt {D : ℕ} (hD : D < L) : ∃ p ∈ c.cuts.zip c.cuts.tail, p.1 ≤ D ∧ D < p.2 := by
  have h0 := c.cuts_head
  have hL := c.cuts_last
  obtain ⟨c0, cs, hc⟩ : ∃ c0 cs, c.cuts = c0 :: cs := by
    cases hcs : c.cuts with
    | nil => rw [hcs] at h0; simp at h0
    | cons c0 cs => exact ⟨c0, cs, rfl⟩
  rw [hc] at h0 hL ⊢
  obtain rfl : c0 = 0 := by simpa using h0
  exact exists_piece (Nat.zero_le D) hL hD

/-- Every pair with gap in a piece `[a, b)` is recorded under its gap in that piece. -/
theorem group_of_pair {a b : ℕ} (hp : (a, b) ∈ c.cuts.zip c.cuts.tail) {h u : ℕ} (hh : 0 < h)
    (hu : 0 < u) (ha : a ≤ gap h u) (hb : gap h u < b) (hL : gap h u < L) :
    Recorded (pieceGroups c.steps c.starts c.fuel c.rounds a b) ⟨gap h u, h, u⟩ := by
  have hs : h < c.steps := by
    have h1 := cube_lt_gap hh hu
    have h2 := c.steps_cube
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hx : u < c.starts := by
    have h1 := three_sq_le_gap (x := u) hh
    have h2 := c.starts_sq
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  have hok := c.pieces _ hp
  simp only [pieceOk, Bool.and_eq_true] at hok
  have hmem : h ∈ List.range' 1 (c.steps - 1) := List.mem_range'_1.mpr ⟨hh, by omega⟩
  have hst := of_decide_eq_true (List.all_eq_true.mp hok.1 h hmem)
  have hsu : start a h c.starts ≤ u := by
    rcases hst with hst | hst
    · omega
    · by_contra hcon
      have := gap_le_gap (h := h) (show u ≤ start a h c.starts - 1 by omega)
      omega
  refine mem_groupRuns (Or.inl (mem_mergeRounds ?_))
  rw [runs, List.mem_flatten]
  exact ⟨_, List.mem_map_of_mem hmem, mem_run hsu (by omega) hb⟩

/-- Three increasing starts of a gap below `L`: the gap is listed and the starts pass the
perpendicular or the third-column test. -/
theorem triple_of_starts {D : ℕ} (hD : D < L) {x y : Fin 3 → ℕ} (hx : StrictMono x)
    (h : ∀ t, 0 < x t ∧ x t < y t ∧ (y t) ^ 3 = (x t) ^ 3 + D) :
    D ∈ c.triples ∧ (PerpExcluded L c.triples (x 0) (x 1) (x 2) ∨
      thirdExcluded (x 0) (x 0 + (y 0 - x 0)) (x 1) (x 2) = true) := by
  obtain ⟨⟨a, b⟩, hp, ha, hb⟩ := c.piece_of_lt hD
  have hok := c.pieces _ hp
  simp only [pieceOk, Bool.and_eq_true] at hok
  obtain ⟨hok, huniq⟩ := checkGroups_spec hok.2
  have grp (t : Fin 3) : ∃ g ∈ pieceGroups c.steps c.starts c.fuel c.rounds a b,
      g.1 = D ∧ (y t - x t, x t) ∈ g.2 := by
    obtain ⟨p, l, e⟩ := h t
    obtain ⟨q, g⟩ := rep_of_pair l e
    have := c.group_of_pair hp (h := y t - x t) (u := x t) q p (by omega) (by omega) (by omega)
    exact g ▸ this
  obtain ⟨g0, m0, k0, r0⟩ := grp 0
  obtain ⟨g1, m1, k1, r1⟩ := grp 1
  obtain ⟨g2, m2, k2, r2⟩ := grp 2
  obtain rfl := huniq g0 m0 g1 m1 (k0.trans k1.symm)
  obtain rfl := huniq g0 m0 g2 m2 (k0.trans k2.symm)
  have := groupOk_spec (hok g0 m0) r0 r1 r2 (hx (by decide)) (hx (by decide))
  exact k0 ▸ this

theorem mem_triples {D : ℕ} (hD : D < L) (hs : ThreeStarts D) : D ∈ c.triples := by
  obtain ⟨x, y, hx, h⟩ := hs
  exact (c.triple_of_starts hD hx h).1

theorem threeStarts_of_mem {D : ℕ} (hD : D ∈ c.triples) : ThreeStarts D := by
  obtain ⟨w, -, rfl, hw⟩ := c.realized D hD
  exact Witness.threeStarts hw

/-- Exact list of the gaps below `L` with three increasing starts. -/
theorem threeStarts_iff {D : ℕ} (hD : D < L) : ThreeStarts D ↔ D ∈ c.triples :=
  ⟨c.mem_triples hD, c.threeStarts_of_mem⟩

include c in
/-- Every axial cube gap of a sorted root grid is at least `L`. -/
theorem axial_gap_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i j k : Fin 3) (hjk : j < k) :
    (L : ℤ) ≤ g i k ^ 3 - g i j ^ 3 ∧ (L : ℤ) ≤ g k i ^ 3 - g j i ^ 3 := by
  have oneAxis {f : Grid ℤ} (hf : SortedRootGrid f) : (L : ℤ) ≤ f i k ^ 3 - f i j ^ 3 := by
    by_contra hlt
    obtain ⟨x, y, z, hx, pairs, hp, z0, z01, zx, zy, e1, e2⟩ := grid_columns hf i j k hjk
    have hpos := square_lt_cube_gap (hf.2.1 i j) (hf.2.2.1 i hjk)
    have hsq := sq_nonneg (f i k)
    rcases (c.triple_of_starts (by omega) hx pairs).2 with
      (⟨lt, nm⟩ | ⟨lt, nm⟩ | ⟨lt, nm⟩) | ht
    · exact nm (c.mem_triples lt (hp 0 1 (by decide)))
    · exact nm (c.mem_triples lt (hp 0 2 (by decide)))
    · exact nm (c.mem_triples lt (hp 1 2 (by decide)))
    · have hy := (pairs 0).2.1
      rcases thirdExcluded_spec ht z0 z01 e1 e2 with h | h
      · exact zx h
      · exact zy (by omega)
  exact ⟨oneAxis hg, oneAxis (transpose_grid hg)⟩

end Certificate
/-! ## The cutoff `10000000` -/

def tripleGaps : List ℕ := [3367, 26936, 90909, 152551, 205352, 215488, 420875, 622232, 625177, 727272, 754299, 757701, 845208, 1147627, 1154881, 1220408, 1642816, 1723904, 2113921, 2454543, 2741256, 3056473, 3367000, 3442887, 3492125, 4118877, 4481477, 4977856, 5001416, 5544504, 5818176, 6017193, 6034392, 6061608, 6761664, 7069888, 7397299, 8368568, 9181016, 9239048, 9572472, 9763264]

def tripleWitnesses : List Witness := [
  ⟨3367, 2, 15, 9, 16, 33, 34⟩,
  ⟨26936, 4, 30, 18, 32, 66, 68⟩,
  ⟨90909, 6, 45, 27, 48, 99, 102⟩,
  ⟨152551, 17, 54, 24, 55, 225, 226⟩,
  ⟨205352, 3, 59, 22, 60, 184, 186⟩,
  ⟨215488, 8, 60, 36, 64, 132, 136⟩,
  ⟨420875, 10, 75, 45, 80, 165, 170⟩,
  ⟨622232, 24, 86, 76, 102, 157, 165⟩,
  ⟨625177, 47, 90, 66, 97, 456, 457⟩,
  ⟨727272, 12, 90, 54, 96, 198, 204⟩,
  ⟨754299, 29, 92, 60, 99, 288, 291⟩,
  ⟨757701, 36, 93, 99, 120, 163, 172⟩,
  ⟨845208, 23, 95, 60, 102, 116, 134⟩,
  ⟨1147627, 72, 115, 165, 178, 618, 619⟩,
  ⟨1154881, 14, 105, 63, 112, 231, 238⟩,
  ⟨1220408, 34, 108, 48, 110, 450, 452⟩,
  ⟨1642816, 6, 118, 44, 120, 368, 372⟩,
  ⟨1723904, 16, 120, 72, 128, 264, 272⟩,
  ⟨2113921, 32, 129, 135, 166, 183, 202⟩,
  ⟨2454543, 18, 135, 81, 144, 297, 306⟩,
  ⟨2741256, 14, 140, 126, 168, 183, 207⟩,
  ⟨3056473, 119, 168, 222, 241, 378, 385⟩,
  ⟨3367000, 20, 150, 90, 160, 330, 340⟩,
  ⟨3442887, 4, 151, 41, 152, 617, 620⟩,
  ⟨3492125, 27, 152, 100, 165, 480, 485⟩,
  ⟨4118877, 51, 162, 72, 165, 115, 178⟩,
  ⟨4481477, 22, 165, 99, 176, 363, 374⟩,
  ⟨4977856, 48, 172, 152, 204, 314, 330⟩,
  ⟨5001416, 94, 180, 132, 194, 912, 914⟩,
  ⟨5544504, 9, 177, 66, 180, 552, 558⟩,
  ⟨5818176, 24, 180, 108, 192, 396, 408⟩,
  ⟨6017193, 68, 185, 146, 209, 207, 246⟩,
  ⟨6034392, 58, 184, 120, 198, 576, 582⟩,
  ⟨6061608, 72, 186, 198, 240, 326, 344⟩,
  ⟨6761664, 46, 190, 120, 204, 232, 268⟩,
  ⟨7069888, 20, 192, 159, 223, 276, 304⟩,
  ⟨7397299, 26, 195, 117, 208, 429, 442⟩,
  ⟨8368568, 72, 206, 109, 213, 1180, 1182⟩,
  ⟨9181016, 144, 230, 330, 356, 1236, 1238⟩,
  ⟨9239048, 28, 210, 126, 224, 462, 476⟩,
  ⟨9572472, 45, 213, 162, 240, 412, 430⟩,
  ⟨9763264, 68, 216, 96, 220, 900, 904⟩
]

def cuts : List ℕ := [0, 477280, 1310849, 2368710, 3612520, 5006771, 6546447, 8216829, 10000000]

theorem piece0 : pieceOk 10000000 tripleGaps 216 1826 4778 8 0 477280 = true := by
  decide +kernel

theorem piece1 : pieceOk 10000000 tripleGaps 216 1826 4778 8 477280 1310849 = true := by
  decide +kernel

theorem piece2 : pieceOk 10000000 tripleGaps 216 1826 4778 8 1310849 2368710 = true := by
  decide +kernel

theorem piece3 : pieceOk 10000000 tripleGaps 216 1826 4778 8 2368710 3612520 = true := by
  decide +kernel

theorem piece4 : pieceOk 10000000 tripleGaps 216 1826 4778 8 3612520 5006771 = true := by
  decide +kernel

theorem piece5 : pieceOk 10000000 tripleGaps 216 1826 4778 8 5006771 6546447 = true := by
  decide +kernel

theorem piece6 : pieceOk 10000000 tripleGaps 216 1826 4778 8 6546447 8216829 = true := by
  decide +kernel

theorem piece7 : pieceOk 10000000 tripleGaps 216 1826 4778 8 8216829 10000000 = true := by
  decide +kernel

theorem pieces_ok : ∀ p ∈ cuts.zip cuts.tail, pieceOk 10000000 tripleGaps 216 1826 4778 8 p.1 p.2 = true := by
  intro p hp
  simp only [cuts, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [piece0, piece1, piece2, piece3, piece4, piece5, piece6, piece7]

theorem witnesses_ok : ∀ D ∈ tripleGaps, ∃ w ∈ tripleWitnesses, w.D = D ∧ w.ok := by
  decide +kernel

def certificate : Certificate 10000000 where
  steps := 216
  starts := 1826
  fuel := 4778
  rounds := 8
  triples := tripleGaps
  witnesses := tripleWitnesses
  cuts := cuts
  steps_cube := by decide
  starts_sq := by decide
  cuts_head := rfl
  cuts_last := rfl
  pieces := pieces_ok
  realized := witnesses_ok

/-- Exactly the 42 listed gaps below `10000000` have three increasing starts. -/
theorem threeStarts_below_iff {D : ℕ} (hD : D < 10000000) : ThreeStarts D ↔ D ∈ tripleGaps :=
  certificate.threeStarts_iff hD

theorem tripleGaps_length : tripleGaps.length = 42 := rfl

/-- Every axial cube gap of a sorted root grid is at least `10000000`, on both axes. -/
theorem axial_gap_ge {g : Grid ℤ} (hg : SortedRootGrid g) (i j k : Fin 3) (hjk : j < k) :
    10000000 ≤ g i k ^ 3 - g i j ^ 3 ∧ 10000000 ≤ g k i ^ 3 - g j i ^ 3 := by
  exact_mod_cast certificate.axial_gap_bound hg i j k hjk

/-- The perpendicular test alone fails for one start triple of each of `1147627`, `4118877` and
`9181016`; those groups pass through `thirdExcluded` instead. -/
theorem perp_fails : ¬ PerpExcluded 10000000 tripleGaps 72 165 618 ∧
    ¬ PerpExcluded 10000000 tripleGaps 72 115 675 ∧
    ¬ PerpExcluded 10000000 tripleGaps 144 330 1236 := by
  decide

#print axioms Certificate.threeStarts_iff
#print axioms Certificate.axial_gap_bound
#print axioms pieces_ok
#print axioms witnesses_ok
#print axioms threeStarts_below_iff
#print axioms axial_gap_ge

end OMA.SemiMagicCubes.SparseGapCompletion

/-! ## Status (2026-11-30)

Checked with the README module recipe (Lean 4.33.1, formal-conjectures 9097e2f9,
AxialGapSearch.lean sha256 63ab773e…, ResearchClaims.lean 63c99e0e…): exit 0, this module about
61 s wall; each of the eight `piece` declarations takes about 17 s of kernel time, and the peak RSS
stays about 1.1 GiB above a bare `import Mathlib` file.  No `sorry`, `native_decide` or new axioms;
the reports list only `propext`, `Classical.choice` and `Quot.sound`.

Proved: `axial_gap_ge` (every axial gap of a sorted root grid is at least `10^7`, both axes) and
`threeStarts_below_iff` with `tripleGaps_length` (exactly 42 gaps below `10^7` have three
increasing starts).  `perp_fails` records where the third-column test is needed.  Nothing is
claimed about cutoffs above `10^7`.

Numerical exploration, not a theorem (`sparse_gap_completion.log`): up to `3·10^7` every start
triple of every gap with three pairs passes the perpendicular or the third-column test, with no
surviving third column.
-/

