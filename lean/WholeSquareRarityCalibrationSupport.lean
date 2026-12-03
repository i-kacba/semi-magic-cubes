import WitnessFixedSum

/-! Bounded common exposure for two cube tests of one six-mark scaffold. -/
namespace OMA.WholeSquareRarityCalibration

def cube (n : ℕ) : ℕ := n ^ 3

private theorem cube_lt {a b : ℕ} (h : a < b) : cube a < cube b := by
  unfold cube
  gcongr

private theorem cube_le {a b : ℕ} (h : a ≤ b) : cube a ≤ cube b := by
  unfold cube
  gcongr

private def floorCube (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if cube mid ≤ n then floorCube n fuel mid hi else floorCube n fuel lo mid
    else lo

private theorem floor_spec (n fuel lo hi : ℕ) (hf : hi - lo ≤ fuel)
    (h₁ : cube lo ≤ n) (h₂ : n < cube hi) :
    cube (floorCube n fuel lo hi) ≤ n ∧ n < cube (floorCube n fuel lo hi + 1) := by
  have hlt : lo < hi := by
    by_contra! hle
    exact (not_lt_of_ge ((cube_le hle).trans h₁)) h₂
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    simp only [floorCube]
    by_cases h : lo + 1 < hi
    · rw [if_pos h]
      by_cases hm : cube ((lo + hi) / 2) ≤ n
      · rw [if_pos hm]
        exact ih _ _ (by omega) hm h₂ (by omega)
      · rw [if_neg hm]
        exact ih _ _ (by omega) h₁ (lt_of_not_ge hm) (by omega)
    · rw [if_neg h]
      have he : lo + 1 = hi := by omega
      exact ⟨h₁, he ▸ h₂⟩

def readRoot (box n : ℕ) : ℕ := floorCube n (box + 1) 0 (box + 1)

theorem read_root_exact {z n box : ℕ} (h : z ≤ box) (hn : cube z = n) :
    readRoot box n = z := by
  have hhi : n < cube (box + 1) := hn ▸ cube_lt (by omega)
  have spec := floor_spec n (box+1) 0 (box+1) (by omega) (Nat.zero_le n) hhi
  change cube (readRoot box n) ≤ n ∧ n < cube (readRoot box n + 1) at spec
  apply Nat.le_antisymm
  · by_contra! a
    exact (not_lt_of_ge spec.1) (hn ▸ (cube_lt a : cube z < cube (readRoot box n)))
  · by_contra! a
    have hh := cube_le (show readRoot box n + 1 ≤ z by omega)
    exact (not_lt_of_ge (hh.trans_eq hn)) spec.2

def cubeIn (box n : ℕ) : Bool :=
  let r := readRoot box n
  decide (0 < r ∧ r ≤ box ∧ cube r = n)

theorem cube_in_exact {box n : ℕ} :
    cubeIn box n = true ↔ ∃ z, 0 < z ∧ z ≤ box ∧ cube z = n := by
  simp only [cubeIn, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨z, hp, hb, he⟩
    rw [read_root_exact hb he]
    exact ⟨hp, hb, he⟩

structure Core where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

def Core.valid (R : ℕ) (k : Core) : Prop :=
  0 < k.a ∧ k.a < k.b ∧ k.b < k.d ∧ k.d < k.e ∧ k.e ≤ R ∧
  cube k.a + cube k.e = cube k.b + cube k.d

def roots (R : ℕ) : List ℕ := (List.range R).map (· + 1)

theorem mem_roots {r R : ℕ} : r ∈ roots R ↔ 0 < r ∧ r ≤ R := by
  simp only [roots, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨r-1, by omega, by omega⟩

theorem roots_nodup (R : ℕ) : (roots R).Nodup := by
  apply List.Nodup.map
  · intro m n h
    change m + 1 = n + 1 at h
    omega
  · exact List.nodup_range

private abbrev Pair := ℕ × ℕ
private def key (p : Pair) : ℕ := cube p.1 + cube p.2

private def pairs (R : ℕ) : List Pair :=
  (roots R).flatMap fun a => ((roots R).filter (a < ·)).map fun b => (a,b)

private theorem mem_pairs {p : Pair} {R : ℕ} :
    p ∈ pairs R ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R := by
  rcases p with ⟨a,b⟩
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_roots,
    Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ha, _, ⟨hb, hab⟩, rfl, rfl⟩
    omega
  · exact fun h => ⟨a, by omega, b, by omega, rfl, rfl⟩

private def combine (p q : Pair) : Option Core :=
  if p.1 < q.1 ∧ q.2 < p.2 then some ⟨p.1, q.1, q.2, p.2⟩
  else if q.1 < p.1 ∧ p.2 < q.2 then some ⟨q.1, p.1, p.2, q.2⟩
  else none

private def fromPairs : List Pair → List Core
  | [] => []
  | p :: ps => (ps.filter (key · == key p)).filterMap (combine p) ++ fromPairs ps

private theorem fromPairs_sound {ps : List Pair} {k : Core} {R : ℕ}
    (hp : ∀ p ∈ ps, p ∈ pairs R) (hk : k ∈ fromPairs ps) : k.valid R := by
  induction ps with
  | nil => simp [fromPairs] at hk
  | cons p ps ih =>
    rcases List.mem_append.mp hk with h | h
    · obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp h
      obtain ⟨hq, hkey⟩ := List.mem_filter.mp hq
      have hkey : key q = key p := beq_iff_eq.mp hkey
      have pvalid := mem_pairs.mp (hp p (by simp))
      have qvalid := mem_pairs.mp (hp q (by simp [hq]))
      unfold combine at hc
      split_ifs at hc with ho ho' <;> simp only [Option.some.injEq] at hc
      · subst k
        have := hkey.symm
        exact ⟨pvalid.1, ho.1, qvalid.2.1, ho.2, pvalid.2.2, this⟩
      · subst k
        exact ⟨qvalid.1, ho'.1, pvalid.2.1, ho'.2, qvalid.2.2, hkey⟩
    · exact ih (fun q hq => hp q (by simp [hq])) h

private theorem fromPairs_complete {ps : List Pair} {p q : Pair} {k : Core}
    (hp : p ∈ ps) (hq : q ∈ ps)
    (he : key p = key q) (hc : combine p q = some k) (hc' : combine q p = some k) :
    k ∈ fromPairs ps := by
  induction ps with
  | nil => simp at hp
  | cons r rs ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · simp [combine] at hc
      · exact List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨q, List.mem_filter.mpr ⟨hq', beq_iff_eq.mpr he.symm⟩, hc⟩)
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨p, List.mem_filter.mpr ⟨hp', beq_iff_eq.mpr he⟩, hc'⟩)
      · exact List.mem_append_right _ (ih hp' hq')

/-- Equal keys always follow the same branch. The leaf checks equality before combining pairs. -/
private def bucket : ℕ → ℕ → ℕ → List Pair → List Core
  | 0, _, _, ps => fromPairs ps
  | _+1, _, _, [] => []
  | _+1, _, _, [_] => []
  | fuel+1, start, span, p :: q :: ps =>
    let mid := start + span / 2
    let records := p :: q :: ps
    bucket fuel start (span / 2) (records.filter (key · < mid)) ++
    bucket fuel mid (span - span / 2) (records.filter (mid ≤ key ·))

private theorem bucket_sound {fuel start span R : ℕ} {ps : List Pair} {k : Core}
    (hp : ∀ p ∈ ps, p ∈ pairs R) (hk : k ∈ bucket fuel start span ps) : k.valid R := by
  induction fuel generalizing start span ps with
  | zero => exact fromPairs_sound hp hk
  | succ fuel ih =>
    rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩
    · simp [bucket] at hk
    · simp [bucket] at hk
    · rcases List.mem_append.mp hk with hl | hr
      · exact ih (fun p h => hp p (List.mem_filter.mp h).1) hl
      · exact ih (fun p h => hp p (List.mem_filter.mp h).1) hr

private theorem bucket_complete {fuel start span : ℕ} {ps : List Pair} {p q : Pair} {k : Core}
    (hp : p ∈ ps) (hq : q ∈ ps) (he : key p = key q)
    (hc : combine p q = some k) (hc' : combine q p = some k) :
    k ∈ bucket fuel start span ps := by
  induction fuel generalizing start span ps with
  | zero => exact fromPairs_complete hp hq he hc hc'
  | succ fuel ih =>
    rcases ps with _ | ⟨r, _ | ⟨s, ps⟩⟩
    · simp at hp
    · have hp' : p = r := by simpa using hp
      have hq' : q = r := by simpa using hq
      simp [hp', hq', combine] at hc
    · simp only [bucket, List.mem_append]
      by_cases h : key p < start + span / 2
      · left
        exact ih (List.mem_filter.mpr ⟨hp, decide_eq_true h⟩)
          (List.mem_filter.mpr ⟨hq, decide_eq_true (he ▸ h)⟩)
      · right
        exact ih (List.mem_filter.mpr ⟨hp, decide_eq_true (Nat.le_of_not_gt h)⟩)
          (List.mem_filter.mpr ⟨hq, decide_eq_true (he ▸ Nat.le_of_not_gt h)⟩)

def cores (R : ℕ) : List Core :=
  let span := 2 * cube R + 1
  (bucket (Nat.log2 span + 1) 0 span (pairs R)).dedup

theorem core_scope {R : ℕ} {k : Core} : k ∈ cores R ↔ k.valid R := by
  simp only [cores, List.mem_dedup]
  constructor
  · exact bucket_sound (fun _ h => h)
  · rintro ⟨ha, hab, hbd, hde, hR, he⟩
    apply bucket_complete (p := (k.a,k.e)) (q := (k.b,k.d))
    · exact mem_pairs.mpr ⟨ha, by omega, hR⟩
    · exact mem_pairs.mpr ⟨by omega, hbd, by omega⟩
    · exact he
    · simp [combine, hab, hde]
    · simp [combine, hab, hde, not_lt_of_ge hab.le, not_lt_of_ge hde.le]

theorem core_no_duplicates (R : ℕ) : (cores R).Nodup := by
  exact List.nodup_dedup _

end OMA.WholeSquareRarityCalibration

namespace OMA.WholeSquareRarityCalibration

def Core.vertical (k : Core) := cube k.d - cube k.a
def Core.horizontal (k : Core) := cube k.b - cube k.a
def Core.content (k : Core) := (k.a.gcd k.b).gcd (k.d.gcd k.e)

def mark (B : ℕ) (k : Core) (delta x : ℕ) (hit : Bool) : Bool :=
  let v := cube x
  let w := v + delta
  let values := [cube k.a, cube k.b, cube k.d, cube k.e]
  decide (w ≤ cube B) && !(values.contains v) && !(values.contains w) && (cubeIn B w == hit)

def clash (k : Core) (x y : ℕ) : Bool :=
  let c := cube x
  let g := cube y
  let t := c + k.vertical
  let u := g + k.horizontal
  decide (g = c ∨ g = t ∨ u = c ∨ u = t)

private def conflicts (B : ℕ) (k : Core) (x : ℕ) : List ℕ :=
  let c := cube x
  let t := c + k.vertical
  let D := k.horizontal
  ([c,t,c-D,t-D].filterMap fun n => if cubeIn B n then some (readRoot B n) else none).dedup

private theorem mem_conflicts {B : ℕ} {k : Core} {x y : ℕ} :
    y ∈ conflicts B k x ↔ y ∈ roots B ∧ clash k x y = true := by
  simp only [conflicts, List.mem_dedup, List.mem_filterMap]
  have hmatch (v : ℕ) : (if cubeIn B v then some (readRoot B v) else none) = some y ↔
      (0 < y ∧ y ≤ B ∧ cube y = v) := by
    constructor
    · intro h
      split_ifs at h with hc
      · cases h
        simpa only [cubeIn, decide_eq_true_eq] using hc
    · rintro ⟨hy, hB, he⟩
      rw [if_pos (cube_in_exact.mpr ⟨y,hy,hB,he⟩), read_root_exact hB he]
  simp_rw [hmatch]
  simp only [mem_roots, clash, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, hv, hp, hb, he⟩
    have hc : 0 < cube y := by unfold cube; positivity
    exact ⟨⟨hp,hb⟩, by rcases hv with a|a|a|a <;> omega⟩
  · rintro ⟨⟨hp,hb⟩, h⟩
    refine ⟨cube y, ?_, hp, hb, rfl⟩
    rcases h with a|a|a|a <;> omega

def markList (B : ℕ) (k : Core) (delta : ℕ) (hit : Bool) : List ℕ :=
  (roots B).filter (fun x => mark B k delta x hit)

private def leftBucket (B : ℕ) (k : Core) (g : ℕ) (hit : Bool) : List ℕ :=
  (markList B k k.vertical hit).filter (fun x => k.content.gcd x == g)

private def rightOK (B : ℕ) (k : Core) (primitive : Bool) (g : ℕ) (hit : Bool) (y : ℕ) : Bool :=
  mark B k k.horizontal y hit && (!primitive || (g.gcd y == 1))

private def classes (k : Core) (primitive : Bool) : List ℕ :=
  if primitive then List.range (k.content + 1) else [0]

private def lefts (B : ℕ) (k : Core) (primitive : Bool) (g : ℕ) (hit : Bool) : List ℕ :=
  if primitive then leftBucket B k g hit else markList B k k.vertical hit

def pairsAt (B : ℕ) (k : Core) (primitive ha hb : Bool) : List (ℕ × ℕ) :=
  if k.e ≤ B then
    (classes k primitive).flatMap fun g =>
      let ys := (roots B).filter (rightOK B k primitive g hb)
      (lefts B k primitive g ha).flatMap fun x =>
        (ys.filter (fun y => !(clash k x y))).map (fun y => (x,y))
  else []

/-- The population contains each marked six-cell array with the two specified closure flags. -/
theorem pair_scope {B R : ℕ} {k : Core} (h : k.valid R) {primitive ha hb : Bool} {x y : ℕ} :
    (x,y) ∈ pairsAt B k primitive ha hb ↔
      k.e ≤ B ∧ x ∈ roots B ∧ y ∈ roots B ∧
      mark B k k.vertical x ha = true ∧ mark B k k.horizontal y hb = true ∧
      clash k x y = false ∧ (primitive = true → (k.content.gcd x).gcd y = 1) := by
  have hcontent : 0 < k.content := by
    unfold Core.content
    exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ h.1)
  cases primitive <;> by_cases he : k.e ≤ B
  · simp [pairsAt, he, classes, lefts, markList, rightOK, and_assoc, and_left_comm, and_comm]
  · simp [pairsAt, he]
  · simp only [pairsAt, classes, if_true, lefts, leftBucket, markList, rightOK,
      Bool.not_true, Bool.false_or, List.mem_flatMap, List.mem_filter, List.mem_map,
      List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Prod.mk.injEq,
      true_implies, true_and, he]
    constructor
    · rintro ⟨g, -, a, ⟨⟨ha', hA⟩, hg⟩, b, ⟨⟨hb', hB, hgc⟩, hc⟩, rfl, rfl⟩
      exact ⟨ha', hb', hA, hB, hc, hg ▸ hgc⟩
    · rintro ⟨ha', hb', hA, hB, hc, hg⟩
      have hle : k.content.gcd x ≤ k.content := Nat.gcd_le_left x hcontent
      exact ⟨_, by omega, x, ⟨⟨ha', hA⟩, rfl⟩, y, ⟨⟨hb', hB, hg⟩, hc⟩, rfl, rfl⟩
  · simp [pairsAt, he]

private theorem filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter (fun x => !p x)).length = xs.length - (xs.filter p).length := by
  suffices hh : (xs.filter (fun x => !p x)).length + (xs.filter p).length = xs.length by omega
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem overlap_length (B : ℕ) (k : Core) (x : ℕ) (p : ℕ → Bool) :
    ((conflicts B k x).filter p).length = ((roots B).filter (fun y => p y && clash k x y)).length := by
  have h₁ : ((conflicts B k x).filter p).Nodup := (List.nodup_dedup _).filter _
  have h₂ : ((roots B).filter (fun y => p y && clash k x y)).Nodup := (roots_nodup B).filter _
  apply List.Perm.length_eq
  apply List.perm_ext_iff_of_nodup h₁ h₂ |>.mpr
  intro y
  simp only [List.mem_filter, mem_conflicts, Bool.and_eq_true]
  tauto

private theorem sum_const_sub {α : Type} (xs : List α) (n : ℕ) (f : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ n) :
    (xs.map f).sum ≤ xs.length * n ∧
    (xs.map (fun x => n - f x)).sum = xs.length * n - (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hb, he⟩ := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, he]
    omega

def pairCount (B : ℕ) (k : Core) (primitive ha hb : Bool) : ℕ :=
  if k.e ≤ B then
    ((classes k primitive).map fun g =>
      let p := rightOK B k primitive g hb
      let xs := lefts B k primitive g ha
      xs.length * ((roots B).filter p).length -
        (xs.map fun x => ((conflicts B k x).filter p).length).sum).sum
  else 0

theorem pair_count_exact (B : ℕ) (k : Core) (primitive ha hb : Bool) :
    pairCount B k primitive ha hb = (pairsAt B k primitive ha hb).length := by
  unfold pairCount pairsAt
  split_ifs with he
  · simp only [List.length_flatMap, List.length_map]
    congr 1
    apply List.map_congr_left
    intro g _
    let p := rightOK B k primitive g hb
    have hc (x : ℕ) : ((conflicts B k x).filter p).length =
        (((roots B).filter p).filter (clash k x)).length := by
      rw [overlap_length, List.filter_filter]
      simp only [Bool.and_comm (p _) _]
    rw [← (sum_const_sub (lefts B k primitive g ha) ((roots B).filter p).length
      (fun x => ((conflicts B k x).filter p).length)
      (fun x _ => by rw [hc]; exact List.length_filter_le _ _)).2]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [hc, filter_partition]
  · rfl

def population (R B : ℕ) (primitive ha hb : Bool) : List (Core × ℕ × ℕ) :=
  (cores R).flatMap fun k => (pairsAt B k primitive ha hb).map (fun p => (k,p))

def cumulative (R B : ℕ) (primitive ha hb : Bool) : ℕ :=
  ((cores R).map fun k => pairCount B k primitive ha hb).sum

theorem cumulative_exact (R B : ℕ) (primitive ha hb : Bool) :
    cumulative R B primitive ha hb = (population R B primitive ha hb).length := by
  simp [cumulative, population, List.length_flatMap, pair_count_exact]

def band (R lower upper : ℕ) (primitive ha hb : Bool) : ℕ :=
  cumulative R upper primitive ha hb - cumulative R lower primitive ha hb

theorem band_exact (R lower upper : ℕ) (primitive ha hb : Bool) :
    band R lower upper primitive ha hb =
      (population R upper primitive ha hb).length - (population R lower primitive ha hb).length := by
  simp [band, cumulative_exact]

#print axioms core_scope
#print axioms core_no_duplicates
#print axioms cube_in_exact
#print axioms pair_scope
#print axioms pair_count_exact
#print axioms cumulative_exact
#print axioms band_exact


/-- For each possible divisor, a bracket for the unique starting root, and the exact hits. -/
structure GapCertificate where
  stepCap : ℕ
  brackets : List (ℕ × ℕ)
  solutions : List (ℕ × ℕ)

def GapCertificate.checked (c : GapCertificate) (gap : ℕ) : Bool :=
  decide (0 < gap ∧ gap < cube (c.stepCap + 1)) &&
  OMA.WitnessFixedSum.checkDiff gap c.stepCap c.brackets c.solutions &&
  c.solutions.all (fun (large, small) => decide (0 < small ∧ cube large = cube small + gap))

theorem certified_difference {c : GapCertificate} {gap x y : ℕ} (h : c.checked gap = true) :
    (y,x) ∈ c.solutions ↔ 0 < x ∧ cube y = cube x + gap := by
  simp only [GapCertificate.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · intro hm
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.2 (y,x) hm
  · rintro ⟨hx, he⟩
    have hxy : x < y := by
      by_contra! hle
      have h' := cube_le hle
      omega
    exact OMA.WitnessFixedSum.diff_mem h.1.1.2 h.1.2 hx hxy he

structure CoreCertificate where
  core : Core
  vertical : GapCertificate
  horizontal : GapCertificate
  skew : GapCertificate

def CoreCertificate.checked (c : CoreCertificate) : Bool :=
  decide (c.core.horizontal < c.core.vertical) &&
  c.vertical.checked c.core.vertical && c.horizontal.checked c.core.horizontal &&
  c.skew.checked (c.core.vertical - c.core.horizontal)

private def forward (L : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  (L.filter (fun p => p.2 == x)).map Prod.fst

private def backward (L : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  (L.filter (fun p => p.1 == x)).map Prod.snd

private theorem mem_forward {L : List (ℕ × ℕ)} {x y : ℕ} : y ∈ forward L x ↔ (y,x) ∈ L := by
  simp only [forward, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, ha, rfl⟩
    obtain ⟨hm, he⟩ := ha
    dsimp at he
    subst x
    exact hm
  · intro h
    exact ⟨(y,x), ⟨h,rfl⟩, rfl⟩

private theorem mem_backward {L : List (ℕ × ℕ)} {x y : ℕ} : y ∈ backward L x ↔ (x,y) ∈ L := by
  simp only [backward, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, ha, rfl⟩
    obtain ⟨hm, he⟩ := ha
    dsimp at he
    subst x
    exact hm
  · intro h
    exact ⟨(x,y), ⟨h,rfl⟩, rfl⟩

private def sparseConflicts (B : ℕ) (c : CoreCertificate) (x : ℕ) : List ℕ :=
  ((x :: (forward c.vertical.solutions x ++ backward c.horizontal.solutions x ++
    forward c.skew.solutions x)).filter (fun y => decide (0 < y ∧ y ≤ B))).dedup

private theorem sparse_conflicts (B : ℕ) {c : CoreCertificate} (h : c.checked = true)
    {x : ℕ} (hx : 0 < x) : (sparseConflicts B c x).Perm (conflicts B c.core x) := by
  simp only [CoreCertificate.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ : (sparseConflicts B c x).Nodup := List.nodup_dedup _
  have h₂ : (conflicts B c.core x).Nodup := List.nodup_dedup _
  apply (List.perm_ext_iff_of_nodup h₁ h₂).mpr
  intro y
  rw [mem_conflicts]
  simp only [sparseConflicts, List.mem_dedup, List.mem_filter, List.mem_cons, List.mem_append,
    mem_forward, mem_backward, certified_difference h.1.1.2, certified_difference h.1.2,
    certified_difference h.2, mem_roots, clash, decide_eq_true_eq]
  have hinj : y = x ↔ cube y = cube x := by
    constructor
    · exact congrArg cube
    · intro he
      apply Nat.le_antisymm <;> by_contra! hl
      · exact (ne_of_lt (cube_lt hl)) he.symm
      · exact (ne_of_lt (cube_lt hl)) he
  rw [hinj]
  have hd := h.1.1.1
  omega

private def markSparse (B : ℕ) (k : Core) (delta x : ℕ) (cert : GapCertificate) (hit : Bool) : Bool :=
  let v := cube x
  let w := v + delta
  let values := [cube k.a, cube k.b, cube k.d, cube k.e]
  decide (w ≤ cube B) && !(values.contains v) && !(values.contains w) &&
    (cert.solutions.any (fun p => p.2 == x) == hit)

private theorem mark_sparse {c : GapCertificate} {B delta x : ℕ} (hit : Bool)
    (hc : c.checked delta = true) (hx : 0 < x) (k : Core) :
    markSparse B k delta x c hit = mark B k delta x hit := by
  unfold markSparse mark
  dsimp only
  by_cases h : cube x + delta ≤ cube B
  · have eq : c.solutions.any (fun p => p.2 == x) = cubeIn B (cube x + delta) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, beq_iff_eq, cube_in_exact]
      constructor
      · rintro ⟨⟨z,t⟩, hm, rfl⟩
        obtain ⟨_, hz⟩ := (certified_difference hc).mp hm
        change cube z = cube t + delta at hz
        change cube t + delta ≤ cube B at h
        have hzp : 0 < z := by
          have hh : cube 0 < cube t := cube_lt hx
          by_contra! hzero
          have hzz : z = 0 := by omega
          rw [hzz] at hz
          omega
        have hzb : z ≤ B := by
          by_contra! hlt
          have := cube_lt hlt
          omega
        exact ⟨z,hzp,hzb,hz⟩
      · rintro ⟨z,_,_,hz⟩
        exact ⟨(z,x),(certified_difference hc).mpr ⟨hx,hz⟩,rfl⟩
    rw [eq]
  · simp [h]

private theorem filter_agree {α : Type} {p q : α → Bool} (L : List α)
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.filter_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

def sparseCount (B : ℕ) (c : CoreCertificate) (primitive ha hb : Bool) : ℕ :=
  let k := c.core
  if k.e ≤ B then
    ((classes k primitive).map fun g =>
      let p := fun y => markSparse B k k.horizontal y c.horizontal hb && (!primitive || (g.gcd y == 1))
      let xs := (roots B).filter fun x => markSparse B k k.vertical x c.vertical ha &&
        (!primitive || (k.content.gcd x == g))
      xs.length * ((roots B).filter p).length -
        (xs.map fun x => ((sparseConflicts B c x).filter p).length).sum).sum
  else 0

theorem sparse_count_exact (B : ℕ) {c : CoreCertificate} (h : c.checked = true) (primitive ha hb : Bool) :
    sparseCount B c primitive ha hb = pairCount B c.core primitive ha hb := by
  have hchecked := h
  simp only [CoreCertificate.checked, Bool.and_eq_true, decide_eq_true_eq] at hchecked
  simp only [sparseCount, pairCount]
  split_ifs with he
  · congr 1
    apply List.map_congr_left
    intro g _
    let q := fun y => markSparse B c.core c.core.horizontal y c.horizontal hb && (!primitive || (g.gcd y == 1))
    let p := rightOK B c.core primitive g hb
    let xs := (roots B).filter fun x => markSparse B c.core c.core.vertical x c.vertical ha &&
      (!primitive || (c.core.content.gcd x == g))
    have hq (y : ℕ) (hy : y ∈ roots B) : q y = p y := by
      exact congrArg (· && (!primitive || (g.gcd y == 1)))
        (mark_sparse hb hchecked.1.2 (mem_roots.mp hy).1 _)
    have hxs : xs = lefts B c.core primitive g ha := by
      unfold xs
      calc
        _ = (roots B).filter (fun x => mark B c.core c.core.vertical x ha &&
            (!primitive || (c.core.content.gcd x == g))) := by
          apply filter_agree
          intro x hx
          rw [mark_sparse ha hchecked.1.1.2 (mem_roots.mp hx).1]
        _ = _ := by cases primitive <;> simp [lefts, leftBucket, markList, List.filter_filter, Bool.and_comm]
    change xs.length * ((roots B).filter q).length -
      (xs.map (fun x => ((sparseConflicts B c x).filter q).length)).sum = _
    rw [filter_agree _ hq, ← hxs]
    congr 2
    apply List.map_congr_left
    intro x hx
    have hx' : x ∈ roots B := (List.mem_filter.mp hx).1
    have hp := sparse_conflicts B h (mem_roots.mp hx').1
    rw [filter_agree (sparseConflicts B c x) (fun y hy =>
      hq y (mem_conflicts.mp (hp.mem_iff.mp hy)).1)]
    exact (hp.filter p).length_eq
  · rfl

#print axioms certified_difference
#print axioms sparse_count_exact

end OMA.WholeSquareRarityCalibration
