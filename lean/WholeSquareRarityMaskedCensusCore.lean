import Mathlib

/-! Core roster from the bounded paired census and exact arithmetic for spacing on the visible mask.
The core construction is carried over from `WholeSquareRarityCalibrationSupport` with no seed dependencies. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

open Set

def cube (n : ℕ) : ℕ := n ^ 3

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

def Core.vertical (k : Core) := cube k.d - cube k.a
def Core.horizontal (k : Core) := cube k.b - cube k.a
def Core.content (k : Core) := (k.a.gcd k.b).gcd (k.d.gcd k.e)

private theorem cube_mono : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

noncomputable def root (n : ℕ) : ℝ := (n : ℝ)^(1/3:ℝ)

theorem root_pos {n : ℕ} (h : 0 < n) : 0 < root n :=
  Real.rpow_pos_of_pos (by exact_mod_cast h) _

theorem root_nonneg (n : ℕ) : 0 ≤ root n := Real.rpow_nonneg (by positivity) _

theorem root_cube (n : ℕ) : (root n)^3 = n := by
  unfold root
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
  norm_num

theorem root_mono : Monotone root := by
  intro m n h
  apply cube_mono.le_iff_le.mp
  rw [root_cube, root_cube]
  exact_mod_cast h

theorem root_of_cube (n : ℕ) : root (cube n) = n := by
  apply cube_mono.injective
  simp [root_cube, cube]

/-- Oriented spacing. This test involves two visible values only. -/
def apart (m n : ℕ) : Bool :=
  decide (27 * (m:ℤ) * (n:ℤ) ≤ ((n:ℤ) - (m:ℤ) - 1)^3)

theorem apart_spec (m n : ℕ) : apart m n = true ↔ root m+1 ≤ root n := by
  simp only [apart, decide_eq_true_eq]
  have e : (27:ℝ)*(m:ℝ)*(n:ℝ) = (3*root m*root n)^3 := by
    calc
      _ = 27*(root m)^3*(root n)^3 := by rw [root_cube, root_cube]
      _ = _ := by ring
  have cmp := cube_mono.le_iff_le (a := 3*root m*root n) (b := (n:ℝ)-(m:ℝ)-1)
  have f : (n:ℝ)-(m:ℝ)-1-3*root m*root n =
      (root n-root m-1) *
        ((root n)^2+(root m)^2+1+root n*root m+root n-root m) := by
    conv_lhs => rw [← root_cube n, ← root_cube m]
    ring
  have pp : 0 < (root n)^2+(root m)^2+1+root n*root m+root n-root m := by
    nlinarith [sq_nonneg (root m-1/2), sq_nonneg (root n),
      root_nonneg n, mul_nonneg (root_nonneg m) (root_nonneg n)]
  have hh : (27*(m:ℤ)*(n:ℤ) ≤ ((n:ℤ)-(m:ℤ)-1)^3) ↔
      (27*(m:ℝ)*(n:ℝ) ≤ ((n:ℝ)-(m:ℝ)-1)^3) := by exact_mod_cast Iff.rfl
  rw [hh, e, cmp, ← sub_nonneg, f, mul_comm, mul_nonneg_iff_right_nonneg_of_pos pp]
  constructor <;> intro h <;> linarith

theorem apart_cannot_both (m n : ℕ) :
    ¬ (apart m n = true ∧ apart n m = true) := by
  rw [apart_spec, apart_spec]
  rintro ⟨h,k⟩
  linarith

/-- Two visible positions are separated in either order. -/
def spaced (m n : ℕ) : Bool := apart m n || apart n m

theorem spaced_spec (m n : ℕ) :
    spaced m n = true ↔ 1 ≤ |root m-root n| := by
  simp only [spaced, Bool.or_eq_true, apart_spec, le_abs]
  constructor
  · rintro (h|h)
    · right
      linarith
    · left
      linarith
  · rintro (h|h)
    · right
      linarith
    · left
      linarith

#print axioms core_scope
#print axioms core_no_duplicates
#print axioms root_cube
#print axioms apart_spec
#print axioms spaced_spec

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus
