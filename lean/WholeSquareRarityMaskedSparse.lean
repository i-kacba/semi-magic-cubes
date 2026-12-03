import WholeSquareRarityMaskedCensus

/-! Hit schedules from the original visible-arm archive and sparse union counts.
The bracket test is carried over from WitnessFixedSum, without importing seed code. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus.Sparse
open OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

/-- `phi a h = 3h² + 3ah + a²`, so `(h + a)³ = h³ + a · phi a h`. -/
def phi (a h : ℕ) : ℕ := 3 * h ^ 2 + 3 * a * h + a ^ 2

theorem phi_strictMono (a : ℕ) {x y : ℕ} (hxy : x < y) : phi a x < phi a y := by
  unfold phi
  have h1 : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hxy (by norm_num)
  have h2 : a * x ≤ a * y := Nat.mul_le_mul_left a hxy.le
  nlinarith

theorem phi_mono (a : ℕ) {x y : ℕ} (hxy : x ≤ y) : phi a x ≤ phi a y := by
  rcases hxy.lt_or_eq with h | h
  · exact (phi_strictMono a h).le
  · rw [h]

/-- The test for one `a`: `a = 0`, or `a ∤ n`, or the certificate gives `hc` with
`phi a hc ≤ n / a < phi a (hc + 1)`, and if `phi a hc = n / a` and `hc > 0` then `(hc + a, hc) ∈ L`. -/
def checkOne (n : ℕ) (cert L : List (ℕ × ℕ)) (a : ℕ) : Bool :=
  a == 0 || n % a != 0 ||
    cert.any fun e => e.1 == a && phi a e.2 ≤ n / a && n / a < phi a (e.2 + 1) &&
      (phi a e.2 != n / a || e.2 == 0 || L.contains (e.2 + a, e.2))

/-- The test for every `a ≤ A`. -/
def checkDiff (n A : ℕ) (cert L : List (ℕ × ℕ)) : Bool :=
  (List.range (A + 1)).all (checkOne n cert L)

theorem diff_mem' {n A : ℕ} {cert L : List (ℕ × ℕ)} (hA : n < (A + 1) ^ 3)
    (hc : ∀ a ≤ A, checkOne n cert L a = true) {g h : ℕ} (hh : 0 < h) (hg : h < g)
    (heq : g ^ 3 = h ^ 3 + n) : (g, h) ∈ L := by
  obtain ⟨a, rfl⟩ : ∃ a, g = h + a := ⟨g - h, by omega⟩
  have ha : 0 < a := by omega
  have hn : n = a * phi a h := by
    unfold phi
    have : (h + a) ^ 3 = h ^ 3 + a * (3 * h ^ 2 + 3 * a * h + a ^ 2) := by ring
    linarith
  have hphi : a ^ 2 < phi a h := by unfold phi; nlinarith
  have hcube : a ^ 3 < (A + 1) ^ 3 := by
    have : a ^ 3 < n := by rw [hn]; nlinarith
    omega
  have haA : a ≤ A := by
    by_contra hcon
    have : (A + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hdiv : n / a = phi a h := by rw [hn, Nat.mul_div_cancel_left _ ha]
  have hmod : n % a = 0 := by rw [hn]; simp
  have hrow := hc a haA
  simp only [checkOne, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrow
  rcases hrow with (h0 | h1) | hany
  · omega
  · exact absurd hmod h1
  · obtain ⟨e, -, he⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.contains_iff_mem] at he
    obtain ⟨⟨⟨hea, hle⟩, hlt⟩, hfin⟩ := he
    rw [hdiv] at hle hlt
    have h_ge : e.2 ≤ h := by
      by_contra hcon
      exact absurd hle (not_le.mpr (phi_strictMono a (by omega)))
    have h_le : h ≤ e.2 := by
      by_contra hcon
      exact absurd hlt (not_lt.mpr (phi_mono a (by omega)))
    have hhe : e.2 = h := le_antisymm h_ge h_le
    rw [hhe, hdiv] at hfin
    rcases hfin with (hne | h0) | hmem
    · exact absurd rfl hne
    · omega
    · exact hmem

theorem diff_mem {n A : ℕ} {cert L : List (ℕ × ℕ)} (hA : n < (A + 1) ^ 3)
    (hc : checkDiff n A cert L = true) {g h : ℕ} (hh : 0 < h) (hg : h < g)
    (heq : g ^ 3 = h ^ 3 + n) : (g, h) ∈ L :=
  diff_mem' hA (fun a ha => List.all_eq_true.mp hc a (List.mem_range.mpr (by omega))) hh hg heq

structure GapCertificate where
  stepCap : ℕ
  brackets : List (ℕ × ℕ)
  solutions : List (ℕ × ℕ)

def GapCertificate.checked (c : GapCertificate) (gap : ℕ) : Bool :=
  decide (0 < gap ∧ gap < cube (c.stepCap + 1)) &&
  checkDiff gap c.stepCap c.brackets c.solutions &&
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
      have h' : cube y ≤ cube x := Nat.pow_le_pow_left hle 3
      omega
    exact diff_mem h.1.1.2 h.1.2 hx hxy he

structure Entry where
  core : Core
  vertical : GapCertificate
  horizontal : GapCertificate

def Entry.checked (c : Entry) : Bool :=
  c.vertical.checked c.core.vertical && c.horizontal.checked c.core.horizontal

/-- Only archived exact hits on a displayed arm within the visible cap. -/
def marks (c : GapCertificate) (B x : ℕ) : Bool :=
  c.solutions.any (fun p => decide (p.2 = x ∧ p.1 ≤ B))

theorem marks_true {c : GapCertificate} {delta B x : ℕ} (hc : c.checked delta = true)
    (hB : B ≤ 700) (hx : 0 < x) :
    marks c B x = hit B (cube x + delta) := by
  apply Bool.eq_iff_iff.mpr
  rw [hit_exact hB]
  simp only [marks, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,z⟩, hm, rfl,hy⟩
    have hz := (certified_difference hc).mp hm
    have hp : 0 < y := by
      have hh : 0 < cube z := by unfold cube; positivity
      by_contra! h
      have eq := hz.2
      rw [show y = 0 by omega, show cube 0 = 0 by decide] at eq
      omega
    exact ⟨y,hp,hy,hz.2⟩
  · rintro ⟨y,_,yb,hy⟩
    exact ⟨(y,x),(certified_difference hc).mpr ⟨hx,hy⟩,rfl,yb⟩

def possible (B : ℕ) (k : Core) (above delta : ℕ) (c : GapCertificate) : Bool :=
  c.solutions.any (fun p => decide (p.1 ≤ B) && armOK B k above delta p.2)

theorem required_possible {c : GapCertificate} {B k above delta x}
    (h : marks c B x = true) (ha : armOK B k above delta x = true) :
    possible B k above delta c = true := by
  simp only [marks,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨y,z⟩,hm,rfl,hy⟩ := h
  simpa only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,possible] using
    (show ∃ p ∈ c.solutions, p.1 ≤ B ∧ armOK B k above delta p.2 = true from
      ⟨(y,z),hm,hy,ha⟩)

def hitRights (B : ℕ) (e : Entry) (g : ℕ) : List ℕ :=
  (roots B).filter fun y =>
    armOK B e.core e.core.d e.core.horizontal y && decide (g.gcd y = 1) &&
      marks e.horizontal B y

theorem hitRights_eq {B : ℕ} {e : Entry} (hB : B ≤ 700) (he : e.checked = true) (g : ℕ) :
    hitRights B e g = rights8 B e.core g true := by
  unfold hitRights rights8
  apply List.filter_congr
  intro y hy
  have pair : e.vertical.checked e.core.vertical = true ∧
      e.horizontal.checked e.core.horizontal = true := by simpa [Entry.checked] using he
  have hc := pair.2
  rw [marks_true hc hB (mem_roots.mp hy).1]
  simp

/-- A union read uses the full interval count for a left hit. Otherwise it
reads only the short right-hit array. With neither eligible arm it skips the core. -/
def countUnion (B : ℕ) (e : Entry) (s : Region) : ℕ :=
  let k := e.core
  if possible B k k.b k.vertical e.vertical ||
      possible B k k.d k.horizontal e.horizontal then
    let xs := lefts8 B k
    (((xs.map (k.content.gcd ·)).dedup).map fun g =>
      let all := (rights8 B k g false).toArray
      let hs := (hitRights B e g).toArray
      (((xs.filter fun x => k.content.gcd x == g).map fun x =>
        let v := cube x
        let t := v + k.vertical
        if marks e.vertical B x then faceCount all k.horizontal v t s
        else scanFace hs k.horizontal v t s)).sum).sum
  else 0

private theorem tally_any (xs : List Counts) :
    (tally xs).anyHit = (xs.map Counts.anyHit).sum := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [tally,Counts.add] at ih ⊢; rw [ih]

private theorem ordered_right_aux (B : ℕ) (k : Core) (g : ℕ) (h : Bool) :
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
  · subst i; rfl
  · exact (ord i j ii jj lt).le

private theorem rights_cap_aux {B : ℕ} (hB : B ≤ 700) (k : Core) (g : ℕ) (h : Bool) :
    ((rights8 B k g h).toArray).size ≤ 701 := by
  simp only [List.size_toArray]
  unfold rights8
  have rb : (roots B).length ≤ 701 := by simp [roots]; omega
  exact (List.length_filter_le _ _).trans rb

theorem union_core_exact {B : ℕ} {e : Entry} (hB : B ≤ 700) (he : e.checked = true)
    (s : Region) : countUnion B e s = (countCore B e.core s).anyHit := by
  have pair : e.vertical.checked e.core.vertical = true ∧
      e.horizontal.checked e.core.horizontal = true := by simpa [Entry.checked] using he
  have hc := pair.1
  unfold countUnion countCore countCoreWith
  simp only [Id.run,pure,tally_any,List.map_map,Function.comp_def]
  split_ifs with hp
  · congr 1
    apply List.map_congr_left
    intro g _
    congr 1
    apply List.map_congr_left
    intro x hx
    have xp := (left_complete.mp (List.mem_filter.mp hx).1).1
    rw [marks_true hc hB xp, hitRights_eq hB he]
    cases hit B (cube x + e.core.vertical) <;> simp only [Bool.false_eq_true, if_false,
      if_true,stage, scanFace,face_count_exact (rights_cap_aux hB e.core g true)
        (ordered_right_aux B e.core g true)]
  · have noLeft (x : ℕ) (hx : x ∈ lefts8 B e.core) :
        hit B (cube x + e.core.vertical) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      obtain ⟨xp,_,xa⟩ := left_complete.mp hx
      have m := (marks_true hc hB xp).trans ht
      exact hp (by simp [required_possible m xa])
    have noRight (g : ℕ) : rights8 B e.core g true = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨yp,_,ya,_,yh⟩ := right_complete.mp hy
      have m := (marks_true pair.2 hB yp).trans (yh rfl)
      exact hp (by simp [required_possible m ya])
    symm
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hn
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    rw [noLeft x (List.mem_filter.mp hx).1, noRight g]
    change faceCount (#[] : Array ℕ) e.core.horizontal (cube x) (cube x + e.core.vertical) s = 0
    rw [face_count_exact (by decide : (#[] : Array ℕ).size ≤ 701)
      (by intro i j ij hj; simp at hj)]
    simp

def unionList (B : ℕ) (xs : List Entry) (s : Region) : ℕ :=
  (xs.map (fun x => countUnion B x s)).sum

theorem union_list_exact {B : ℕ} (hB : B ≤ 700) {xs : List Entry}
    (hs : xs.all Entry.checked = true) (s : Region) :
    unionList B xs s = (countList B (xs.map Entry.core) s).anyHit := by
  simp only [unionList,countList,tally_any,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro e he
  exact union_core_exact hB (List.all_eq_true.mp hs e he) s

#print axioms certified_difference
#print axioms marks_true
#print axioms union_core_exact
#print axioms union_list_exact

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus.Sparse
