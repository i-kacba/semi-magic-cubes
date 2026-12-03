import WholeSquareFullEllipticProduct

/-! A finite certificate on constant-coefficient differentials of the
eighteen pair marks. The Kummer interpretation is in WholeSquareEighteenHeight.md. -/
namespace OMA.SemiMagicCubes.WholeSquareEighteenWedges

open WholeSquareFullEllipticProduct (Cell pairs pairCharacter)
open scoped BigOperators Matrix List
abbrev Edge := Fin 18
abbrev Col := Fin 4
def axis (e : Edge) : Bool := decide (9 ≤ e.val)
def band (e : Edge) : Fin 3 := ⟨e.val/3%3, Nat.mod_lt _ (by decide)⟩
def line (e : Edge) : Fin 3 := ⟨e.val%3, Nat.mod_lt _ (by decide)⟩
def char (e : Edge) : WholeSquareFullEllipticProduct.Char := pairCharacter (axis e) (band e) (line e)
def cells (e : Edge) : Cell × Cell :=
  let (a,b) := pairs (band e)
  let i := line e
  if axis e then ((a,i),(b,i)) else ((i,a),(i,b))

def value (c : Cell) : ℤ := 1+(![0,1,3] : Fin 3 → ℤ) c.1+(![0,4,11] : Fin 3 → ℤ) c.2
def gradient (c : Cell) : Col → ℤ :=
  ![if c.1 = 1 then 1 else 0, if c.1 = 2 then 1 else 0,
    if c.2 = 1 then 1 else 0, if c.2 = 2 then 1 else 0]
def differential (e : Edge) (j : Col) : ℤ :=
  let (a,b) := cells e
  value b*gradient a j-value a*gradient b j

def det3 (A : Matrix (Fin 3) (Fin 3) ℤ) :=
  A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1-A 0 1*A 1 0*A 2 2+
  A 0 1*A 1 2*A 2 0+A 0 2*A 1 0*A 2 1-A 0 2*A 1 1*A 2 0
def det4 (A : Matrix Col Col ℤ) :=
  ∑ j : Col, (-1)^j.val*A 0 j*det3 (A.submatrix Fin.succ j.succAbove)

theorem det4_eq (A : Matrix Col Col ℤ) : det4 A = A.det := by
  rw [Matrix.det_succ_row_zero]
  unfold det4
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.det_fin_three]
  rfl

def matrix (a b c d : Edge) : Matrix Col Col ℤ :=
  Matrix.of ![differential a,differential b,differential c,differential d]
def testDet : List Edge → Bool
  | [a,b,c,d] => decide (det4 (matrix a b c d) ≠ 0)
  | _ => false

def weight (s : List Edge) (i : Fin 15) : ZMod 3 := (s.map (fun e => char e i)).sum
def key (s : List Edge) : ℕ := (List.ofFn fun i : Fin 15 => (weight s i).val * 3^i.val).sum
def collisions : List ℕ := [2214336,2332431,2371791,5402955,5520999,5560203,6465135,6581775,6616767]
def free (s : List Edge) : Bool := !collisions.contains (key s)
def usable (s : List Edge) : Bool := free s && testDet s
def edges : List Edge := List.finRange 18
def quartets : List (List Edge) := edges.sublistsLen 4
def keys : List ℕ := (quartets.filter free).map key

def digit (r : Fin 3) (z : ℕ) : Bool := decide (z%3 = r.val)

def distinctCodes : ℕ → List ℕ → Bool
  | 0, xs => decide (xs.length ≤ 1)
  | n+1, xs =>
      if xs.length ≤ 1 then true else
        (List.finRange 3).all fun r => distinctCodes n ((xs.filter (digit r)).map (· / 3))

private theorem nodup_short {xs : List ℕ} (h : xs.length ≤ 1) : xs.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b s => simp at h

theorem distinctCodes_sound {n : ℕ} {xs : List ℕ} (h : distinctCodes n xs = true) :
    xs.Nodup := by
  induction n generalizing xs with
  | zero => exact nodup_short (of_decide_eq_true h)
  | succ n ih =>
    by_cases small : xs.length ≤ 1
    · exact nodup_short small
    simp only [distinctCodes, if_neg small] at h
    apply List.nodup_iff_sublist.mpr
    intro a aa
    let r : Fin 3 := ⟨a%3, Nat.mod_lt _ (by decide)⟩
    have yes : digit r a = true := by simp [digit,r]
    have filtered : [a,a] <+ xs.filter (digit r) := by simpa [yes] using aa.filter (digit r)
    have sub := List.all_eq_true.mp h r (List.mem_finRange r)
    have nd : (xs.filter (digit r)).Nodup := List.Nodup.of_map (· / 3) (ih sub)
    exact List.nodup_iff_sublist.mp nd a filtered

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem distinct_keys : keys.Nodup :=
  distinctCodes_sound (n := 15) (by decide +kernel)

theorem unique_weight {s t : List Edge} (hs : s ∈ quartets) (ht : t ∈ quartets)
    (hf : free s = true) (h : weight s = weight t) : s = t := by
  have eq : key s = key t := by unfold key; rw [h]
  have tf : free t = true := by simpa [free, eq] using hf
  exact List.inj_on_of_nodup_map distinct_keys (List.mem_filter.mpr ⟨hs,hf⟩)
    (List.mem_filter.mpr ⟨ht,tf⟩) eq

/-- Build increasing edge lists without a usable quartet by extending their
tails. Only the new quartets need to be tested. -/
def remaining : ℕ → List (List Edge)
  | 0 => [[]]
  | n+1 => (remaining n).flatMap fun s => edges.filterMap fun e =>
      if s.all (fun a => decide (e < a)) && !((s.sublistsLen 3).any (fun t => usable (e::t)))
        then some (e::s) else none

theorem edges_sorted : edges.Pairwise (· < ·) := by decide +kernel

theorem remaining_complete {s : List Edge} (hs : s.Pairwise (· < ·))
    (bad : ∀ t, t <+ s → t.length = 4 → usable t = false) : s ∈ remaining s.length := by
  induction s with
  | nil => simp [remaining]
  | cons e s ih =>
    have tail := (List.pairwise_cons.mp hs).2
    have tm : s ∈ remaining s.length :=
      ih tail (fun t sub len => bad t (sub.trans (List.sublist_cons_self e s)) len)
    have lower : (s.all fun a => decide (e < a)) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      exact decide_eq_true ((List.pairwise_cons.mp hs).1 a ha)
    have none : ((s.sublistsLen 3).any fun t => usable (e::t)) = false := by
      rw [List.any_eq_false]
      intro t ht
      obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp ht
      have no := bad _ (sub.cons_cons e) (by simp [len])
      simp [no]
    refine List.mem_flatMap.mpr ⟨s,tm,?_⟩
    exact List.mem_filterMap.mpr ⟨e,by simp [edges],by simp [lower,none]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem no_ten : remaining 10 = [] := by decide +kernel

theorem quartet_in_ten {s : List Edge} (hs : s <+ edges) (len : s.length = 10) :
    ∃ t, t <+ s ∧ t.length = 4 ∧ usable t = true := by
  by_contra h
  have bad (t : List Edge) (sub : t <+ s) (sz : t.length = 4) : usable t = false := by
    cases e : usable t
    · rfl
    · exact (h ⟨t,sub,sz,e⟩).elim
  have m := remaining_complete (edges_sorted.sublist hs) bad
  rw [len,no_ten] at m
  exact List.not_mem_nil m

private theorem list_four {t : List Edge} (sz : t.length = 4) :
    ∃ a b c d : Edge, t = [a,b,c,d] := by
  obtain ⟨a, u, rfl, hu⟩ := List.length_eq_succ_iff.mp (show t.length = 3+1 from sz)
  obtain ⟨b, v, rfl, hv⟩ := List.length_eq_succ_iff.mp (show u.length = 2+1 from hu)
  obtain ⟨c, w, rfl, hw⟩ := List.length_eq_succ_iff.mp (show v.length = 1+1 from hv)
  obtain ⟨d, z, rfl, hz⟩ := List.length_eq_succ_iff.mp (show w.length = 0+1 from hw)
  have : z = [] := List.length_eq_zero_iff.mp hz
  exact ⟨a,b,c,d,by rw [this]⟩

set_option maxHeartbeats 1000000 in
theorem wedge_witness {s : List Edge} (hs : s <+ edges) (len : s.length = 10) :
    ∃ a b c d : Edge, let t := [a,b,c,d]
      t <+ s ∧ (matrix a b c d).det ≠ 0 ∧
      ∀ u ∈ quartets, weight u = weight t → u = t := by
  obtain ⟨t,sub,sz,good⟩ := quartet_in_ten hs len
  obtain ⟨a,b,c,d,rfl⟩ := list_four sz
  have hm : [a,b,c,d] ∈ quartets := List.mem_sublistsLen.mpr ⟨sub.trans hs,rfl⟩
  obtain ⟨hf,hd⟩ := Bool.and_eq_true_iff.mp good
  refine ⟨a,b,c,d,sub,?_,fun u hu eq => unique_weight hm hu hf eq.symm |>.symm⟩
  rw [←det4_eq]
  exact of_decide_eq_true hd

#print axioms det4_eq
#print axioms distinctCodes_sound
#print axioms distinct_keys
#print axioms unique_weight
#print axioms remaining_complete
#print axioms no_ten
#print axioms wedge_witness

end OMA.SemiMagicCubes.WholeSquareEighteenWedges
