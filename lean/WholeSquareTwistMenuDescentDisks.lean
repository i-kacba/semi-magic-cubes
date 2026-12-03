import Mathlib

/-! Localized Coleman restriction from two rows meeting the four marked
ramification disks of the genus-two shift quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentDisks
noncomputable section
open Finset
def branches {K : Type} [Field K] [DecidableEq K] (h k : K) : Finset (Option K) :=
  {none,some 0,some (-h),some (-k)}

def invol {K : Type} [Field K] [DecidableEq K] (h k : K) : Option K → Option K
  | none => some (-k)
  | some t => if t= -k then none else some (-k*(t+h)/(t+k))

theorem mark_permutation {K : Type} [Field K] [DecidableEq K] {h k : K}
    (kn : k≠0) (hk : k-h≠0) :
    invol h k none=some (-k) ∧ invol h k (some (-k))=none ∧
    invol h k (some 0)=some (-h) ∧ invol h k (some (-h))=some 0 := by
  have n : (0:K)≠ -k := by simpa using kn
  have d : -h≠ -k := by intro e; exact hk (by linear_combination e)
  refine ⟨rfl,by simp [invol],?_,?_⟩
  · simp [invol,n]; field_simp
  · simp [invol,d]

theorem branch_stable {K : Type} [Field K] [DecidableEq K] {h k : K}
    (kn : k≠0) (hk : k-h≠0) {t : Option K} (mem : t∈branches h k) :
    invol h k t∈branches h k := by
  obtain ⟨e1,e2,e3,e4⟩ := mark_permutation kn hk
  simp only [branches,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> simp [e1,e2,e3,e4,branches]

def occupied {D : Type} [DecidableEq D] (marks : Finset D) (start : Fin 3 → D) (partner : D → D) :=
  marks ∪ univ.image start ∪ univ.image (fun i => partner (start i))

theorem occupied_le_six {D : Type} [DecidableEq D] (marks : Finset D)
    (start : Fin 3 → D) (partner : D → D) (m4 : marks.card≤4)
    (closed : ∀ d∈marks, partner d∈marks) (j : Fin 3)
    (hit : ∀ i, i≠j → start i∈marks) : (occupied marks start partner).card≤6 := by
  have sub : occupied marks start partner ⊆ insert (start j) (insert (partner (start j)) marks) := by
    intro x hx
    simp only [occupied,mem_union,mem_image,mem_univ,true_and] at hx
    rcases hx with (m|⟨i,rfl⟩)|⟨i,rfl⟩
    · simp [m]
    · by_cases eq : i=j
      · simp [eq]
      · simp [hit i eq]
    · by_cases eq : i=j
      · simp [eq]
      · simp [closed _ (hit i eq)]
  have e := card_le_card sub
  have f := card_insert_le (start j) (insert (partner (start j)) marks)
  have g := card_insert_le (partner (start j)) marks
  omega

/-- External geometric inputs are uniqueness of each disk above a marked
branch value, the involution on the tame smooth model, and the localized
Stoll bound for the ten distinct rational marked/start/partner points. -/
theorem rank_from_two_rows {p : ℕ} [Fact p.Prime] (big : 5≤p)
    {D : Type} [DecidableEq D] (marks : Finset D) (start : Fin 3 → D)
    (partner : D → D) (coord : D → Option (ZMod p)) (g : Fin 3 → Fin 3 → ℤ)
    (h k : ZMod p) (hn : h≠0) (kn : k≠0) (hk : k-h≠0)
    (cube : ∀ i, (g i 1 : ZMod p)^3=(g i 0 : ZMod p)^3+h ∧
      (g i 2 : ZMod p)^3=(g i 0 : ZMod p)^3+k)
    (t : ∀ i, coord (start i)=some ((g i 0 : ZMod p)^3))
    (fiber : ∀ d, d∈marks ↔ coord d∈branches h k) (m4 : marks.card≤4)
    (compat : ∀ d, coord (partner d)=invol h k (coord d))
    (rank : ℕ) (stoll : 4<p → h≠0 → k≠0 → k-h≠0 → rank<2 →
      10≤(occupied marks start partner).card+2)
    (i j : Fin 3) (ij : i≠j)
    (pi : ∃ c, (p:ℤ) ∣ g i c) (pj : ∃ c, (p:ℤ) ∣ g j c) : 2≤rank := by
  have closed (d : D) (md : d∈marks) : partner d∈marks := by
    apply (fiber _).2; rw [compat]; exact branch_stable kn hk ((fiber d).1 md)
  have hit (a : Fin 3) (cc : ∃ c, (p:ℤ) ∣ g a c) : start a∈marks := by
    obtain ⟨c,pc⟩ := cc
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (g a c) p).2 pc
    have e := cube a
    apply (fiber _).2; rw [t]
    fin_cases c
    · change (g a 0 : ZMod p)=0 at z
      simp [branches,z]
    · change (g a 1 : ZMod p)=0 at z
      have eq : (g a 0 : ZMod p)^3= -h := by rw [z] at e; linear_combination -e.1
      simp [branches,eq]
    · change (g a 2 : ZMod p)=0 at z
      have eq : (g a 0 : ZMod p)^3= -k := by rw [z] at e; linear_combination -e.2
      simp [branches,eq]
  obtain ⟨other,all⟩ : ∃ other : Fin 3, ∀ a : Fin 3, a≠other → a=i ∨ a=j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have count := occupied_le_six marks start partner m4 closed other (fun a ne =>
    (all a ne).elim (fun eq => eq ▸ hit i pi) (fun eq => eq ▸ hit j pj))
  by_contra! r
  have bound := stoll (by omega) hn kn hk r
  omega

/-- With injective cubing a common start value has just one residue point.
On the good smooth model each nonbranch fiber is the set of cube roots of a
single residue value, and each branch fiber is a singleton. -/
theorem rank_from_triple {D K : Type} [DecidableEq D] (marks : Finset D)
    (start : Fin 3 → D) (partner : D → D) (coord : D → K)
    (uniqueFiber : Function.Injective coord) (same : ∀ i, coord (start i)=coord (start 0))
    (m4 : marks.card≤4) (rank : ℕ)
    (stoll : rank<2 → 10≤(occupied marks start partner).card+2) : 2≤rank := by
  have eq (i : Fin 3) : start i=start 0 := uniqueFiber (same i)
  have sub : occupied marks start partner ⊆ insert (start 0) (insert (partner (start 0)) marks) := by
    intro x hx
    simp only [occupied,mem_union,mem_image,mem_univ,true_and] at hx
    rcases hx with (m|⟨i,rfl⟩)|⟨i,rfl⟩
    · simp [m]
    · simp [eq i]
    · simp [eq i]
  have u := card_le_card sub
  have v := card_insert_le (start 0) (insert (partner (start 0)) marks)
  have w := card_insert_le (partner (start 0)) marks
  by_contra! r
  have := stoll r
  omega

/-- A prime private to a vertical gap and meeting either interval endpoint
at a root in some column already meets a second row in that column. -/
theorem twin_divides {p : ℕ} [Fact p.Prime] (g : Fin 3 → Fin 3 → ℤ)
    (add : ∀ i j,g i j^3+g 0 0^3=g i 0^3+g 0 j^3) (i j c : Fin 3)
    (gap : (p:ℤ) ∣ g i 0^3-g j 0^3) (hit : (p:ℤ) ∣ g i c) : (p:ℤ) ∣ g j c := by
  have e : g i c^3-g j c^3=g i 0^3-g j 0^3 := by linear_combination add i c-add j c
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (g i c^3-g j c^3) p).2 (e ▸ gap)
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (g i c) p).2 hit
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast at h
  simpa [z] using h

#print axioms twin_divides
#print axioms rank_from_triple
#print axioms mark_permutation
#print axioms branch_stable
#print axioms occupied_le_six
#print axioms rank_from_two_rows
end
end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentDisks
