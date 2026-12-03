import WholeSquareEighteenWedges
import WholeSquareConnectedDenominators

/-! Threshold arithmetic and recovery of the primitive scale for the
eighteen actual pair marks. Geometric and height inputs are given in the note. -/
namespace OMA.SemiMagicCubes.WholeSquareEighteenHeight

open ResearchClaims PrimitiveRoots
open WholeSquareConnectedDenominators (Cell den cross cross_connects connected_lcm)
open WholeSquareEighteenWedges (Edge cells)
open scoped BigOperators

def fixedAlong (vertical : Bool) (i : Fin 3) (e : Edge) : Prop :=
  let (a,b) := cells e
  if vertical then a.2 ≠ i ∧ b.2 ≠ i else a.1 ≠ i ∧ b.1 ≠ i

instance (a : Bool) (i : Fin 3) (e : Edge) : Decidable (fixedAlong a i e) := by
  unfold fixedAlong
  infer_instance

theorem freezing_counts :
    ∀ a i, ((Finset.univ : Finset Edge).filter (fixedAlong a i)).card = 9 := by
  decide +kernel

/-- In ambient dimension 18 a positive-dimensional subset of dimension
d in a translate of dimension h is removed at index s. -/
def Bad (s d h : ℕ) : Prop := 0 < d ∧ s+h+1 ≤ 18+d
def OpenAt (s : ℕ) (through : ℕ → ℕ → Prop) : Prop :=
  ∀ d h, through d h → ¬ Bad s d h
def Admitted (s r : ℕ) (through : ℕ → ℕ → Prop) : Prop :=
  r+s ≤ 18 ∧ OpenAt s through

theorem optimal_index {r : ℕ} {through : ℕ → ℕ → Prop} (freeze : through 1 9) :
    (∃ s, Admitted s r through) ↔ r ≤ 8 ∧ OpenAt (18-r) through := by
  constructor
  · rintro ⟨s,allowed,good⟩
    have ns := good 1 9 freeze
    have s10 : 10 ≤ s := by unfold Bad at ns; omega
    refine ⟨by omega,fun d h m b => good d h m ⟨b.1,?_⟩⟩
    have h := b.2
    omega
  · rintro ⟨r8,op⟩
    exact ⟨18-r,by omega,op⟩

theorem possible_indices {r s : ℕ} {through : ℕ → ℕ → Prop}
    (freeze : through 1 9) (two : 2 ≤ r) (ad : Admitted s r through) :
    10 ≤ s ∧ s ≤ 16 ∧ r ≤ 8 := by
  have ns := ad.2 1 9 freeze
  have cap := ad.1
  unfold Bad at ns
  omega

theorem generic_budget {s q d h : ℕ} (s10 : 10 ≤ s) (qh : q+h = 18) (d4 : d ≤ 4)
    (dim : 7 ≤ q → d+min 4 (q-6) ≤ 4) : ¬ Bad s d h := by
  intro b
  have h := b.2
  have q7 : 7 ≤ q := by omega
  have bd := dim q7
  by_cases q10 : 10 ≤ q
  · rw [min_eq_left (by omega)] at bd
    have p := b.1
    omega
  · rw [min_eq_right (by omega)] at bd
    omega

theorem six_distinct_budget {r : Fin 6 → ℕ} (positive : ∀ i, 1 ≤ r i)
    (budget : (∑ i, r i) ≤ 8) : (∑ i, (r i-1)) ≤ 2 := by
  have eq (i : Fin 6) : r i-1+1 = r i := by have := positive i; omega
  have sum : (∑ i, (r i-1))+6 = ∑ i, r i := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin 6))) => eq i)
  omega

theorem all_packets_rank_three {C : Type*} (chars : Finset C) (rank : C → ℕ)
    (lower : ∀ c ∈ chars, 3 ≤ rank c) (budget : (∑ c ∈ chars, rank c) ≤ 8) :
    chars.card ≤ 2 := by
  have h := Finset.sum_le_sum (s:=chars) (f:=fun _ => 3) (g:=rank) lower
  simp at h
  omega

theorem merged_two_budget {a b : ℕ} (a3 : 3 ≤ a) (b3 : 3 ≤ b) (sum : a+b ≤ 8) :
    (a-3)+(b-3) ≤ 2 := by omega

def extremes : Fin 4 → Cell := ![(2,0),(2,1),(0,2),(1,2)]
def extremeMarks : Fin 4 → Edge := ![5,8,14,17]

theorem extreme_mark_endpoints :
    ∀ i, cells (extremeMarks i) = (extremes i,(2,2)) := by
  decide +kernel

theorem extremes_cross : insert (2,2) (Finset.univ.image extremes) = cross 2 2 := by
  decide +kernel

/-- The four reduced denominators based at the largest root clear the
primitive scale. They are the right endpoints of four actual pair marks. -/
theorem primitive_scale {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    g 2 2 ≤ ((∏ e : Fin 4, den g (extremes e) : ℕ) : ℤ) := by
  let P := ∏ e : Fin 4, den g (extremes e)
  have p (e : Fin 4) : den g (extremes e) ∣ P :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  have pivot : den g (2,2) = 1 := by
    have nz : (g 2 2 : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 2 2).ne'
    simp [den,WholeSquareConnectedDenominators.denAt,nz]
  have lcd : (cross 2 2).lcm (den g) ∣ P := by
    rw [←extremes_cross]
    apply Finset.lcm_dvd
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hc
    · simp [pivot]
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hc
      exact p e
  have d : g 2 2 ∣ (P : ℤ) := by
    rw [←connected_lcm hg prim (cross_connects 2 2)]
    exact_mod_cast lcd
  have pp : 0 < P := Finset.prod_pos fun _ _ => Rat.den_pos _
  exact Int.le_of_dvd (by exact_mod_cast pp) d

/-- The four point-height bounds can be supplied by an external theorem
for any geometric stratum. Only the displayed denominator budget is used. -/
theorem finite_of_four_bounds {T : Set (Grid ℤ)}
    (hT : ∀ g ∈ T, SortedRootGrid g ∧ Primitive g)
    {B : ℕ} (bound : ∀ g ∈ T, ∀ e, den g (extremes e) ≤ B) : T.Finite := by
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) ((B:ℤ)^4)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine box.subset fun g m i j => ?_
  obtain ⟨hg,prim⟩ := hT g m
  have h := primitive_scale hg prim
  have p : (∏ e : Fin 4, den g (extremes e)) ≤ B^4 := by
    simpa using (Finset.prod_le_prod' (s:=Finset.univ) (g:=fun _ : Fin 4 => B)
      (fun e _ => bound g m e))
  have top : g i j ≤ g 2 2 :=
    ((hg.2.2.1 i).monotone (show j≤2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show i≤2 by omega))
  exact ⟨hg.2.1 i j,top.trans (h.trans (by exact_mod_cast p))⟩

#print axioms freezing_counts
#print axioms optimal_index
#print axioms possible_indices
#print axioms generic_budget
#print axioms six_distinct_budget
#print axioms all_packets_rank_three
#print axioms merged_two_budget
#print axioms extreme_mark_endpoints
#print axioms extremes_cross
#print axioms primitive_scale
#print axioms finite_of_four_bounds

end OMA.SemiMagicCubes.WholeSquareEighteenHeight
