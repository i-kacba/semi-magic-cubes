import WholeSquareTieRankTwoCurves

/-! Additive support and conjugation obstructions for the full tied lift. -/
namespace OMA.SemiMagicCubes.WholeSquareTieLowGenusLift

abbrev Phase := ZMod 3

def phase (h k i j : Phase) : Phase := i*h + j*k

def Rectangles {K : Type*} [Add K] (a : Phase → Phase → K) : Prop :=
  ∀ i i' j j', a i j + a i' j' = a i j' + a i' j

section Reconstruction

variable {K : Type*} [Field K]

def axisRoot (a paired : K) (i : Fin 3) : K := ![1, a⁻¹, a/paired] i

def axisWeight (α : K) (i : Fin 3) : K := ![1, α⁻¹, α] i

theorem axis_phase (α a paired : K) (i : Fin 3) :
    axisRoot (α*a) paired i = axisWeight α i * axisRoot a paired i := by
  fin_cases i <;>
    simp [axisRoot, axisWeight, mul_inv_rev, div_eq_mul_inv, mul_assoc, mul_comm]

/-- In the physical reconstruction the interior ratio and both paired
products are invariant. The two independent phases multiply at each cell. -/
theorem full_phase (r : Fin 3 → Fin 3 → K) (α β a b c d : K) (i j : Fin 3) :
    r i j * axisRoot (α*a) b i * axisRoot (β*c) d j =
      (axisWeight α i * axisWeight β j) * (r i j * axisRoot a b i * axisRoot c d j) := by
  rw [axis_phase, axis_phase]
  ring

theorem row_cube_relation {s u v w b c : K}
    (hv : v^3-u^3=b*s) (hw : w^3-u^3=c*s) :
    c*v^3 + (b-c)*u^3 - b*w^3 = 0 := by
  linear_combination c*hv-b*hw

end Reconstruction

section Support

variable {K : Type*} {a : Phase → Phase → K}

section Additive

variable [AddCommGroup K]

theorem zero_rectangle (ha : Rectangles a) {i i' j j' : Phase}
    (h₁ : a i' j' = 0) (h₂ : a i j' = 0) (h₃ : a i' j = 0) :
    a i j = 0 := by
  simpa [h₁, h₂, h₃] using ha i i' j j'

/-- Both nonzero phase coefficients give an affine transversal. The other
three cells of the chosen rectangle are all outside that phase. -/
theorem mixed_phase_support (ha : Rectangles a) {h k level : Phase}
    (hh : h ≠ 0) (hk : k ≠ 0)
    (hs : ∀ i j, phase h k i j ≠ level → a i j = 0) :
    ∀ i j, a i j = 0 := by
  intro i j
  by_cases hp : phase h k i j = level
  · have sq : ∀ a : Phase, a ≠ 0 → a*a = 1 := by decide +kernel
    have row : phase h k (i+h) j = level+1 := by
      unfold phase at hp ⊢
      rw [add_mul, sq h hh]
      linear_combination hp
    have col : phase h k i (j+k) = level+1 := by
      unfold phase at hp ⊢
      rw [add_mul, sq k hk]
      linear_combination hp
    have both : phase h k (i+h) (j+k) = level+2 := by
      unfold phase at hp ⊢
      rw [add_mul, sq h hh, add_mul, sq k hk]
      linear_combination hp
    have h₁ : level+1 ≠ level := fun he => one_ne_zero (add_left_cancel (he.trans (add_zero level).symm))
    have h₂ : level+2 ≠ level := by
      intro he
      have hz : (2 : Phase) = 0 := add_left_cancel (he.trans (add_zero level).symm)
      exact (by decide : (2 : Phase) ≠ 0) hz
    exact zero_rectangle ha (hs _ _ (by rw [both]; exact h₂)) (hs _ _ (by rw [col]; exact h₁)) (hs _ _ (by rw [row]; exact h₁))
  · exact hs i j hp

theorem single_row_support (ha : Rectangles a) {i₀ : Phase}
    (hs : ∀ i j, i ≠ i₀ → a i j = 0) :
    ∀ j j', a i₀ j = a i₀ j' := by
  have hn : i₀+1 ≠ i₀ := fun he => one_ne_zero (add_left_cancel (he.trans (add_zero i₀).symm))
  intro j j'
  simpa [hs _ _ hn] using ha i₀ (i₀+1) j j'

theorem single_column_support (ha : Rectangles a) {j₀ : Phase}
    (hs : ∀ i j, j ≠ j₀ → a i j = 0) :
    ∀ i i', a i j₀ = a i' j₀ := by
  have ht : Rectangles (fun j i => a i j) := by
    intro j j' i i'
    simpa [add_comm (a i j') (a i' j)] using ha i i' j j'
  exact single_row_support ht (fun j i => hs i j)

end Additive

/-- For a fixed projective point of a phase action, the geometric input
puts all nonzero coordinates in a common phase. The rectangle equations
rule this out whenever both phases are nonzero. -/
theorem no_mixed_fixed_grid [Field K] (f : Phase → Phase → K)
    (ha : Rectangles (fun i j => f i j ^ 3))
    (hne : ∃ i j, f i j ≠ 0) {h k level : Phase}
    (hh : h ≠ 0) (hk : k ≠ 0)
    (hs : ∀ i j, phase h k i j ≠ level → f i j = 0) : False := by
  obtain ⟨i, j, hn⟩ := hne
  exact pow_ne_zero 3 hn
    (mixed_phase_support ha (level := level) hh hk (fun i j hp => by simp [hs i j hp]) i j)

end Support

section BranchCount

open scoped BigOperators

theorem two_orders {I : Type*} [DecidableEq I] {s : Finset I} {w : I → Phase}
    (h : ∑ p ∈ s, w p = 0) (hne : s.Nonempty) (hw : ∀ p ∈ s, w p ≠ 0) :
    2 ≤ s.card := by
  by_contra hn
  have hc : s.card = 1 := by
    have hp := Finset.card_pos.mpr hne
    omega
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
  exact hw p (by simp) (by simpa using h)

/-- At a place of a Kummer cover in characteristic zero the inertia phase
is the vector of the two orders modulo three. Sum-zero and absence of
mixed inertia force four branch sites if both axes ramify. -/
theorem independent_axis_branch_count {I : Type*} [DecidableEq I] (s : Finset I)
    (u v : I → Phase) (hu : (s.filter fun p => u p ≠ 0).Nonempty)
    (hv : (s.filter fun p => v p ≠ 0).Nonempty)
    (hsu : ∑ p ∈ s.filter (fun p => u p ≠ 0), u p = 0)
    (hsv : ∑ p ∈ s.filter (fun p => v p ≠ 0), v p = 0)
    (hm : ∀ p ∈ s, u p = 0 ∨ v p = 0) : 4 ≤ s.card := by
  have cu := two_orders hsu hu (fun _ hp => (Finset.mem_filter.mp hp).2)
  have cv := two_orders hsv hv (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hd : Disjoint (s.filter fun p => u p ≠ 0) (s.filter fun p => v p ≠ 0) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases hm p (Finset.mem_filter.mp hp).1 with hz | hz
    · exact (Finset.mem_filter.mp hp).2 hz
    · exact (Finset.mem_filter.mp hq).2 hz
  have hc := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun p => u p ≠ 0) s)
    (Finset.filter_subset (fun p => v p ≠ 0) s))
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

theorem rational_degree_nine_genus {g b : ℤ} (hb : 4 ≤ b)
    (rh : 3*(2*g-2)=9*(-6+2*b)) : 4 ≤ g := by omega

theorem two_axis_low_genus_base {g h b : ℤ} (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hh : h ≤ 1) (hb : 0 ≤ b) (hfour : g = 0 → 4 ≤ b)
    (rh : 3*(2*h-2)=9*(6*g-6+2*b)) :
    g = 1 ∧ b = 0 := by
  rcases WholeSquareTieRankTwoCurves.low_genus_lift_budget hg hg₁ hh (by norm_num) hb rh with h' | h'
  · exact h'
  · have hf := hfour h'.1
    omega

end BranchCount

/-- The two mixed lines already generate all phases. If all their elements
are translations, so is the entire degree-nine action. -/
theorem mixed_generators (h k : Phase) :
    ∃ a b : Phase, (h,k) = (a+b,a-b) := by
  have four : (4 : Phase) = 1 := by decide
  refine ⟨2*(h+k), 2*(h-k), Prod.ext ?_ ?_⟩
  · calc
      h = 4*h := by rw [four, one_mul]
      _ = 2*(h+k) + 2*(h-k) := by ring
  · calc
      k = 4*k := by rw [four, one_mul]
      _ = 2*(h+k) - 2*(h-k) := by ring

/-- In an additive encoding of the Weil pairing the two inputs are
bilinear and conjugation negates the output. For simultaneous inversion
the two input signs cancel, so the pairing would be identically zero. -/
theorem inversion_pairing {I : Type*} [Neg I] (pair : I → I → Phase)
    (h₁ : ∀ x y, pair (-x) y = -pair x y)
    (h₂ : ∀ x y, pair x (-y) = -pair x y)
    (hconj : ∀ x y, pair (-x) (-y) = -pair x y)
    (hne : ∃ x y, pair x y ≠ 0) : False := by
  obtain ⟨x, y, hn⟩ := hne
  have he := hconj x y
  rw [h₁, h₂, neg_neg] at he
  have hz : ∀ a : Phase, a = -a → a = 0 := by decide +kernel
  exact hn (hz _ he)

/-- The rank-three Wronskian budget at genus one leaves no multiple zero
and no shared zero when every triple is independent. -/
theorem wronskian_genus_one {d distinct shared : ℕ} (h : distinct ≤ 9*d)
    (budget : 2*(9*d-distinct)+shared ≤ 0) :
    distinct = 9*d ∧ shared = 0 := by omega

theorem pure_branch_wronskian_cost {r m n cost : ℤ} (hr : r ≤ 5)
    (hm : 1 ≤ m) (hmn : m < n) (hw : 3*(m+2*n) - (3*r-6) ≤ cost) :
    21-3*r ≤ cost ∧ 6 ≤ cost := by omega

#print axioms axis_phase
#print axioms full_phase
#print axioms row_cube_relation

#print axioms zero_rectangle
#print axioms mixed_phase_support
#print axioms single_row_support
#print axioms single_column_support
#print axioms no_mixed_fixed_grid
#print axioms two_orders
#print axioms independent_axis_branch_count
#print axioms rational_degree_nine_genus
#print axioms two_axis_low_genus_base
#print axioms mixed_generators
#print axioms inversion_pairing
#print axioms wronskian_genus_one
#print axioms pure_branch_wronskian_cost

end OMA.SemiMagicCubes.WholeSquareTieLowGenusLift
