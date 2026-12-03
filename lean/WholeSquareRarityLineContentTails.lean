import Mathlib

/-! Depth inequalities for the six Heron line contents. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityLineContentTails

abbrev I := Fin 3
abbrev Depths := I → I → ℕ

def rowContent (N : Depths) (i j : I) : ℕ :=
  min (N i 0 + N j 0) (min (N i 1 + N j 1) (N i 2 + N j 2))

def transpose (N : Depths) : Depths := fun i j => N j i

def total (N : Depths) : ℕ := ∑ i, ∑ j, N i j

theorem parallel_total (N : Depths) {a b : ℕ}
    (ha : a ≤ rowContent N 0 1) (hb : b ≤ rowContent N 0 2) :
    3*max a b ≤ total N := by
  simp only [rowContent, le_min_iff] at ha hb
  simp only [total,Fin.sum_univ_three]
  omega

theorem transverse_total (N : Depths) {a b : ℕ}
    (ha : a ≤ rowContent N 0 1) (hb : b ≤ rowContent (transpose N) 0 1) :
    a+b+2*max a b ≤ total N := by
  simp only [rowContent,transpose,le_min_iff] at ha hb
  simp only [total,Fin.sum_univ_three]
  omega

private theorem cases3 : ∀ i : I, i=0 ∨ i=1 ∨ i=2 := by decide +kernel

private theorem complete_matching_rows {R : Type*} [AddCommMonoid R]
    (V : I → I → R) {S : R} (sums : ∀ i, ∑ j, V i j = S)
    (sparse : ∀ i j k, j ≠ k → V i j = 0 ∨ V i k = 0)
    (primitive : ∃ i j, V i j ≠ 0) : ∀ i, ∃! j, V i j ≠ 0 := by
  obtain ⟨r,c,hc⟩ := primitive
  have hr : (∑ j, V r j) = V r c := by
    apply Finset.sum_eq_single c
    · intro j _ hj
      exact (sparse r c j hj.symm).resolve_left hc
    · simp
  have hs : S ≠ 0 := fun h => hc (hr.symm.trans ((sums r).trans h))
  intro i
  by_cases hit : ∃ j, V i j ≠ 0
  · obtain ⟨j,hj⟩ := hit
    exact ⟨j,hj,fun k hk => by
      by_contra ne
      exact hj ((sparse i k j ne).resolve_left hk)⟩
  · have zero (j : I) : V i j = 0 := by
      by_contra h
      exact hit ⟨j,h⟩
    have eq := sums i
    simp [zero] at eq
    exact (hs eq.symm).elim

theorem unit_permutation {R : Type*} [AddCommMonoid R] (V : I → I → R) {S : R}
    (rows : ∀ i, ∑ j, V i j = S) (cols : ∀ j, ∑ i, V i j = S)
    (row_sparse : ∀ i j k, j ≠ k → V i j = 0 ∨ V i k = 0)
    (col_sparse : ∀ j i k, i ≠ k → V i j = 0 ∨ V k j = 0)
    (primitive : ∃ i j, V i j ≠ 0) :
    (∀ i, ∃! j, V i j ≠ 0) ∧ (∀ j, ∃! i, V i j ≠ 0) := by
  refine ⟨complete_matching_rows V rows row_sparse primitive,
    complete_matching_rows (fun j i => V i j) cols col_sparse ?_⟩
  obtain ⟨i,j,h⟩ := primitive
  exact ⟨j,i,h⟩

/-- In the original order the four cells of the one additive 2×2 zero
block are 00, 01, 12, 22. Its optional isolated companion is 02. -/
theorem singular_rows (N : Depths)
    (n10 : N 1 0 = 0) (n11 : N 1 1 = 0) (n20 : N 2 0 = 0) (n21 : N 2 1 = 0)
    {i j : I} (ne : i ≠ j) {t : ℕ} (ht : 0 < t)
    (h : t ≤ rowContent N i j) : t ≤ N 0 0 ∧ t ≤ N 0 1 := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    simp [rowContent,n10,n11,n20,n21] at h ne <;> omega

theorem singular_cols (N : Depths)
    (n10 : N 1 0 = 0) (n11 : N 1 1 = 0) (n20 : N 2 0 = 0) (n21 : N 2 1 = 0)
    {i j : I} (ne : i ≠ j) {t : ℕ} (ht : 0 < t)
    (h : t ≤ rowContent (transpose N) i j) : t ≤ N 1 2 ∧ t ≤ N 2 2 := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    simp [rowContent,transpose,n10,n11,n20,n21] at h ne <;> omega

def permDepths (e : ℕ) (u : Depths) : Depths := fun i j => if i=j then 0 else e+u i j

theorem permutation_packet (e : ℕ) (u : Depths) :
    rowContent (permDepths e u) 0 1 =
      e+min (u 1 0) (min (u 0 1) (e+u 0 2+u 1 2)) := by
  simp [rowContent,permDepths]
  omega

theorem permutation_tail (e : ℕ) (u : Depths) {t : ℕ}
    (h : e+t ≤ rowContent (permDepths e u) 0 1) : t ≤ u 0 1 ∧ t ≤ u 1 0 := by
  rw [permutation_packet] at h
  omega

/-- The self-coefficient of an additive zero block has exponent minus
this deficit after simultaneously dividing all its values by p³. -/
def deficit (a b : ℕ) : ℤ := 3*((a:ℤ)+b-1)-2*(a:ℤ)*b

theorem block_deficits :
    ∀ a b : Fin 4, 0 < a → 0 < b → ¬(a=3 ∧ b=3) →
      (deficit a b = 0 ↔ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2)) ∧
      (deficit a b = 1 ↔ (a=1 ∧ b=1) ∨ (a=2 ∧ b=2)) ∧
      (a=1 ∨ b=1 → deficit a b = a.val*b.val) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem singular_exponent {h t : ℕ} (ht : h ≤ t) :
    h + 2*(t-h) = t + (t-h) := by omega

#print axioms parallel_total
#print axioms transverse_total
#print axioms unit_permutation
#print axioms singular_rows
#print axioms singular_cols
#print axioms permutation_packet
#print axioms permutation_tail
#print axioms block_deficits
#print axioms singular_exponent

end OMA.SemiMagicCubes.WholeSquareRarityLineContentTails
