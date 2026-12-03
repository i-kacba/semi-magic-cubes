import CubeProgressions
import AdditiveGrid

/-! Counting distinct entries on the additive chart, allowing repeated axes. -/
namespace OMA.SemiMagicCubes.WholeSquareDistinctValueCounts

open CubeProgressions (CubeValue shared_value_zero)

def values (A B : Finset ℚ) : Finset ℚ :=
  (A ×ˢ B).image (fun t => t.1+t.2)

theorem card_values (A B : Finset ℚ)
    (hc : ∀ a ∈ A, ∀ b ∈ B, CubeValue (a+b))
    (hn : ∀ a ∈ A, ∀ b ∈ B, a+b ≠ 0) : (values A B).card = A.card*B.card := by
  unfold values
  rw [← Finset.card_product]
  apply Finset.card_image_of_injOn
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc',hd⟩ := Finset.mem_product.mp hcd
  change a+b=c+d at e
  by_cases eq : a=c
  · subst c
    exact Prod.ext rfl (add_left_cancel e)
  · exact False.elim (hn a ha b hb (shared_value_zero (fun v : ↥B => v.val) eq
      (fun v => hc a ha _ v.property) (fun v => hc c hc' _ v.property)
      (i:=⟨b,hb⟩) (j:=⟨d,hd⟩) e))

/-- The nonzero rational cube values of a three-by-three additive chart may
repeat. The two axes, separately, may have any of one to three distinct entries. -/
theorem three_by_three_count (a b : Fin 3 → ℚ)
    (hc : ∀ i j, CubeValue (a i+b j)) (hn : ∀ i j, a i+b j ≠ 0) :
    let A := Finset.univ.image a
    let B := Finset.univ.image b
    (values A B).card ∈ ({1,2,3,4,6,9} : Finset ℕ) := by
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  have C : (values A B).card = A.card*B.card := by
    apply card_values
    all_goals
      rintro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      first | exact hc i j | exact hn i j
  have bounds (f : Fin 3 → ℚ) :
      0 < (Finset.univ.image f).card ∧ (Finset.univ.image f).card ≤ 3 :=
    ⟨Finset.card_pos.mpr (Finset.univ_nonempty.image f),
     (Finset.card_image_le.trans_eq (by simp))⟩
  have ha : 0 < A.card ∧ A.card ≤ 3 := bounds a
  have hb : 0 < B.card ∧ B.card ≤ 3 := bounds b
  change (values A B).card ∈ _
  rw [C]
  obtain h | h | h : A.card=1 ∨ A.card=2 ∨ A.card=3 := by omega
  all_goals
    obtain k | k | k : B.card=1 ∨ B.card=2 ∨ B.card=3 := by omega
    all_goals rw [h,k]; decide

/-- The value-count obstruction on an original semi-magic square, without
any assumption that its values are distinct or sorted. -/
theorem semi_magic_count (g : Fin 3 → Fin 3 → ℚ) (S : ℚ)
    (rows : ∀ i, ∑ j, g i j = S) (cols : ∀ j, ∑ i, g i j = S)
    (hc : ∀ i j, CubeValue (g i j)) (hn : ∀ i j, g i j ≠ 0) :
    (Finset.univ.image (fun p : Fin 3 × Fin 3 => g p.1 p.2)).card ∈
      ({1,2,3,4,6,9} : Finset ℕ) := by
  let grid (i j : Fin 3) := g (cell.symm (i,j)).1 (cell.symm (i,j)).2
  let a (i : Fin 3) := grid i 0
  let b (j : Fin 3) := grid 0 j-grid 0 0
  have R (i j : Fin 3) : a i+b j = grid i j := by
    have r0 := rows 0
    have r1 := rows 1
    have r2 := rows 2
    have c0 := cols 0
    have c1 := cols 1
    have c2 := cols 2
    simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
    fin_cases i <;> fin_cases j <;> dsimp [a,b,grid,cell] <;> linarith
  have members (x : ℚ) : x ∈ values (Finset.univ.image a) (Finset.univ.image b) ↔
      ∃ i j, grid i j=x := by
    constructor
    · intro hx
      obtain ⟨⟨u,v⟩, huv, e⟩ := Finset.mem_image.mp hx
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨i,j,(R i j).symm.trans e⟩
    · rintro ⟨i,j,rfl⟩
      exact Finset.mem_image.mpr ⟨(a i,b j),Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
         Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,R i j⟩
  have sets : Finset.univ.image (fun p : Fin 3 × Fin 3 => g p.1 p.2) =
      values (Finset.univ.image a) (Finset.univ.image b) := by
    ext x
    rw [members]
    constructor
    · intro hx
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(cell p).1,(cell p).2,by simp [grid]⟩
    · rintro ⟨i,j,rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (cell.symm (i,j)))
  rw [sets]
  exact three_by_three_count a b (fun i j => R i j ▸ hc _ _) (fun i j => R i j ▸ hn _ _)

theorem seven_forces_nine (g : Fin 3 → Fin 3 → ℚ) (S : ℚ)
    (rows : ∀ i, ∑ j, g i j = S) (cols : ∀ j, ∑ i, g i j = S)
    (hc : ∀ i j, CubeValue (g i j)) (hn : ∀ i j, g i j ≠ 0)
    (seven : 7 ≤ (Finset.univ.image (fun p : Fin 3 × Fin 3 => g p.1 p.2)).card) :
    (Finset.univ.image (fun p : Fin 3 × Fin 3 => g p.1 p.2)).card = 9 := by
  have h := semi_magic_count g S rows cols hc hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

#print axioms card_values
#print axioms three_by_three_count
#print axioms semi_magic_count
#print axioms seven_forces_nine

end OMA.SemiMagicCubes.WholeSquareDistinctValueCounts
