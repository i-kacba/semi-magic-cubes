import Mathlib

/-! Local counting on the nine hyperplanes of an additive grid. A label shared by
a rows and b columns accounts for ab vanishing entries. Its contribution to
the defect sum is (a−1)(b−1). The counts apply to any integer threshold modulus. -/
namespace OMA.SemiMagicCubes.WholeSquareFlats

open Finset
variable {α : Type*} [DecidableEq α]

def fibre (u : Fin 3 → α) (c : α) := univ.filter fun i => u i = c

def labels (u v : Fin 3 → α) := univ.image u ∩ univ.image v

def cells (u v : Fin 3 → α) := univ.filter fun z : Fin 3 × Fin 3 => u z.1 = v z.2

def defect (u v : Fin 3 → α) : ℕ :=
  ∑ c ∈ labels u v, ((fibre u c).card - 1) * ((fibre v c).card - 1)

private theorem full {u : Fin 3 → α} {c : α} (h : (fibre u c).card = 3) (i : Fin 3) :
    u i = c := by
  have hc : (fibre u c).card = Fintype.card (Fin 3) := by simpa using h
  have m : i ∈ fibre u c := (Finset.card_eq_iff_eq_univ _ |>.mp hc) ▸ mem_univ i
  exact (mem_filter.mp m).2

theorem cells_eq_blocks (u v : Fin 3 → α) :
    (cells u v).card = ∑ c ∈ labels u v, (fibre u c).card * (fibre v c).card := by
  have toLabels {z : Fin 3 × Fin 3} (hz : z ∈ cells u v) : u z.1 ∈ labels u v := by
    refine mem_inter.mpr ⟨mem_image_of_mem u (mem_univ _), ?_⟩
    rw [(mem_filter.mp hz).2]
    exact mem_image_of_mem v (mem_univ _)
  rw [card_eq_sum_card_fiberwise (f := fun z : Fin 3 × Fin 3 => u z.1) (fun _ hz => toLabels hz)]
  apply sum_congr rfl
  intro c _
  have eq : ((cells u v).filter fun z => u z.1 = c) = (fibre u c) ×ˢ (fibre v c) := by
    ext ⟨i,j⟩
    simp [cells, fibre]
    aesop
  rw [eq,card_product]

private theorem block {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (pa : 0 < a) (pb : 0 < b)
    (h : ¬ (a=3 ∧ b=3)) : 6 + 18*((a-1)*(b-1)) ≤ 7*(a*b) := by
  interval_cases a <;> interval_cases b <;> norm_num at *

/-- A nonempty proper residue layer, independently of the size of the residue field. -/
theorem layer (u v : Fin 3 → α) (proper : ∃ i j, u i ≠ v j) :
    (if (cells u v).Nonempty then 6 else 0) + 18*defect u v ≤ 7*(cells u v).card := by
  have bounds (c : α) (hc : c ∈ labels u v) :
      6 + 18*(((fibre u c).card-1)*((fibre v c).card-1)) ≤
        7*((fibre u c).card*(fibre v c).card) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hc).1
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hc).2
    apply block (a := (fibre u c).card) (b := (fibre v c).card) (by simpa using (fibre u c).card_le_univ) (by simpa using (fibre v c).card_le_univ)
      (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
    rintro ⟨hu,hv⟩
    obtain ⟨i,j,hij⟩ := proper
    exact hij ((full hu i).trans (full hv j).symm)
  have total := sum_le_sum bounds
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← cells_eq_blocks] at total
  change (∑ _c ∈ labels u v, 6) + 18*defect u v ≤ 7*(cells u v).card at total
  apply le_trans _ total
  apply Nat.add_le_add_right
  split_ifs with h
  · obtain ⟨⟨i,j⟩,eq⟩ := h
    have mem : u i ∈ labels u v := by
      exact mem_inter.mpr ⟨mem_image_of_mem u (mem_univ _),
        (mem_filter.mp eq).2 ▸ mem_image_of_mem v (mem_univ j)⟩
    exact single_le_sum (f := fun _ => 6) (fun _ _ => Nat.zero_le _) mem
  · exact Nat.zero_le _

/-- For integer additive differences this is exactly the layer of divisible cells. -/
theorem threshold (u v : Fin 3 → ℤ) (q : ℕ) (i j : Fin 3) :
    (i,j) ∈ cells (fun l => (u l : ZMod q)) (fun l => (v l : ZMod q)) ↔
      (q : ℤ) ∣ v j-u i := by
  simpa [cells] using (ZMod.intCast_eq_intCast_iff_dvd_sub (u i) (v j) q)

/-- Summation over threshold levels. Three occupied levels pay for one prime in
the reduced boundary after multiplying the proposed local inequality by 18. -/
theorem levels {ι : Type*} (s : Finset ι) (active mass excess : ι → ℕ)
    (h : ∀ i ∈ s, active i + 18*excess i ≤ 7*mass i)
    (firstThree : 18 ≤ ∑ i ∈ s, active i) :
    18 + 18*(∑ i ∈ s, excess i) ≤ 7*(∑ i ∈ s, mass i) := by
  have total := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  exact le_trans (Nat.add_le_add_right firstThree _) total

/-- The coefficient 7/18 is attained on three identical two-by-three residue layers. -/
theorem two_by_three_sharp :
    let u : Fin 3 → Fin 2 := ![0,0,1]
    let v : Fin 3 → Fin 2 := ![0,0,0]
    (cells u v).card = 6 ∧ defect u v = 2 ∧
      18 + 18*(3*defect u v) = 7*(3*(cells u v).card) := by decide +kernel

def residueCells (u v : Fin 3 → ℤ) (q : ℕ) :=
  cells (fun i => (u i : ZMod q)) (fun j => (v j : ZMod q))

def residueDefect (u v : Fin 3 → ℤ) (q : ℕ) :=
  defect (fun i => (u i : ZMod q)) (fun j => (v j : ZMod q))

/-- The finite-prime combinatorial inequality for an actual additive cube grid.
The right-hand sum counts each entry once for each power dividing it, up to N. -/
theorem cube_grid_local_bound (u v : Fin 3 → ℤ) (roots : Fin 3 → Fin 3 → ℤ)
    (grid : ∀ i j, v j-u i = (roots i j)^3) (p N : ℕ) (hN : 3 ≤ N)
    (unit : ∃ i j, ¬ (p : ℤ) ∣ v j-u i) (hit : ∃ i j, (p : ℤ) ∣ roots i j) :
    18 + 18*(∑ n ∈ range N, residueDefect u v (p^(n+1))) ≤
      7*(∑ n ∈ range N, (residueCells u v (p^(n+1))).card) := by
  classical
  let active (n : ℕ) := if (residueCells u v (p^(n+1))).Nonempty then 6 else 0
  apply levels (range N) active
  · intro n _
    apply layer
    obtain ⟨i,j,hij⟩ := unit
    refine ⟨i,j, fun eq => hij ?_⟩
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
    exact dvd_trans (by exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero n)) d
  · have first (n : ℕ) (hn : n < 3) : active n = 6 := by
      obtain ⟨i,j,hij⟩ := hit
      have d : ((p^(n+1) : ℕ) : ℤ) ∣ v j-u i := by
        rw [grid]
        push_cast
        exact dvd_trans (pow_dvd_pow _ (by omega : n+1 ≤ 3)) (pow_dvd_pow_of_dvd hij 3)
      exact if_pos ⟨(i,j),(threshold u v _ i j).mpr d⟩
    have sum : ∑ n ∈ range 3, active n = 18 := by
      rw [sum_range_succ,sum_range_succ,sum_range_one,first 0 (by decide),
        first 1 (by decide),first 2 (by decide)]
    rw [← sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun _ _ _ => Nat.zero_le _)

#print axioms cube_grid_local_bound

#print axioms cells_eq_blocks
#print axioms layer
#print axioms threshold
#print axioms levels
#print axioms two_by_three_sharp
end OMA.SemiMagicCubes.WholeSquareFlats
