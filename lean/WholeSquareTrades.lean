import FormalConjectures.Wikipedia.MagicSquares

/-! Equal-sum triple partitions and the exact semi-magic square conjecture. -/

namespace OMA.SemiMagicCubes.WholeSquareTrades

open scoped BigOperators

/-- Two partitions of the same roots into three triples, all six triples having the
same weight sum. The two partitions have no triple in common. -/
structure Trade (weight : ℕ → ℕ) (total : ℕ) (rows cols : Fin 3 → Finset ℕ) : Prop where
  rowCard : ∀ i, (rows i).card = 3
  colCard : ∀ j, (cols j).card = 3
  rowDisjoint : Pairwise (fun i k => Disjoint (rows i) (rows k))
  colDisjoint : Pairwise (fun j l => Disjoint (cols j) (cols l))
  sameSupport : ∀ n, (∃ i, n ∈ rows i) ↔ ∃ j, n ∈ cols j
  positive : ∀ i n, n ∈ rows i → 0 < n
  rowSum : ∀ i, ∑ n ∈ rows i, weight n = total
  colSum : ∀ j, ∑ n ∈ cols j, weight n = total
  noShared : ∀ i j, rows i ≠ cols j

private def line (f : Fin 3 → ℕ) : Finset ℕ := Finset.univ.image f

private theorem mem_line {f : Fin 3 → ℕ} {n : ℕ} : n ∈ line f ↔ ∃ j, f j = n := by
  simp [line]

private theorem line_card {f : Fin 3 → ℕ} (hf : Function.Injective f) : (line f).card = 3 := by
  simp [line, Finset.card_image_of_injective _ hf]

private theorem line_sum (weight : ℕ → ℕ) {f : Fin 3 → ℕ} (hf : Function.Injective f) :
    ∑ n ∈ line f, weight n = ∑ j, weight (f j) := by
  exact Finset.sum_image (fun _ _ _ _ he => hf he)

/-- Two different three-element representations of one sum share at most one root. -/
private theorem equal_of_two_common {weight : ℕ → ℕ} (hw : Function.Injective weight)
    {s t : Finset ℕ} (hs : s.card = 3) (ht : t.card = 3)
    (hsum : ∑ n ∈ s, weight n = ∑ n ∈ t, weight n)
    {a b : ℕ} (hab : a ≠ b) (ha : a ∈ s ∩ t) (hb : b ∈ s ∩ t) : s = t := by
  let p : Finset ℕ := {a, b}
  have hpc : p.card = 2 := by simp [p, hab]
  have hps : p ⊆ s := by
    intro n hn
    simp only [p, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact (Finset.mem_inter.mp ha).1
    · exact (Finset.mem_inter.mp hb).1
  have hpt : p ⊆ t := by
    intro n hn
    simp only [p, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact (Finset.mem_inter.mp ha).2
    · exact (Finset.mem_inter.mp hb).2
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (s \ p).card = 1 by
    rw [Finset.card_sdiff_of_subset hps, hs, hpc])
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (t \ p).card = 1 by
    rw [Finset.card_sdiff_of_subset hpt, ht, hpc])
  have hu := Finset.union_sdiff_of_subset hps
  have hv := Finset.union_sdiff_of_subset hpt
  rw [← hu, ← hv, Finset.sum_union Finset.disjoint_sdiff,
    Finset.sum_union Finset.disjoint_sdiff, hx, hy, Finset.sum_singleton,
    Finset.sum_singleton] at hsum
  have hxy : x = y := hw (Nat.add_left_cancel hsum)
  rw [← hu, ← hv, hx, hy, hxy]

theorem support_card {weight : ℕ → ℕ} {total : ℕ} {rows cols : Fin 3 → Finset ℕ}
    (h : Trade weight total rows cols) : (Finset.univ.biUnion rows).card = 9 := by
  rw [Finset.card_biUnion (fun _ _ _ _ hik => h.rowDisjoint hik)]
  simp [h.rowCard]

/-- Every row and column of a trade meet in exactly one root. -/
theorem intersection_card_one {weight : ℕ → ℕ} (hw : Function.Injective weight)
    {total : ℕ} {rows cols : Fin 3 → Finset ℕ} (h : Trade weight total rows cols)
    (i j : Fin 3) : (rows i ∩ cols j).card = 1 := by
  have small (k : Fin 3) : (rows i ∩ cols k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have hsum : ∑ n ∈ rows i, weight n = ∑ n ∈ cols k, weight n := by
      rw [h.rowSum, h.colSum]
    exact h.noShared i k (equal_of_two_common hw (h.rowCard i) (h.colCard k) hsum hab ha hb)
  have cover : Finset.univ.biUnion (fun k => rows i ∩ cols k) = rows i := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, hr, _⟩ => hr, fun hr =>
      let ⟨k, hc⟩ := (h.sameSupport n).mp ⟨i, hr⟩
      ⟨k, hr, hc⟩⟩
  have hdis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun k => rows i ∩ cols k) :=
    fun _ _ _ _ hkl => (h.colDisjoint hkl).mono Finset.inter_subset_right Finset.inter_subset_right
  have counted := Finset.card_biUnion hdis
  rw [cover, h.rowCard, Fin.sum_univ_three] at counted
  have one (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
      (hs : 3 = a + b + c) : a = 1 ∧ b = 1 ∧ c = 1 := by
    repeat' constructor <;> omega
  obtain ⟨h₀, h₁, h₂⟩ := one _ _ _ (small 0) (small 1) (small 2) counted
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

theorem trade_to_grid {weight : ℕ → ℕ} (hw : Function.Injective weight)
    {total : ℕ} {rows cols : Fin 3 → Finset ℕ} (h : Trade weight total rows cols) :
    ∃ roots : Fin 3 → Fin 3 → ℕ, roots.Injective2 ∧ (∀ i j, 0 < roots i j) ∧
      (∀ i, ∑ j, weight (roots i j) = total) ∧ (∀ j, ∑ i, weight (roots i j) = total) := by
  classical
  choose roots hr using fun i j => Finset.card_eq_one.mp (intersection_card_one hw h i j)
  have entry (i j : Fin 3) : roots i j ∈ rows i ∧ roots i j ∈ cols j := by
    apply Finset.mem_inter.mp
    rw [hr]
    exact Finset.mem_singleton_self _
  have inj : roots.Injective2 := by
    intro i k j l he
    have hi := entry i j
    have hk := entry k l
    rw [← he] at hk
    exact ⟨by by_contra hik; exact Finset.disjoint_left.mp (h.rowDisjoint hik) hi.1 hk.1,
      by by_contra hjl; exact Finset.disjoint_left.mp (h.colDisjoint hjl) hi.2 hk.2⟩
  have rline (i : Fin 3) : line (roots i) = rows i := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨j, rfl⟩ := mem_line.mp hn
      exact (entry i j).1
    · rw [line_card (fun _ _ he => (inj he).2), h.rowCard]
  have cline (j : Fin 3) : line (fun i => roots i j) = cols j := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨i, rfl⟩ := mem_line.mp hn
      exact (entry i j).2
    · rw [line_card (fun _ _ he => (inj he).1), h.colCard]
  refine ⟨roots, inj, fun i j => h.positive i _ (entry i j).1, ?_, ?_⟩
  · intro i
    rw [← line_sum weight (f := roots i) (fun _ _ he => (inj he).2), rline, h.rowSum]
  · intro j
    rw [← line_sum weight (f := fun i => roots i j) (fun _ _ he => (inj he).1),
      cline, h.colSum]

theorem grid_to_trade {weight : ℕ → ℕ} {total : ℕ} {roots : Fin 3 → Fin 3 → ℕ}
    (inj : roots.Injective2) (pos : ∀ i j, 0 < roots i j)
    (rowSum : ∀ i, ∑ j, weight (roots i j) = total)
    (colSum : ∀ j, ∑ i, weight (roots i j) = total) :
    Trade weight total (fun i => line (roots i)) (fun j => line (fun i => roots i j)) := by
  have ri (i : Fin 3) : Function.Injective (roots i) := fun _ _ he => (inj he).2
  have ci (j : Fin 3) : Function.Injective (fun i => roots i j) := fun _ _ he => (inj he).1
  refine ⟨fun i => line_card (ri i), fun j => line_card (ci j), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k hik
    apply Finset.disjoint_left.mpr
    intro n hi hk
    obtain ⟨j, hj⟩ := mem_line.mp hi
    obtain ⟨l, hl⟩ := mem_line.mp hk
    exact hik (inj (hj.trans hl.symm)).1
  · intro j l hjl
    apply Finset.disjoint_left.mpr
    intro n hj hl
    obtain ⟨i, hi⟩ := mem_line.mp hj
    obtain ⟨k, hk⟩ := mem_line.mp hl
    exact hjl (inj (hi.trans hk.symm)).2
  · intro n
    simp only [mem_line]
    exact ⟨fun ⟨i, j, h⟩ => ⟨j, i, h⟩, fun ⟨j, i, h⟩ => ⟨i, j, h⟩⟩
  · intro i n hn
    obtain ⟨j, rfl⟩ := mem_line.mp hn
    exact pos i j
  · intro i
    rw [line_sum weight (ri i), rowSum]
  · intro j
    rw [line_sum weight (ci j), colSum]
  · intro i j he
    have step : ∀ k : Fin 3, k + 1 ≠ k := by decide
    have hmem : roots i (j + 1) ∈ line (roots i) := mem_line.mpr ⟨j + 1, rfl⟩
    rw [he] at hmem
    obtain ⟨k, hk⟩ := mem_line.mp hmem
    exact step j (inj hk.symm).2

theorem semiMagic_iff_trade : type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
    ∃ total rows cols, Trade (fun n => n^3) total rows cols := by
  constructor
  · rintro ⟨values, total, hinj, hcubes, hrow, hcol⟩
    choose roots pos eq using hcubes
    have hroots : roots.Injective2 := by
      intro i k j l he
      apply hinj
      rw [eq i j, eq k l, he]
    exact ⟨total, _, _, grid_to_trade hroots pos
      (fun i => by simpa only [← eq] using hrow i)
      (fun j => by simpa only [← eq] using hcol j)⟩
  · rintro ⟨total, rows, cols, h⟩
    have hc : Function.Injective (fun n : ℕ => n^3) := pow_left_injective (by decide : 3 ≠ 0)
    obtain ⟨roots, inj, pos, hrow, hcol⟩ := trade_to_grid hc h
    exact ⟨fun i j => roots i j ^ 3, total, fun i k j l he => inj (hc he),
      fun i j => ⟨roots i j, pos i j, rfl⟩, hrow, hcol⟩

#print axioms support_card
#print axioms intersection_card_one
#print axioms trade_to_grid
#print axioms grid_to_trade
#print axioms semiMagic_iff_trade

end OMA.SemiMagicCubes.WholeSquareTrades
