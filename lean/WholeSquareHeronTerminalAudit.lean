import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! The two-increase restriction on the six packet slope spaces of a
physical threefold in a five-dimensional abelian coset. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTerminalAudit

private theorem strict_sup_of_not_le {S : Type*} [SemilatticeSup S] (a b : S)
    (h : ¬ b ≤ a) : a < a ⊔ b := by
  apply lt_of_le_of_ne le_sup_left
  intro eq
  apply h
  simpa only [← eq] using (le_sup_right : b ≤ a ⊔ b)

/-- Counting the first positive packet, any strict second increase
already reaches the full span. -/
theorem second_increase_is_top {I S : Type*} [SemilatticeSup S] [BoundedOrder S]
    (P : I → S) (spans : ∀ s, (∀ i, P i ≤ s) → s = ⊤)
    (budget : ∀ i j k, ⊥ < P i → P i < P i ⊔ P j →
      P i ⊔ P j < (P i ⊔ P j) ⊔ P k → False)
    {i j : I} (first : ⊥ < P i) (second : ¬ P j ≤ P i) : P i ⊔ P j = ⊤ := by
  apply spans
  intro k
  by_contra third
  exact budget i j k first (strict_sup_of_not_le _ _ second) (strict_sup_of_not_le _ _ third)

private theorem no_small_positive {S : Type*} [SemilatticeSup S] [OrderTop S]
    (r : S → ℕ) (A B : Fin 3 → S) (topRank : r ⊤ = 5)
    (supBound : ∀ a b, r (a ⊔ b) ≤ r a + r b)
    (spansB : ∀ s, (∀ j, B j ≤ s) → s = ⊤)
    (capB : ∀ j, r (B j) ≤ 3)
    (pairTop : ∀ i j, 0 < r (A i) → ¬ B j ≤ A i → A i ⊔ B j = ⊤)
    (cross : ∀ i j, r (B j) = 3 → r (A i ⊔ B j) + 1 ≤ r (A i) + r (B j))
    (i : Fin 3) : ¬ (0 < r (A i) ∧ r (A i) ≤ 2) := by
  rintro ⟨positive, small⟩
  have full : A i = ⊤ := spansB _ (fun j => by
    by_contra missing
    have eq := pairTop i j positive missing
    have sum := supBound (A i) (B j)
    rw [eq, topRank] at sum
    have cap := capB j
    have three : r (B j) = 3 := by omega
    have overlap := cross i j three
    rw [eq, topRank] at overlap
    omega)
  rw [full, topRank] at small
  omega

private theorem no_zero_packet {S : Type*} [SemilatticeSup S] [BoundedOrder S]
    (r : S → ℕ) (A B : Fin 3 → S) (rankStrict : StrictMono r)
    (bottomRank : r ⊥ = 0) (topRank : r ⊤ = 5)
    (spansB : ∀ s, (∀ j, B j ≤ s) → s = ⊤)
    (capB : ∀ j, r (B j) ≤ 3)
    (noSmallB : ∀ j, ¬ (0 < r (B j) ∧ r (B j) ≤ 2))
    (cross : ∀ i j, r (B j) = 3 → r (A i ⊔ B j) + 1 ≤ r (A i) + r (B j))
    (i : Fin 3) : r (A i) ≠ 0 := by
  intro zero
  have full : (⊥ : S) = ⊤ := spansB _ (fun j => by
    by_contra nonzero
    have grows := rankStrict (strict_sup_of_not_le ⊥ (B j) nonzero)
    rw [bot_sup_eq, bottomRank] at grows
    have cap := capB j
    have noSmall := noSmallB j
    have three : r (B j) = 3 := by omega
    have overlap := cross i j three
    have above := rankStrict.monotone (le_sup_right : B j ≤ A i ⊔ B j)
    omega)
  have impossible := congrArg r full
  rw [bottomRank, topRank] at impossible
  omega

/-- Each axis spans the full space. A full-rank packet shares a nonzero
crossing slope with every perpendicular packet. The two-increase
budget forces all six packet ranks to be three and supplies a
perpendicular pair spanning five. -/
theorem fivefold_cross_certificate {S : Type*} [SemilatticeSup S] [BoundedOrder S]
    (r : S → ℕ) (R C : Fin 3 → S) (rankStrict : StrictMono r)
    (bottomRank : r ⊥ = 0) (topRank : r ⊤ = 5)
    (supBound : ∀ a b, r (a ⊔ b) ≤ r a + r b)
    (spansR : ∀ s, (∀ i, R i ≤ s) → s = ⊤)
    (spansC : ∀ s, (∀ j, C j ≤ s) → s = ⊤)
    (capR : ∀ i, r (R i) ≤ 3) (capC : ∀ j, r (C j) ≤ 3)
    (cross : ∀ i j, (r (R i) = 3 ∨ r (C j) = 3) →
      r (R i ⊔ C j) + 1 ≤ r (R i) + r (C j))
    (budget : ∀ i j k : Fin 3 ⊕ Fin 3,
      ⊥ < Sum.elim R C i → Sum.elim R C i < Sum.elim R C i ⊔ Sum.elim R C j →
      Sum.elim R C i ⊔ Sum.elim R C j <
        (Sum.elim R C i ⊔ Sum.elim R C j) ⊔ Sum.elim R C k → False) :
    (∀ i, r (R i) = 3) ∧ (∀ j, r (C j) = 3) ∧ ∃ i j, R i ⊔ C j = ⊤ := by
  have spans : ∀ s, (∀ k, Sum.elim R C k ≤ s) → s = ⊤ :=
    fun s h => spansR s (fun i => h (.inl i))
  have positive (x : S) (hx : 0 < r x) : ⊥ < x := by
    apply lt_of_le_of_ne bot_le
    intro eq
    rw [← eq, bottomRank] at hx
    omega
  have pairRC (i j) (hi : 0 < r (R i)) (hj : ¬ C j ≤ R i) : R i ⊔ C j = ⊤ :=
    second_increase_is_top (Sum.elim R C) spans budget (i := .inl i) (j := .inr j)
      (positive _ hi) hj
  have pairCR (i j) (hi : 0 < r (C i)) (hj : ¬ R j ≤ C i) : C i ⊔ R j = ⊤ :=
    second_increase_is_top (Sum.elim R C) spans budget (i := .inr i) (j := .inl j)
      (positive _ hi) hj
  have crossRC (i j) (h : r (C j) = 3) := cross i j (Or.inr h)
  have crossCR (i j) (h : r (R j) = 3) :
      r (C i ⊔ R j) + 1 ≤ r (C i) + r (R j) := by
    simpa only [sup_comm, Nat.add_comm] using cross j i (Or.inl h)
  have smallR := no_small_positive r R C topRank supBound spansC capC pairRC crossRC
  have smallC := no_small_positive r C R topRank supBound spansR capR pairCR crossCR
  have zeroR := no_zero_packet r R C rankStrict bottomRank topRank spansC capC smallC crossRC
  have zeroC := no_zero_packet r C R rankStrict bottomRank topRank spansR capR smallR crossCR
  have threeR (i) : r (R i) = 3 := by have := capR i; have := smallR i; have := zeroR i; omega
  have threeC (j) : r (C j) = 3 := by have := capC j; have := smallC j; have := zeroC j; omega
  refine ⟨threeR, threeC, ?_⟩
  by_contra! noCross
  have full : R 0 = ⊤ := spansC _ (fun j => by
    by_contra missing
    exact noCross 0 j (pairRC 0 j (by rw [threeR]; decide) missing))
  have rankEq := congrArg r full
  rw [threeR, topRank] at rankEq
  omega

#print axioms second_increase_is_top
#print axioms fivefold_cross_certificate

end OMA.SemiMagicCubes.WholeSquareHeronTerminalAudit
