import Mathlib

/-! # Three labels on the grid

A labelling `κ` of the `3 × 3` grid by `Fin 3` in which every proper rectangle (two rows, two
columns) is either uniform or shows all three labels, and which uses all three labels, has no two
labels whose cell sets are both closed under rectangle completion. The finite check runs over all
`3⁹` labellings in `27` kernel slices. -/

namespace OMA.SemiMagicCubes.PlaneCubicLabels

/-- The labelling with rows `(a, b, c)`, `(d, e, f)`, `(g, h, i)`. -/
def mk (a b c d e f g h i : Fin 3) : Fin 3 → Fin 3 → Fin 3 := ![![a, b, c], ![d, e, f], ![g, h, i]]

def allL : List (Fin 3) := [0, 1, 2]

/-- The nine proper rectangles `(x, x', y, y')` with `x < x'`, `y < y'`. -/
def rectsL : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 0, 1), (0, 1, 0, 2), (0, 1, 1, 2), (0, 2, 0, 1), (0, 2, 0, 2), (0, 2, 1, 2),
    (1, 2, 0, 1), (1, 2, 0, 2), (1, 2, 1, 2)]

/-- Every proper rectangle is uniform or shows all three labels. -/
def p1b (κ : Fin 3 → Fin 3 → Fin 3) : Bool :=
  rectsL.all fun r =>
    (κ r.1 r.2.2.2 == κ r.1 r.2.2.1 && κ r.2.1 r.2.2.1 == κ r.1 r.2.2.1 &&
        κ r.2.1 r.2.2.2 == κ r.1 r.2.2.1) ||
      allL.all fun K => κ r.1 r.2.2.1 == K || κ r.1 r.2.2.2 == K || κ r.2.1 r.2.2.1 == K ||
        κ r.2.1 r.2.2.2 == K

/-- All three labels occur. -/
def usedb (κ : Fin 3 → Fin 3 → Fin 3) : Bool :=
  allL.all fun K => allL.any fun x => allL.any fun y => κ x y == K

/-- The cells of label `K` are closed under rectangle completion. -/
def rcb (κ : Fin 3 → Fin 3 → Fin 3) (K : Fin 3) : Bool :=
  allL.all fun x => allL.all fun y => allL.all fun x' => allL.all fun y' =>
    !(κ x y == K && κ x' y' == K) || κ x y' == K

/-- The checked property of one labelling. -/
def okb (κ : Fin 3 → Fin 3 → Fin 3) : Bool :=
  !(p1b κ && usedb κ) || ([(1, 2), (0, 2), (0, 1)] : List (Fin 3 × Fin 3)).all fun p =>
    !(rcb κ p.1 && rcb κ p.2)

theorem ok_000 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 0 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_001 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 0 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_002 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 0 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_010 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 1 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_011 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 1 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_012 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 1 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_020 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 2 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_021 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 2 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_022 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 0 2 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_100 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 0 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_101 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 0 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_102 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 0 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_110 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 1 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_111 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 1 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_112 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 1 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_120 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 2 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_121 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 2 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_122 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 1 2 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_200 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 0 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_201 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 0 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_202 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 0 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_210 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 1 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_211 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 1 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_212 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 1 2 d e f g h i)) = true := by
  decide +kernel

theorem ok_220 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 2 0 d e f g h i)) = true := by
  decide +kernel

theorem ok_221 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 2 1 d e f g h i)) = true := by
  decide +kernel

theorem ok_222 : allL.all (fun d => allL.all fun e => allL.all fun f => allL.all fun g =>
    allL.all fun h => allL.all fun i => okb (mk 2 2 2 d e f g h i)) = true := by
  decide +kernel


theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

theorem all_ok (a b c : Fin 3) : allL.all (fun d => allL.all fun e => allL.all fun f =>
    allL.all fun g => allL.all fun h => allL.all fun i => okb (mk a b c d e f g h i)) = true := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl
  · exact ok_000
  · exact ok_001
  · exact ok_002
  · exact ok_010
  · exact ok_011
  · exact ok_012
  · exact ok_020
  · exact ok_021
  · exact ok_022
  · exact ok_100
  · exact ok_101
  · exact ok_102
  · exact ok_110
  · exact ok_111
  · exact ok_112
  · exact ok_120
  · exact ok_121
  · exact ok_122
  · exact ok_200
  · exact ok_201
  · exact ok_202
  · exact ok_210
  · exact ok_211
  · exact ok_212
  · exact ok_220
  · exact ok_221
  · exact ok_222

theorem mem_allL (x : Fin 3) : x ∈ allL := by fin_cases x <;> simp [allL]

theorem mk_eta (κ : Fin 3 → Fin 3 → Fin 3) :
    mk (κ 0 0) (κ 0 1) (κ 0 2) (κ 1 0) (κ 1 1) (κ 1 2) (κ 2 0) (κ 2 1) (κ 2 2) = κ := by
  funext x y
  fin_cases x <;> fin_cases y <;> rfl

theorem ok_of (κ : Fin 3 → Fin 3 → Fin 3) : okb κ = true := by
  have h := all_ok (κ 0 0) (κ 0 1) (κ 0 2)
  simp only [List.all_eq_true] at h
  have := h _ (mem_allL (κ 1 0)) _ (mem_allL (κ 1 1)) _ (mem_allL (κ 1 2)) _ (mem_allL (κ 2 0)) _
    (mem_allL (κ 2 1)) _ (mem_allL (κ 2 2))
  rwa [mk_eta] at this

theorem rects_ne : ∀ r ∈ rectsL, r.1 ≠ r.2.1 ∧ r.2.2.1 ≠ r.2.2.2 := by decide

theorem p1b_of (κ : Fin 3 → Fin 3 → Fin 3)
    (h : ∀ x x' y y', x ≠ x' → y ≠ y' → (κ x y' = κ x y ∧ κ x' y = κ x y ∧ κ x' y' = κ x y) ∨
      ∀ K, κ x y = K ∨ κ x y' = K ∨ κ x' y = K ∨ κ x' y' = K) : p1b κ = true := by
  unfold p1b
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨h1, h2⟩ := rects_ne r hr
  rcases h r.1 r.2.1 r.2.2.1 r.2.2.2 h1 h2 with ⟨e1, e2, e3⟩ | hK
  · simp [e1, e2, e3]
  · rw [Bool.or_eq_true]
    right
    rw [List.all_eq_true]
    intro K _
    rcases hK K with e | e | e | e <;> simp [e]

theorem usedb_of (κ : Fin 3 → Fin 3 → Fin 3) (h : ∀ K, ∃ x y, κ x y = K) : usedb κ = true := by
  unfold usedb
  rw [List.all_eq_true]
  intro K _
  obtain ⟨x, y, hxy⟩ := h K
  rw [List.any_eq_true]
  refine ⟨x, mem_allL x, ?_⟩
  rw [List.any_eq_true]
  exact ⟨y, mem_allL y, by simp [hxy]⟩

theorem rcb_of (κ : Fin 3 → Fin 3 → Fin 3) (K : Fin 3)
    (h : ∀ x y x' y', κ x y = K → κ x' y' = K → κ x y' = K) : rcb κ K = true := by
  unfold rcb
  simp only [List.all_eq_true]
  intro x _ y _ x' _ y' _
  by_cases h1 : κ x y = K
  · by_cases h2 : κ x' y' = K
    · simp [h x y x' y' h1 h2]
    · simp [h2]
  · simp [h1]

theorem pairs_cover : ∀ B C : Fin 3, B ≠ C → ∃ p ∈ ([(1, 2), (0, 2), (0, 1)] : List (Fin 3 × Fin 3)),
    (p.1 = B ∧ p.2 = C) ∨ (p.1 = C ∧ p.2 = B) := by decide

/-- **Label exclusion.** If every proper rectangle is uniform or shows all three labels and all
three labels occur, then no two distinct labels both have rectangle-closed cell sets. -/
theorem labels_contra (κ : Fin 3 → Fin 3 → Fin 3)
    (hP1 : ∀ x x' y y', x ≠ x' → y ≠ y' → (κ x y' = κ x y ∧ κ x' y = κ x y ∧ κ x' y' = κ x y) ∨
      ∀ K, κ x y = K ∨ κ x y' = K ∨ κ x' y = K ∨ κ x' y' = K)
    (hused : ∀ K, ∃ x y, κ x y = K) {B C : Fin 3} (hBC : B ≠ C)
    (hB : ∀ x y x' y', κ x y = B → κ x' y' = B → κ x y' = B)
    (hC : ∀ x y x' y', κ x y = C → κ x' y' = C → κ x y' = C) : False := by
  have hok := ok_of κ
  rw [okb, p1b_of κ hP1, usedb_of κ hused, Bool.and_true, Bool.not_true, Bool.false_or,
    List.all_eq_true] at hok
  obtain ⟨p, hp, hpe⟩ := pairs_cover B C hBC
  have := hok p hp
  rcases hpe with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at this <;>
    simp [rcb_of κ B hB, rcb_of κ C hC] at this

end OMA.SemiMagicCubes.PlaneCubicLabels

#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_000
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_001
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_002
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_010
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_011
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_012
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_020
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_021
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_022
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_100
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_101
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_102
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_110
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_111
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_112
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_120
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_121
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_122
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_200
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_201
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_202
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_210
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_211
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_212
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_220
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_221
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_222
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.all_ok
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.ok_of
#print axioms OMA.SemiMagicCubes.PlaneCubicLabels.labels_contra
