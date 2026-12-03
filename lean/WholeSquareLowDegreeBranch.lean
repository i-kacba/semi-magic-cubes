import TwistedCubicGeometry

/-! Endpoint supports and contact orders for a degree-three cube projection. -/

namespace OMA.SemiMagicCubes.WholeSquareLowDegreeBranch

open Polynomial TwistedCubicGeometry OMA.SemiMagicCubes.ConicSection

theorem deck_multipliers_ne {K : Type*} [Field K] {z : K}
    (h : z ^ 3 = 1) (hne : z ≠ 1) : z ≠ z⁻¹ := by
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at h
  intro e
  have h₂ : z ^ 2 = 1 := by
    calc
      z ^ 2 = z⁻¹ * z := by rw [← e, sq]
      _ = 1 := inv_mul_cancel₀ hz
  apply hne
  rwa [pow_succ z 2, h₂, one_mul] at h

abbrev Mask := Fin 3 → Fin 3 → Bool

def ClosedZeros (M : Mask) : Prop :=
  ∀ i k j l, M i l = false → M k j = false → M k l = false → M i j = false

def RectangleFree (M : Mask) : Prop :=
  ∀ i k j l, i ≠ k → j ≠ l →
    M i j = true → M k l = true → M i l = true → M k j = true → False

def Occupied (M : Mask) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun ij => M ij.1 ij.2

def FullRow (M : Mask) (i : Fin 3) : Prop :=
  ∀ k j, M k j = decide (k = i)

def FullCol (M : Mask) (j : Fin 3) : Prop :=
  ∀ i l, M i l = decide (l = j)

def Arms (M : Mask) (i j : Fin 3) : Prop :=
  ∀ k l, M k l = decide ((k = i ∧ l ≠ j) ∨ (k ≠ i ∧ l = j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem small_support :
    ∀ M : Mask, ClosedZeros M → (∀ i j, M i j = false) ∨
      5 ≤ (Occupied M).card ∨ (∃ i, FullRow M i) ∨ (∃ j, FullCol M j) ∨
        ∃ i j, Arms M i j := by
  unfold ClosedZeros FullRow FullCol Arms
  decide +kernel

private theorem closedZeros_transpose {M : Mask} (h : ClosedZeros M) :
    ClosedZeros (fun i j => M j i) := by
  intro i k j l a b c
  exact h j l i k b a c

private theorem rectangleFree_transpose {M : Mask} (h : RectangleFree M) :
    RectangleFree (fun i j => M j i) := by
  intro i k j l hik hjl a b c d
  exact h j l i k hjl hik a b d c

private theorem parallel_row {M N : Mask} {i : Fin 3} (row : FullRow M i)
    (disj : ∀ k l, M k l = true → N k l = false)
    (closed : ClosedZeros N) (free : RectangleFree N)
    (hne : ∃ k l, N k l = true) : ∃ k, i ≠ k ∧ FullRow N k := by
  have zero : ∀ l, N i l = false := fun l => disj i l (by rw [row i l]; simp)
  have full : ∀ k l, N k l = true → ∀ j, N k j = true := by
    intro k l hl j
    cases h : N k j
    · have h' := closed k i l j h (zero l) (zero j)
      simp [hl] at h'
    · rfl
  obtain ⟨k, l, hl⟩ := hne
  have hik : i ≠ k := by
    rintro rfl
    simp [zero] at hl
  refine ⟨k, hik, ?_⟩
  intro a b
  by_cases ha : a = k
  · subst a
    simpa using full k l hl b
  · cases hb : N a b
    · simp [ha]
    · exact (free a k 0 1 ha (by decide)
        (full a b hb 0) (full k l hl 1) (full a b hb 1) (full k l hl 0)).elim

private theorem no_disjoint_arms {M N : Mask} {i j : Fin 3} (arms : Arms M i j)
    (disj : ∀ k l, M k l = true → N k l = false)
    (closed : ClosedZeros N) (free : RectangleFree N)
    (hne : ∃ k l, N k l = true) : False := by
  have rowZero : ∀ l, l ≠ j → N i l = false := fun l h =>
    disj i l (by rw [arms i l]; simp [h])
  have colZero : ∀ k, k ≠ i → N k j = false := fun k h =>
    disj k j (by rw [arms k j]; simp [h])
  have hcenter : N i j = true := by
    cases hc : N i j
    · exfalso
      obtain ⟨k, l, h⟩ := hne
      by_cases hk : k = i
      · subst k
        by_cases hl : l = j
        · subst l
          simp [hc] at h
        · simp [rowZero l hl] at h
      · by_cases hl : l = j
        · subst l
          simp [colZero k hk] at h
        · have hz := closed k i l j (colZero k hk) (rowZero l hl) hc
          simp [hz] at h
    · rfl
  have corner : ∀ k l, k ≠ i → l ≠ j → N k l = true := by
    intro k l hk hl
    cases hz : N k l
    · have h := closed i k j l (rowZero l hl) (colZero k hk) hz
      simp [hcenter] at h
    · rfl
  have hi : i ≠ i + 1 := fin3_ne_succ i
  have hj : j ≠ j + 1 := fin3_ne_succ j
  obtain ⟨k, hik, hk⟩ := fin3_third i (i + 1) hi
  obtain ⟨l, hjl, hl⟩ := fin3_third j (j + 1) hj
  exact free (i + 1) k (j + 1) l hk hl
    (corner _ _ hi.symm hj.symm) (corner _ _ hik.symm hjl.symm)
    (corner _ _ hi.symm hjl.symm) (corner _ _ hik.symm hj.symm)

theorem parallel_supports {M N : Mask}
    (cm : ClosedZeros M) (cn : ClosedZeros N)
    (rm : RectangleFree M) (rn : RectangleFree N)
    (hm : ∃ i j, M i j = true) (hn : ∃ i j, N i j = true)
    (disj : ∀ i j, M i j = true → N i j = false) :
    (∃ i k, i ≠ k ∧ FullRow M i ∧ FullRow N k) ∨
      ∃ j l, j ≠ l ∧ FullCol M j ∧ FullCol N l := by
  have flip : ∀ i j, N i j = true → M i j = false := by
    intro i j h
    cases e : M i j
    · rfl
    · have h' := disj i j e
      simp [h] at h'
  have bound : (Occupied M).card + (Occupied N).card ≤ 9 := by
    have hd : Disjoint (Occupied M) (Occupied N) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h₁ h₂
      simp only [Occupied, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have h := disj i j h₁
      simp [h₂] at h
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  rcases small_support M cm with empty | large | ⟨i, row⟩ | ⟨j, col⟩ | ⟨i, j, arms⟩
  · obtain ⟨i, j, h⟩ := hm
    simp [empty] at h
  · rcases small_support N cn with empty | large' | ⟨i, row⟩ | ⟨j, col⟩ | ⟨i, j, arms⟩
    · obtain ⟨i, j, h⟩ := hn
      simp [empty] at h
    · omega
    · obtain ⟨k, h, row'⟩ := parallel_row row flip cm rm hm
      exact Or.inl ⟨k, i, h.symm, row', row⟩
    · have row : FullRow (fun a b => N b a) j := fun a b => col b a
      obtain ⟨l, h, col'⟩ := parallel_row row (fun i j => flip j i)
        (closedZeros_transpose cm) (rectangleFree_transpose rm)
        (by obtain ⟨i, j, h⟩ := hm; exact ⟨j, i, h⟩)
      exact Or.inr ⟨l, j, h.symm, (fun a b => col' b a), col⟩
    · exact (no_disjoint_arms arms flip cm rm hm).elim
  · obtain ⟨k, h, row'⟩ := parallel_row row disj cn rn hn
    exact Or.inl ⟨i, k, h, row, row'⟩
  · have row : FullRow (fun a b => M b a) j := fun a b => col b a
    obtain ⟨l, h, col'⟩ := parallel_row row (fun i j => disj j i)
      (closedZeros_transpose cn) (rectangleFree_transpose rn)
      (by obtain ⟨i, j, h⟩ := hn; exact ⟨j, i, h⟩)
    exact Or.inr ⟨j, l, h, col, (fun a b => col' b a)⟩
  · exact (no_disjoint_arms arms disj cn rn hn).elim

/-- The cells which survive at the origin of one endpoint chart. -/
noncomputable def endpointMask (f : Fin 3 → Fin 3 → ℝ[X]) : Mask := by
  classical
  exact fun i j => decide ((f i j).eval 0 ≠ 0)

@[simp] theorem endpointMask_true {f : Fin 3 → Fin 3 → ℝ[X]} {i j : Fin 3} :
    endpointMask f i j = true ↔ (f i j).eval 0 ≠ 0 := by
  classical
  simp [endpointMask]

@[simp] theorem endpointMask_false {f : Fin 3 → Fin 3 → ℝ[X]} {i j : Fin 3} :
    endpointMask f i j = false ↔ (f i j).eval 0 = 0 := by
  classical
  simp [endpointMask]

private theorem endpoint_closed {f : Fin 3 → Fin 3 → ℝ[X]} {t : ℝ} (F : TwGrid f t) :
    ClosedZeros (endpointMask f) := by
  intro i k j l a b c
  simp only [endpointMask_false] at a b c ⊢
  have h := congrArg (eval (0 : ℝ)) (F.rect i k j l)
  have e : (f i j).eval 0 ^ 3 = 0 := by simpa [a, b, c] using h
  apply cube_inj
  simpa using e

private theorem endpoint_free {f : Fin 3 → Fin 3 → ℝ[X]} {t : ℝ} (F : TwGrid f t)
    {p q : ℝ[X]} (span : ∀ i j, (f i j).eval 0 ≠ 0 →
      ∃ a b : ℝ, f i j = C a * p + C b * q) : RectangleFree (endpointMask f) := by
  intro i k j l hik hjl a b c d
  obtain ⟨_, _, ha⟩ := span _ _ (endpointMask_true.mp a)
  obtain ⟨_, _, hb⟩ := span _ _ (endpointMask_true.mp b)
  obtain ⟨_, _, hc⟩ := span _ _ (endpointMask_true.mp c)
  obtain ⟨_, _, hd⟩ := span _ _ (endpointMask_true.mp d)
  exact F.no_rank_two hik hjl ha hb hc hd

theorem endpoint_supports {f g : Fin 3 → Fin 3 → ℝ[X]} {t u : ℝ}
    (F : TwGrid f t) (G : TwGrid g u) {p q v w : ℝ[X]}
    (sf : ∀ i j, (f i j).eval 0 ≠ 0 → ∃ a b : ℝ, f i j = C a * p + C b * q)
    (sg : ∀ i j, (g i j).eval 0 ≠ 0 → ∃ a b : ℝ, g i j = C a * v + C b * w)
    (ef : ∃ i j, (f i j).eval 0 ≠ 0) (eg : ∃ i j, (g i j).eval 0 ≠ 0)
    (disj : ∀ i j, (f i j).eval 0 ≠ 0 → (g i j).eval 0 = 0) :
    (∃ i k, i ≠ k ∧ FullRow (endpointMask f) i ∧ FullRow (endpointMask g) k) ∨
      ∃ j l, j ≠ l ∧ FullCol (endpointMask f) j ∧ FullCol (endpointMask g) l := by
  apply parallel_supports (endpoint_closed F) (endpoint_closed G)
    (endpoint_free F sf) (endpoint_free G sg)
  · simpa only [endpointMask_true] using ef
  · simpa only [endpointMask_true] using eg
  · simpa only [endpointMask_true, endpointMask_false] using disj

theorem cube_contact {P Q : ℝ[X]} (h : X ^ 6 ∣ (X * P) ^ 3 - (X * Q) ^ 3) :
    P.eval 0 = Q.eval 0 := by
  obtain ⟨K, hK⟩ := h
  have he : X ^ 3 * (P ^ 3 - Q ^ 3) = X ^ 3 * (X ^ 3 * K) := by
    linear_combination hK
  have h' := mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R := ℝ))) he
  have ev := congrArg (eval (0 : ℝ)) h'
  simp at ev
  exact cube_inj (sub_eq_zero.mp ev)

private theorem cube_gap {P Q : ℝ[X]} (hp : X ^ 2 ∣ P) (hq : X ^ 2 ∣ Q) :
    X ^ 6 ∣ P ^ 3 - Q ^ 3 := by
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, rfl⟩ := hq
  exact ⟨p ^ 3 - q ^ 3, by ring⟩

private theorem horizontal_gap {f : Fin 3 → Fin 3 → ℝ[X]} {t : ℝ}
    (G : TwGrid f t) (i k j l : Fin 3) :
    f i j ^ 3 - f i l ^ 3 = f k j ^ 3 - f k l ^ 3 := by
  linear_combination G.rect i k j l

private theorem scalar_cells_distinct {f : Fin 3 → Fin 3 → ℝ[X]} {t : ℝ}
    (G : TwGrid f t) {i j l : Fin 3} {p : ℝ[X]} {a b : ℝ}
    (hj : f i j = C a * p) (hl : f i l = C b * p) : j = l := by
  by_contra h
  have ha : a ≠ 0 := by
    rintro rfl
    exact G.ne_zero i j (by simp [hj])
  apply G.nonproportional (i := i) (j := j) (k := i) (l := l) (by simp [h]) (b / a)
  rw [hj, hl, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ ha]

private theorem quartic_pair :
    ∀ k : Fin 3 → Fin 3, Function.Injective k →
      ∃ j l, j ≠ l ∧ k j = 1 ∧ k l = 2 := by decide +kernel

def quarticPower (k : Fin 3) : ℕ :=
  if k = 0 then 1 else if k = 1 then 3 else 2

/-- In the chart (t=1), the row supported at (t=0) has the common
leading coefficient (a). The row absent at both endpoints consists of monomials. -/
theorem quartic_rows {f : Fin 3 → Fin 3 → ℝ[X]} {t a : ℝ} (G : TwGrid f t)
    {i k : Fin 3} {b c : Fin 3 → ℝ} {kind : Fin 3 → Fin 3}
    (hi : ∀ j, f i j = X * (C a * X ^ 3 + C (b j)))
    (hk : ∀ j, f k j = C (c j) * X ^ quarticPower (kind j)) : False := by
  have inj : Function.Injective kind := by
    intro j l e
    exact scalar_cells_distinct G (hk j) (by rw [hk l, e])
  obtain ⟨j, l, hjl, ej, el⟩ := quartic_pair kind inj
  have dj : X ^ 2 ∣ f k j := ⟨C (c j) * X, by simp [hk, ej, quarticPower]; ring⟩
  have dl : X ^ 2 ∣ f k l := ⟨C (c l), by simp [hk, el, quarticPower]⟩
  have hd := cube_gap dj dl
  rw [← horizontal_gap G i k j l, hi, hi] at hd
  have hb := cube_contact hd
  simp at hb
  exact G.val_ne (i := i) (i' := i) (j := j) (j' := l) (by simp [hjl])
    (by rw [hi, hi, hb])

private theorem quintic_middle :
    ∀ k : Fin 3 → Fin 3, (∀ j l, k j = k l → k j ≠ 2 → j = l) →
      ∃ j, k j = 2 := by decide +kernel

private theorem exterior_kind : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 := by decide

/-- After dividing by (X) in each endpoint chart, with the (t=1)
chart first. Kinds 0 and 1 belong to the two exterior residue classes. -/
noncomputable def quinticTails (kind : Fin 3) (a b : ℝ) : ℝ[X] × ℝ[X] :=
  if kind = 0 then (C a * X, C a * X ^ 2)
  else if kind = 1 then (C a * X ^ 2, C a * X)
  else (C a * X ^ 3 + C b, C b * X ^ 3 + C a)

/-- Two endpoint contacts make the constants in the tails agree
throughout the row absent at both endpoints. -/
theorem quintic_rows {f g : Fin 3 → Fin 3 → ℝ[X]} {t u : ℝ}
    (F : TwGrid f t) (G : TwGrid g u) {i h k : Fin 3}
    {a b : Fin 3 → ℝ} {kind : Fin 3 → Fin 3}
    (di : ∀ j, X ^ 2 ∣ f i j) (dh : ∀ j, X ^ 2 ∣ g h j)
    (hf : ∀ j, f k j = X * (quinticTails (kind j) (a j) (b j)).1)
    (hg : ∀ j, g k j = X * (quinticTails (kind j) (a j) (b j)).2) : False := by
  have sameKind : ∀ j l, kind j = kind l → kind j ≠ 2 → j = l := by
    intro j l e h₂
    rcases exterior_kind (kind j) h₂ with h₀ | h₁
    · apply scalar_cells_distinct F (i := k) (p := X ^ 2) (a := a j) (b := a l)
      · simp [hf, quinticTails, h₀]
        ring
      · simp [hf, quinticTails, ← e, h₀]
        ring
    · apply scalar_cells_distinct F (i := k) (p := X ^ 3) (a := a j) (b := a l)
      · simp [hf, quinticTails, h₁]
        ring
      · simp [hf, quinticTails, ← e, h₁]
        ring
  let tail := fun j => quinticTails (kind j) (a j) (b j)
  have sameFirst (j l : Fin 3) : (tail j).1.eval 0 = (tail l).1.eval 0 := by
    have hd := cube_gap (di j) (di l)
    rw [horizontal_gap F i k j l, hf, hf] at hd
    exact cube_contact hd
  have sameSecond (j l : Fin 3) : (tail j).2.eval 0 = (tail l).2.eval 0 := by
    have hd := cube_gap (dh j) (dh l)
    rw [horizontal_gap G h k j l, hg, hg] at hd
    exact cube_contact hd
  obtain ⟨j, hj⟩ := quintic_middle kind sameKind
  have middle (l : Fin 3) : kind l = 2 := by
    by_contra hl
    have es := sameFirst j l
    have et := sameSecond j l
    rcases exterior_kind (kind l) hl with h₀ | h₁
    · simp [tail, quinticTails, hj, h₀] at es et
      exact F.ne_zero k j (by simp [hf, quinticTails, hj, es, et])
    · simp [tail, quinticTails, hj, h₁] at es et
      exact F.ne_zero k j (by simp [hf, quinticTails, hj, es, et])
  have es := sameFirst 0 1
  have et := sameSecond 0 1
  simp [tail, quinticTails, middle] at es et
  exact F.val_ne (i := k) (i' := k) (j := 0) (j' := 1)
    (fun e => (by decide : (0 : Fin 3) ≠ 1) e.2)
    (by simp [hf, quinticTails, middle, es, et])

#print axioms deck_multipliers_ne
#print axioms parallel_supports
#print axioms endpoint_supports
#print axioms cube_contact
#print axioms quartic_rows
#print axioms quintic_rows

end OMA.SemiMagicCubes.WholeSquareLowDegreeBranch
