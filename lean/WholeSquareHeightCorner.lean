import WholeSquareHeightLayers

/-! Counting a single exact-height layer from its maximal corner. -/
namespace OMA.SemiMagicCubes.WholeSquareHeightCorner

open ResearchClaims WholeSquareHeightLayers WholeSquareThirdStarts AxialSearch

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private structure GapPair (D : ℤ) where
  low : ℤ
  high : ℤ
  pos : 0 < low
  lt : low < high
  gap : high^3-low^3 = D

private def GapPair.step {D : ℤ} (p : GapPair D) : ℤ := p.high-p.low

private theorem step_dvd {D : ℤ} (p : GapPair D) : p.step ∣ D := by
  have e : p.low + p.step = p.high := by dsimp [GapPair.step]; omega
  have h : p.step ∣ (p.low+p.step)^3-p.low^3 :=
    (WholeSquareSumsetAmplification.gap_step_injective p.pos p.pos
      (show 0 < p.step from sub_pos.mpr p.lt) rfl).1
  rwa [e,p.gap] at h

private theorem pair_from_step {D : ℤ} {p q : GapPair D} (he : p.step = q.step) :
    p.low = q.low ∧ p.high = q.high := by
  have ep : p.low + p.step = p.high := by dsimp [GapPair.step]; omega
  have eq : q.low + p.step = q.high := by
    rw [he]
    dsimp [GapPair.step]
    omega
  have h := WholeSquareSumsetAmplification.gap_step_injective p.pos q.pos
    (show 0 < p.step from sub_pos.mpr p.lt) (show (p.low+p.step)^3-p.low^3 = (q.low+p.step)^3-q.low^3 by
      rw [ep,eq,p.gap,q.gap])
  have l := h.2
  exact ⟨l,by omega⟩

private def divisorStep {D : ℤ} (dp : 0 < D) (p : GapPair D) : ↥(D.toNat.divisors) := by
  have pp : 0 < p.step := sub_pos.mpr p.lt
  have dv : (p.step.toNat : ℤ) ∣ (D.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg dp.le,Int.toNat_of_nonneg pp.le]
    exact step_dvd p
  exact ⟨p.step.toNat,Nat.mem_divisors.mpr ⟨by exact_mod_cast dv,by omega⟩⟩

private noncomputable def digit {D : ℤ} {M : ℕ} (dp : 0 < D)
    (cap : D.toNat.divisors.card ≤ M) (p : GapPair D) : Fin M :=
  Fin.castLE (by simpa using cap) (Fintype.equivFin ↥(D.toNat.divisors) (divisorStep dp p))

private theorem digit_spec {D E : ℤ} {M : ℕ} (de : D = E)
    (dp : 0 < D) (ep : 0 < E) (dc : D.toNat.divisors.card ≤ M) (ec : E.toNat.divisors.card ≤ M)
    (p : GapPair D) (q : GapPair E) (h : digit dp dc p = digit ep ec q) :
    p.low = q.low ∧ p.high = q.high := by
  subst E
  unfold digit at h
  have e := (Fintype.equivFin ↥(D.toNat.divisors)).injective ((Fin.castLE_injective _) h)
  have eq := congrArg Subtype.val e
  change p.step.toNat = q.step.toNat at eq
  have pp : 0 < p.step := sub_pos.mpr p.lt
  have qp : 0 < q.step := sub_pos.mpr q.lt
  exact pair_from_step (by omega)

private def vertical {N : ℕ} (G : ExactGrid N) : ℤ := (N:ℤ)^3 - G.val 1 2^3

private def horizontal {N : ℕ} (G : ExactGrid N) : ℤ := (N:ℤ)^3 - G.val 2 1^3

private def verticalPair {N : ℕ} (G : ExactGrid N) (j : I) : GapPair (vertical G) where
  low := G.val 1 j
  high := G.val 2 j
  pos := G.property.1.2.1 1 j
  lt := G.property.1.2.2.2.1 j (by decide)
  gap := by
    unfold vertical
    have e : G.val 2 2^3 = (N:ℤ)^3 := congrArg (fun t : ℤ => t^3) G.property.2
    linarith only [e,rectangle G.property.1 2 1 j 2]

private def horizontalPair {N : ℕ} (G : ExactGrid N) (i : I) : GapPair (horizontal G) where
  low := G.val i 1
  high := G.val i 2
  pos := G.property.1.2.1 i 1
  lt := G.property.1.2.2.1 i (by decide)
  gap := by
    unfold horizontal
    have e : G.val 2 2^3 = (N:ℤ)^3 := congrArg (fun t : ℤ => t^3) G.property.2
    linarith only [e,rectangle G.property.1 i 2 2 1]

private theorem gap_pos {D : ℤ} (p : GapPair D) : 0 < D :=
  p.gap ▸ sub_pos.mpr (cube_mono p.lt)

private theorem gap_cap {N M : ℕ} (cap : ∀ D ∈ Finset.Icc 1 (N^3), D.divisors.card ≤ M)
    {D x : ℤ} (dp : 0 < D) (xp : 0 < x) (eq : D = (N:ℤ)^3-x^3) : D.toNat.divisors.card ≤ M := by
  apply cap
  apply Finset.mem_Icc.mpr
  refine ⟨by omega,?_⟩
  have e : (D.toNat : ℤ) ≤ (N:ℤ)^3 := by
    rw [Int.toNat_of_nonneg dp.le,eq]
    exact sub_le_self _ (pow_nonneg xp.le 3)
  exact_mod_cast e

/-- With the maximum fixed, the last root of the middle row and three gap
divisors determine the entire grid. This gives a pointwise divisor-count bound. -/
theorem layer_le_divisor_cube (N M : ℕ)
    (cap : ∀ D ∈ Finset.Icc 1 (N^3), D.divisors.card ≤ M) : layerCount N ≤ N * M^3 := by
  let vpos (G : ExactGrid N) := gap_pos (verticalPair G 0)
  let hpos (G : ExactGrid N) := gap_pos (horizontalPair G 0)
  let vcap (G : ExactGrid N) := gap_cap cap (vpos G) (G.property.1.2.1 1 2) rfl
  let hcap (G : ExactGrid N) := gap_cap cap (hpos G) (G.property.1.2.1 2 1) rfl
  let encode (G : ExactGrid N) : Fin N × Fin M × Fin M × Fin M :=
    (⟨(G.val 1 2).toNat,by
      have h : G.val 1 2 < G.val 2 2 := G.property.1.2.2.2.1 2 (by decide)
      have e := G.property.2
      have p := G.property.1.2.1 1 2
      omega⟩,
      digit (vpos G) (vcap G) (verticalPair G 1),
      digit (vpos G) (vcap G) (verticalPair G 0),
      digit (hpos G) (hcap G) (horizontalPair G 0))
  have inj : Function.Injective encode := by
    intro G H eq
    have e₁ := congrArg (fun z : Fin N × Fin M × Fin M × Fin M => z.1.val) eq
    change (G.val 1 2).toNat = (H.val 1 2).toNat at e₁
    have z₁₂ : G.val 1 2 = H.val 1 2 := by
      have gp := G.property.1.2.1 1 2
      have hp := H.property.1.2.1 1 2
      omega
    have ve : vertical G = vertical H := by unfold vertical; rw [z₁₂]
    obtain ⟨z₁₁,z₂₁⟩ := digit_spec ve (vpos G) (vpos H) (vcap G) (vcap H)
      (verticalPair G 1) (verticalPair H 1)
      (congrArg (fun z => z.2.1) eq)
    obtain ⟨z₁₀,z₂₀⟩ := digit_spec ve (vpos G) (vpos H) (vcap G) (vcap H)
      (verticalPair G 0) (verticalPair H 0)
      (congrArg (fun z => z.2.2.1) eq)
    change G.val 2 1 = H.val 2 1 at z₂₁
    have he : horizontal G = horizontal H := by unfold horizontal; rw [z₂₁]
    obtain ⟨z₀₁,z₀₂⟩ := digit_spec he (hpos G) (hpos H) (hcap G) (hcap H)
      (horizontalPair G 0) (horizontalPair H 0)
      (congrArg (fun z => z.2.2.2) eq)
    change G.val 2 0 = H.val 2 0 at z₂₀
    change G.val 0 1 = H.val 0 1 at z₀₁
    have z₂₂ : G.val 2 2 = H.val 2 2 := G.property.2.trans H.property.2.symm
    have z₀₀ : G.val 0 0 = H.val 0 0 := by
      apply cube_mono.injective
      have r := rectangle G.property.1 0 2 0 1
      rw [z₂₀,z₂₁,z₀₁] at r
      linarith only [r,rectangle H.property.1 0 2 0 1]
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;> first
      | exact z₀₀
      | exact z₀₁
      | exact z₀₂
      | exact z₁₀
      | exact z₁₁
      | exact z₁₂
      | exact z₂₀
      | exact z₂₁
      | exact z₂₂
  simpa [layerCount,Nat.card_prod,pow_succ,Nat.mul_assoc] using
    (Nat.card_le_card_of_injective encode inj)

def cornerArray (a u v z x b w y n : ℤ) : Grid ℤ :=
  ![![a,u,v], ![z,x,b], ![w,y,n]]

/-- The cube condition on the missing corner is the fourth independent rectangle equation. -/
theorem corner_rectangles_iff (a u v z x b w y n : ℤ) :
    let g := cornerArray a u v z x b w y n
    (∀ i j, g i j^3 + g 0 0^3 = g i 0^3 + g 0 j^3) ↔
      y^3-x^3 = n^3-b^3 ∧ w^3-z^3 = n^3-b^3 ∧
      v^3-u^3 = n^3-y^3 ∧ a^3 = u^3+w^3-y^3 := by
  dsimp only
  constructor
  · intro h
    have r₁ := h 1 1
    have r₂ := h 1 2
    have r₃ := h 2 1
    have r₄ := h 2 2
    simp [cornerArray] at r₁ r₂ r₃ r₄
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r₁,r₂,r₃,r₄]
  · rintro ⟨h₁,h₂,h₃,h₄⟩ i j
    fin_cases i <;> fin_cases j <;> simp [cornerArray] <;> linarith only [h₁,h₂,h₃,h₄]

#print axioms corner_rectangles_iff
#print axioms layer_le_divisor_cube
#print axioms WholeSquareSumsetAmplification.gap_step_injective
#print axioms AxialSearch.rectangle
#print axioms WholeSquareSharpAxialGap.axial_bound

end OMA.SemiMagicCubes.WholeSquareHeightCorner
