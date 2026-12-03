import WholeSquareRectangleContent

/-! Products over all inert nonunit rectangles, sharing the root-step bound with pairs. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleContent

open ResearchClaims WholeSquarePairContentHeight
open WholeSquareMixedResidualHeight (minGap minGap_axial minGap_pos)
open scoped BigOperators

noncomputable section

private theorem other_label : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide

private theorem block_unique {g : Grid ℤ} {p : ℕ} {q w : Fin 3 × Fin 3}
    (hq : Block p g q) (hw : Block p g w) : q = w := by
  apply Prod.ext
  · by_contra hn
    obtain ⟨j, hj, hj'⟩ := other_label q.2 w.2
    exact hq.outsideRow j hj (hw.inside _ _ hn hj')
  · by_contra hn
    obtain ⟨i, hi, hi'⟩ := other_label q.1 w.1
    exact hq.outsideCol i hi (hw.inside _ _ hi' hn)

/-- Every eligible inert prime is selected at its unique rectangle. -/
def blockPrimes (g : Grid ℤ) (q : Fin 3 × Fin 3) : Finset ℕ := by
  classical
  exact (g (indexPair (blockPair q.1)).1 (indexPair (blockPair q.2)).1).natAbs.primeFactors.filter
    fun p => p % 3 = 2 ∧ Block p g q

theorem mem_blockPrimes {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3 × Fin 3) (p : ℕ) :
    p ∈ blockPrimes g q ↔ p.Prime ∧ p % 3 = 2 ∧ Block p g q := by
  classical
  constructor
  · intro hm
    obtain ⟨hp, h⟩ := Finset.mem_filter.mp hm
    exact ⟨Nat.prime_of_mem_primeFactors hp, h⟩
  · rintro ⟨hp, hi, h⟩
    have hd := h.inside _ _ (blockPair_ne q.1).1 (blockPair_ne q.2).1
    have hn := (hg.2.1 (indexPair (blockPair q.1)).1 (indexPair (blockPair q.2)).1).ne'
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hd, by simpa using hn⟩, hi, h⟩

theorem block_no_pair {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    {q : Fin 3 × Fin 3} (h : Block p g q) (r j : Fin 3) : p ∉ pairPrimes g r j := by
  intro hp
  obtain ⟨_, _, hi, hk, units⟩ := (mem_pairPrimes hg r j p).mp hp
  let i := (indexPair r).1
  let k := (indexPair r).2
  have hik : i ≠ k := by fin_cases r <;> decide
  change (p : ℤ) ∣ g i j at hi
  change (p : ℤ) ∣ g k j at hk
  by_cases il : i = q.1
  · by_cases jl : j = q.2
    · exact h.outsideCol k (fun e => hik (il.trans e.symm)) (jl ▸ hk)
    · exact h.outsideRow j jl (il ▸ hi)
  · by_cases kl : k = q.1
    · by_cases jl : j = q.2
      · exact h.outsideCol i il (jl ▸ hi)
      · exact h.outsideRow j jl (kl ▸ hk)
    · obtain ⟨l, hl, hl'⟩ := other_label j q.2
      exact (units l hl).1 (h.inside i l il hl')

def blockProduct (g : Grid ℤ) (e : (Fin 3 × Fin 3) → ℕ → ℕ) : ℤ :=
  ∏ q, ∏ p ∈ blockPrimes g q, (p : ℤ)^e q p

/-- The product of `p^(2m + (t - τ))` using natural subtraction. -/
def budget (g : Grid ℤ) : ℤ := blockProduct g (exponent g)

/-- The part of an integer carried by the eligible primes. -/
def rectanglePart (g : Grid ℤ) (R : ℤ) : ℤ :=
  blockProduct g (fun _ p => padicValInt p R)

private theorem blockProduct_pow (g : Grid ℤ) (e : (Fin 3 × Fin 3) → ℕ → ℕ) (n : ℕ) :
    (blockProduct g e)^n = blockProduct g (fun q p => e q p * n) := by
  simp only [blockProduct, Finset.prod_pow, pow_mul]

private theorem blockProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g)
    (e : (Fin 3 × Fin 3) → ℕ → ℕ) : 0 < blockProduct g e := by
  apply Finset.prod_pos
  intro q _
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (by exact_mod_cast ((mem_blockPrimes hg q p).mp hp).1.pos) _

private theorem blockProduct_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    {e : (Fin 3 × Fin 3) → ℕ → ℕ} {D : ℤ}
    (hd : ∀ q p, p ∈ blockPrimes g q → (p : ℤ)^e q p ∣ D) :
    blockProduct g e ∣ D := by
  rw [blockProduct, Finset.prod_sigma']
  apply Finset.prod_dvd_of_coprime
  · rintro ⟨q, p⟩ hq ⟨w, u⟩ hw hne
    have hqp := (mem_blockPrimes hg q p).mp (Finset.mem_sigma.mp hq).2
    have hwu := (mem_blockPrimes hg w u).mp (Finset.mem_sigma.mp hw).2
    have hpu : p ≠ u := by
      rintro rfl
      have he : q = w := block_unique hqp.2.2 hwu.2.2
      subst w
      exact hne rfl
    exact ((Nat.coprime_primes hqp.1 hwu.1).mpr hpu).isCoprime.pow
  · rintro ⟨q, p⟩ h
    exact hd q p (Finset.mem_sigma.mp h).2

theorem budget_steps_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (budget g)^2 ∣ rootSteps g := by
  rw [budget, blockProduct_pow]
  apply blockProduct_dvd hg
  intro q p hp
  obtain ⟨hp, hi, hb⟩ := (mem_blockPrimes hg q p).mp hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_comm]
  exact (local_dvd hg hi hb).1

theorem budget_delta_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (budget g)^6 ∣ (SixGaps.gapProduct g)^5 := by
  rw [budget, blockProduct_pow]
  apply blockProduct_dvd hg
  intro q p hp
  obtain ⟨hp, hi, hb⟩ := (mem_blockPrimes hg q p).mp hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_comm]
  exact (local_dvd hg hi hb).2

theorem coprime_incidence_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    IsCoprime (incidenceProduct g) (budget g) := by
  unfold budget blockProduct
  apply IsCoprime.prod_right
  intro q _
  apply IsCoprime.prod_right
  intro p hp
  have h := (mem_blockPrimes hg q p).mp hp
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) {w : Fin 3 × Fin 3} (hb : Block p f w) :
      IsCoprime (∏ r, pairContent f r) ((p : ℤ)^exponent g q p) := by
    apply IsCoprime.prod_left
    intro r _
    unfold pairContent
    apply IsCoprime.prod_left
    intro j _
    apply IsCoprime.prod_left
    intro u hu
    have hu' := ((mem_pairPrimes hf r j u).mp hu).1
    have hd : u ≠ p := fun e => block_no_pair hf hb r j (e ▸ hu)
    exact ((Nat.coprime_primes hu' h.1).mpr hd).isCoprime.pow
  exact (axis hg h.2.2).mul_left (axis (AxialSearch.transpose_grid hg) h.2.2.transpose)

theorem combined_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (incidenceProduct g)^7 * (budget g)^4 ∣ (rootSteps g)^2 := by
  have hd := pow_dvd_pow_of_dvd (budget_steps_dvd hg) 2
  rw [← pow_mul] at hd
  exact (coprime_incidence_budget hg).pow.mul_dvd (incidenceProduct_dvd hg) hd

private theorem pairSteps_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    0 < pairRootSteps g r := by
  have hr : (indexPair r).1 < (indexPair r).2 := by fin_cases r <;> decide
  change 0 < ∏ j, verticalStep g r j
  exact Finset.prod_pos fun j _ => sub_pos.mpr (hg.2.2.2.1 j hr)

private theorem axis_prod (g : Grid ℤ) :
    (∏ r, pairRootSteps g r) = WholeSquareLineContentHeight.allRootSteps g := Fin.prod_univ_three _

private theorem axis_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < WholeSquareLineContentHeight.allRootSteps g := by
  rw [← axis_prod]
  exact Finset.prod_pos fun r _ => pairSteps_pos hg r

private theorem rootSteps_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rootSteps g :=
  mul_pos (axis_pos hg) (axis_pos (AxialSearch.transpose_grid hg))

theorem rootSteps_lt_delta {g : Grid ℤ} (hg : SortedRootGrid g) :
    rootSteps g < SixGaps.gapProduct g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      WholeSquareLineContentHeight.allRootSteps f < ∏ r, SixGaps.gap f r := by
    rw [← axis_prod]
    exact Finset.prod_lt_prod_of_nonempty (fun r _ => pairSteps_pos hf r)
      (fun r _ => pair_lt_cube_gap hf r) Finset.univ_nonempty
  have ht := AxialSearch.transpose_grid hg
  exact mul_lt_mul'' (axis hg) (axis ht) (axis_pos hg).le (axis_pos ht).le

theorem combined_delta {g : Grid ℤ} (hg : SortedRootGrid g) :
    (incidenceProduct g)^7 * (budget g)^4 < (SixGaps.gapProduct g)^2 :=
  (Int.le_of_dvd (pow_pos (rootSteps_pos hg) 2) (combined_dvd hg)).trans_lt
    (pow_lt_pow_left₀ (rootSteps_lt_delta hg) (rootSteps_pos hg).le (by decide))

private theorem incidence_nonneg (g : Grid ℤ) : 0 ≤ incidenceProduct g := by
  have axis (f : Grid ℤ) : 0 ≤ ∏ r, pairContent f r :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => by positivity
  exact mul_nonneg (axis g) (axis _)

theorem combined_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (incidenceProduct g)^42 * (budget g)^24 < (minGap g)^143 := by
  have sp := rootSteps_pos hg
  have gap := WholeSquarePrimitiveFiniteness.fourth_lt_cube hg (minGap_axial g)
  have h0 := mul_nonneg (pow_nonneg (incidence_nonneg g) 7)
    (pow_nonneg (blockProduct_pos hg (exponent g)).le 4)
  calc
    _ = ((incidenceProduct g)^7 * (budget g)^4)^6 := by ring
    _ ≤ ((rootSteps g)^2)^6 :=
      pow_le_pow_left₀ h0 (Int.le_of_dvd (pow_pos sp 2) (combined_dvd hg)) 6
    _ = ((rootSteps g)^3)^4 := by ring
    _ < ((minGap g)^5 * (g 2 2)^41)^4 :=
      pow_lt_pow_left₀ (rootSteps_cube_lt hg) (pow_nonneg sp.le 3) (by decide)
    _ = (minGap g)^20 * ((g 2 2)^4)^41 := by ring
    _ < (minGap g)^20 * ((minGap g)^3)^41 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ gap (pow_nonneg (hg.2.1 2 2).le 4) (by decide))
        (pow_pos (minGap_pos hg) 20)
    _ = _ := by ring

theorem rectanglePart_dvd_budget (g : Grid ℤ) (R : ℤ)
    (cap : ∀ q p, p ∈ blockPrimes g q → padicValInt p R ≤ exponent g q p) :
    rectanglePart g R ∣ budget g := by
  unfold rectanglePart budget blockProduct
  apply Finset.prod_dvd_prod_of_dvd
  intro q _
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow _ (cap q p hp)

/-- A local residual valuation estimate transfers directly to the joint height bound. -/
theorem conditional_height {g : Grid ℤ} (hg : SortedRootGrid g) {L R : ℤ}
    (hL : 0 ≤ L) (hle : L ≤ incidenceProduct g)
    (cap : ∀ q p, p ∈ blockPrimes g q → padicValInt p R ≤ exponent g q p) :
    L^42 * (rectanglePart g R)^24 < (minGap g)^143 := by
  have hR := (blockProduct_pos hg (fun _ p => padicValInt p R)).le
  have hB := blockProduct_pos hg (exponent g)
  have hr := Int.le_of_dvd hB (rectanglePart_dvd_budget g R cap)
  exact (mul_le_mul (pow_le_pow_left₀ hL hle 42)
    (pow_le_pow_left₀ hR hr 24) (pow_nonneg hR 24)
    (pow_nonneg (incidence_nonneg g) 42)).trans_lt (combined_height hg)

/-- The product of the selected factors fits below the square root of the gap product. -/
theorem conditional_delta {g : Grid ℤ} (hg : SortedRootGrid g) {L R : ℤ}
    (hL : 1 ≤ L) (hle : L ≤ incidenceProduct g)
    (cap : ∀ q p, p ∈ blockPrimes g q → padicValInt p R ≤ exponent g q p) :
    (L * rectanglePart g R)^2 < SixGaps.gapProduct g := by
  have hR := (blockProduct_pos hg (fun _ p => padicValInt p R)).le
  have hB := blockProduct_pos hg (exponent g)
  have hr := Int.le_of_dvd hB (rectanglePart_dvd_budget g R cap)
  apply lt_of_pow_lt_pow_left₀ 2 (ResidualGapProduct.gapProduct_pos hg).le
  calc
    ((L * rectanglePart g R)^2)^2 = L^4 * (rectanglePart g R)^4 := by ring
    _ ≤ L^7 * (rectanglePart g R)^4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide)) (pow_nonneg hR 4)
    _ ≤ (incidenceProduct g)^7 * (budget g)^4 :=
      mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hL) hle 7)
        (pow_le_pow_left₀ hR hr 4) (pow_nonneg hR 4) (pow_nonneg (incidence_nonneg g) 7)
    _ < _ := combined_delta hg

#print axioms mem_blockPrimes
#print axioms block_no_pair
#print axioms budget_steps_dvd
#print axioms budget_delta_dvd
#print axioms coprime_incidence_budget
#print axioms combined_dvd
#print axioms rootSteps_lt_delta
#print axioms combined_delta
#print axioms combined_height
#print axioms rectanglePart_dvd_budget
#print axioms conditional_height
#print axioms conditional_delta

end
end OMA.SemiMagicCubes.WholeSquareRectangleContent
