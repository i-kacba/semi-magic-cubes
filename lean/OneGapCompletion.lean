import ResearchClaims
import WitnessSearch
import OneGapDenominator

/-! Third-column completion from complete rational pair lists at one axial gap. -/

namespace OMA.SemiMagicCubes.OneGapCompletion

open ResearchClaims

private def NonSplit (x : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1

private def Starts (h : ℚ) (xs : List ℚ) : Prop :=
  ∀ {u v : ℚ}, 0 < u → u < v → v^3 - u^3 = h → NonSplit u → u ∈ xs

private theorem no_new_column
    (s₁ : Starts 4118877 [51,72,115,675]) (s₂ : Starts 235655784 [72,115])
    (s₃ : Starts 231536907 [165,178])
    {x y : Fin 3 → ℚ} {t : ℚ} (hx : StrictMono x) (hy : StrictMono y)
    (hpos : ∀ i, 0 < y i) (hden : ∀ i, NonSplit (y i))
    (hxmem : ∀ i, x i ∈ [47/10,72,165,618])
    (ht : ∀ i, y i ^ 3 = x i ^ 3 + t) (hzero : t ≠ 0) (hgap : t ≠ 1147627) : False := by
  have pairs {i k : Fin 3} (hik : i < k) (gap : ℚ) (xs : List ℚ)
      (hs : Starts gap xs) (he : x k ^ 3 - x i ^ 3 = gap) : y i ∈ xs :=
    hs (hpos i) (hy hik) (by linarith only [ht i, ht k, he]) (hden i)
  have forbid {i k : Fin 3} (hik : i < k) (hi : x i = 72) (hk : x k = 618) : False := by
    have mem := pairs hik _ _ s₂ (by rw [hi,hk]; norm_num)
    have eq := ht i
    rw [hi] at eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with a | a <;> rw [a] at eq <;> norm_num at eq <;> grind
  have forbid' {i k : Fin 3} (hik : i < k) (hi : x i = 165) (hk : x k = 618) : False := by
    have mem := pairs hik _ _ s₃ (by rw [hi,hk]; norm_num)
    have eq := ht i
    rw [hi] at eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with a | a <;> rw [a] at eq <;> norm_num at eq <;> grind
  have final_case (a : x 0 = 47/10) (b : x 1 = 72) (c : x 2 = 165) : False := by
    have mem := pairs (i := 1) (k := 2) (by decide) _ _ s₁ (by rw [b,c]; norm_num)
    have eq := ht 1
    have first := ht 0
    rw [a] at first
    rw [b] at eq
    have positive := pow_pos (hpos 0) 3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with val | val | val | val
    · rw [val] at eq; norm_num at eq first; linarith
    · rw [val] at eq; norm_num at eq; grind
    · rw [val] at eq; norm_num at eq; grind
    · rw [val] at eq
      have nc := OMA.WitnessSearch.not_rat_cube_of_zmod (p := 13) (M := 307173730823) (by decide)
      apply nc
      refine ⟨10 * y 0, ?_⟩
      rw [mul_pow]
      norm_num at eq first ⊢
      linarith only [eq,first]
  have ordered : (x 0 = 47/10 ∧ x 1 = 72 ∧ x 2 = 165) ∨
      (x 1 = 72 ∧ x 2 = 618) ∨ (x 1 = 165 ∧ x 2 = 618) := by
    have m₀ := hxmem 0
    have m₁ := hxmem 1
    have m₂ := hxmem 2
    have l₀ := hx (show (0 : Fin 3) < 1 by decide)
    have l₁ := hx (show (1 : Fin 3) < 2 by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m₀ m₁ m₂
    grind
  rcases ordered with ⟨a,b,c⟩ | ⟨b,c⟩ | ⟨b,c⟩
  · exact final_case a b c
  · exact forbid (by decide) b c
  · exact forbid' (by decide) b c

private theorem exclude_of_lists
    (s₀ : Starts 1147627 [47/10,72,165,618]) (s₁ : Starts 4118877 [51,72,115,675])
    (s₂ : Starts 235655784 [72,115]) (s₃ : Starts 231536907 [165,178])
    {g : Grid ℚ} (hg : SortedRootGrid g) (hd : ∀ i j, NonSplit (g i j))
    {j k : Fin 3} (hjk : j < k) (h : g 0 k ^ 3 - g 0 j ^ 3 = 1147627) : False := by
  have other : ∃ l : Fin 3, l ≠ j ∧ l ≠ k := by
    fin_cases j <;> fin_cases k <;> decide
  obtain ⟨l,hlj,hlk⟩ := other
  let t := g 0 l ^ 3 - g 0 j ^ 3
  have trans (i n : Fin 3) : g i n ^ 3 = g i j ^ 3 + (g 0 n ^ 3 - g 0 j ^ 3) := by
    linarith only [hg.2.2.2.2 i n, hg.2.2.2.2 i j]
  have inj : Function.Injective (fun n => g 0 n ^ 3) :=
    (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective.comp (hg.2.2.1 0).injective
  apply no_new_column s₁ s₂ s₃ (x := fun i => g i j) (y := fun i => g i l) (t := t)
    (hg.2.2.2.1 j) (hg.2.2.2.1 l) (fun i => hg.2.1 i l) (fun i => hd i l)
  · intro i
    exact s₀ (hg.2.1 i j) (hg.2.2.1 i hjk) (by linarith only [trans i k,h]) (hd i j)
  · exact fun i => trans i l
  · exact fun e => hlj (inj (sub_eq_zero.mp e))
  · intro e
    apply hlk
    apply inj
    change g 0 l ^ 3 = g 0 k ^ 3
    dsimp [t] at e
    linarith only [h,e]

/-- Positive rational cube grids with this single gap require some split denominator prime. -/
theorem no_gap_1147627 {g : Grid ℚ} (hg : SortedRootGrid g)
    (hd : ∀ i j (p : ℕ), p.Prime → p ∣ (g i j).den → p % 3 ≠ 1)
    {j k : Fin 3} (hjk : j < k) (h : g 0 k ^ 3 - g 0 j ^ 3 = 1147627) : False := by
  apply exclude_of_lists (g := g) (j := j) (k := k) _ _ _ _ hg hd hjk h
  · intro _ _ a b c d
    simpa using OneGapDenominator.h1147627 a b c d
  · intro _ _ a b c d
    simpa using OneGapDenominator.h4118877 a b c d
  · intro _ _ a b c d
    simpa using OneGapDenominator.h235655784 a b c d
  · intro _ _ a b c d
    simpa using OneGapDenominator.h231536907 a b c d

theorem no_gap_240597 {g : Grid ℚ} (hg : SortedRootGrid g)
    (hd : ∀ i j (p : ℕ), p.Prime → p ∣ (g i j).den → p % 3 ≠ 1)
    {j k : Fin 3} (hjk : j < k) (h : g 0 k ^ 3 - g 0 j ^ 3 = 240597) : False := by
  have mem (i : Fin 3) : g i j = 51 ∨ g i j = 162 :=
    OneGapDenominator.h240597 (hg.2.1 i j) (hg.2.2.1 i hjk)
      (by linarith only [hg.2.2.2.2 i k, hg.2.2.2.2 i j, h]) (hd i j)
  have a := mem 0
  have b := mem 1
  have c := mem 2
  have ab := hg.2.2.2.1 j (show (0 : Fin 3) < 1 by decide)
  have bc := hg.2.2.2.1 j (show (1 : Fin 3) < 2 by decide)
  grind

/-- Integer scales can have arbitrarily many nonsplit primes, at arbitrary powers. -/
theorem no_integer_scaled_gap {g : Grid ℤ} (hg : SortedRootGrid g) {W : ℕ}
    (hW : 0 < W) (hs : ∀ p : ℕ, p.Prime → p ∣ W → p % 3 ≠ 1)
    {j k : Fin 3} (hjk : j < k) {H : ℤ} (hH : H = 1147627 ∨ H = 240597)
    (h : g 0 k ^ 3 - g 0 j ^ 3 = H * W ^ 3) : False := by
  let f : Grid ℚ := fun i l => (g i l : ℚ) / W
  have w : (0 : ℚ) < W := by exact_mod_cast hW
  have add (i l : Fin 3) : f i l ^ 3 + f 0 0 ^ 3 = f i 0 ^ 3 + f 0 l ^ 3 := by
    have e := hg.2.2.2.2 i l
    dsimp [f]
    rw [div_pow,div_pow,div_pow,div_pow,← add_div,← add_div]
    congr 1
    exact_mod_cast e
  have hf : SortedRootGrid f := by
    refine ⟨?_,fun i l => div_pos (by exact_mod_cast hg.2.1 i l) w,?_,?_,add⟩
    · intro i r l s eq
      apply hg.1
      have e : (g i l : ℚ) = g r s := (div_left_inj' w.ne').mp eq
      exact_mod_cast e
    · intro i a b hab; exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.1 i hab) w
    · intro l a b hab; exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.2.1 l hab) w
  have hd (i l : Fin 3) : NonSplit (f i l) := by
    intro p hp he
    apply hs p hp
    have dvd : ((f i l).den : ℤ) ∣ (W : ℤ) := by
      simpa only [f, Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd (g i l) (W : ℤ)
    exact he.trans (Int.natCast_dvd_natCast.mp dvd)
  have gap : f 0 k ^ 3 - f 0 j ^ 3 = (H : ℚ) := by
    dsimp [f]; rw [div_pow,div_pow,← sub_div]
    apply (div_eq_iff (pow_ne_zero _ w.ne')).mpr
    exact_mod_cast h
  rcases hH with rfl | rfl
  · exact no_gap_1147627 hf hd hjk (by simpa using gap)
  · exact no_gap_240597 hf hd hjk (by simpa using gap)

#print axioms no_gap_1147627
#print axioms no_gap_240597
#print axioms no_integer_scaled_gap

end OMA.SemiMagicCubes.OneGapCompletion
