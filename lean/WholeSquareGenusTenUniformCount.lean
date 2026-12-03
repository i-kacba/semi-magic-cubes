import WholeSquareHighRatioSparsity

/-! Rank-budget arithmetic and the transfer from rational shifts to primitive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareGenusTenUniformCount

open ResearchClaims (Grid)
open WholeSquareHighRatioSparsity (Key rowKey)
open WholeSquareTwistCouplingBounds (colKey)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareProjectiveUniform (normalized normalize normalize_mem normalize_inj tr tr_normalized)
open scoped BigOperators

theorem eisenstein_square {G : Type*} [AddCommGroup G] (s : G →+ G)
    (trace : ∀ x, x + s x + s (s x) = 0) (x : G) :
    (x - s x) - s (x - s x) = -((3 : ℕ) • s x) := by
  rw [map_sub]
  calc
    _ = (x+s x+s (s x)) - (3:ℕ) • s x := by abel
    _ = _ := by rw [trace x, zero_sub]

/-- Sum of the four elliptic and three genus-two rank budgets over Q. -/
theorem rank_budget (e : Fin 4 → ℕ) (j : Fin 3 → ℕ) (s : ℕ)
    (he : ∀ i, e i ≤ 1+s) (hj : ∀ i, j i ≤ 2*(1+s)) :
    (∑ i, e i) + (∑ i, j i) ≤ 10*(1+s) := by
  calc
    _ ≤ (∑ _ : Fin 4, (1+s)) + (∑ _ : Fin 3, 2*(1+s)) :=
      add_le_add (Finset.sum_le_sum fun i _ => he i) (Finset.sum_le_sum fun i _ => hj i)
    _ = _ := by
      simp
      omega

theorem gap_product_bound {u v w X : ℕ} (huv : u < v) (hvw : v < w) (hX : w ≤ X) :
    let M := 3 * (v^3-u^3) * (w^3-u^3) * (w^3-v^3)
    0 < M ∧ M ≤ 3*X^9 := by
  dsimp only
  have h₀ : u^3 < v^3 := Nat.pow_lt_pow_left huv (by decide)
  have h₁ : v^3 < w^3 := Nat.pow_lt_pow_left hvw (by decide)
  have h₂ : w^3 ≤ X^3 := Nat.pow_le_pow_left hX 3
  refine ⟨?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.sub_pos_of_lt h₀)) (Nat.sub_pos_of_lt (h₀.trans h₁))) (Nat.sub_pos_of_lt h₁)
  · calc
      _ ≤ 3 * X^3 * X^3 * X^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.sub_le _ _).trans (h₁.le.trans h₂))) ((Nat.sub_le _ _).trans h₂))
          ((Nat.sub_le _ _).trans h₂)
      _ = _ := by ring

/-- A fixed exponential in the number of distinct prime factors is subpower. -/
theorem prime_support_subpower (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      A^n.primeFactors.card ≤ C*(n:ℝ)^ε := by
  classical
  let m := ⌈A ^ ε⁻¹⌉₊
  have A0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have mh : A ^ ε⁻¹ ≤ (m : ℝ) := Nat.le_ceil _
  have large (p : ℕ) (hp : m ≤ p) : A ≤ (p:ℝ)^ε := by
    have hmp : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h := Real.rpow_le_rpow (Real.rpow_nonneg A0.le _) (mh.trans hmp) hε.le
    rw [← Real.rpow_mul A0.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h
    exact h
  refine ⟨A^m, pow_pos A0 _, ?_⟩
  intro n hn
  let small := n.primeFactors.filter (fun p => p < m)
  let big := n.primeFactors.filter (fun p => ¬ p < m)
  have hs : small.card ≤ m := by
    have sub : small ⊆ Finset.range m := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card sub
  have hcard : small.card+big.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not _
  have bigsub : big ⊆ n.primeFactors := Finset.filter_subset _ _
  have prod_le : (∏ p ∈ big, p) ≤ n := by
    apply Nat.le_of_dvd hn
    exact (Finset.prod_dvd_prod_of_subset _ _ _ bigsub).trans (Nat.prod_primeFactors_dvd n)
  have hb : A^big.card ≤ (n:ℝ)^ε := by
    calc
      A^big.card = ∏ _ ∈ big, A := by simp
      _ ≤ ∏ p ∈ big, (p:ℝ)^ε :=
        Finset.prod_le_prod (fun _ _ => A0.le) fun p hp =>
          large p (le_of_not_gt (Finset.mem_filter.mp hp).2)
      _ = ((∏ p ∈ big, p : ℕ) : ℝ)^ε := by
        rw [Real.finsetProd_rpow big (fun p : ℕ => (p:ℝ)) (fun _ _ => Nat.cast_nonneg _) ε]
        rw [Nat.cast_prod]
      _ ≤ (n:ℝ)^ε := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast prod_le) hε.le
  rw [← hcard, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hA hs) hb (pow_nonneg A0.le _) (pow_nonneg A0.le _)

/-- All affine points on the full simultaneous translate curve, using three
root coordinates. No quotient point is taken as a lift. -/
def shifts (u : Key) : Set Key :=
  {v | ∀ j, v j ^ 3 - u j ^ 3 = v 0 ^ 3 - u 0 ^ 3}

theorem shift_scale {d : ℚ} (hd : d ≠ 0) (u v : Key) :
    (fun j => d*v j) ∈ shifts (fun j => d*u j) ↔ v ∈ shifts u := by
  constructor
  · intro hv j
    have h : (d*v j)^3-(d*u j)^3 = (d*v 0)^3-(d*u 0)^3 := hv j
    simp only [mul_pow, ← mul_sub] at h
    exact mul_left_cancel₀ (pow_ne_zero _ hd) h
  · intro hv j
    change (d*v j)^3-(d*u j)^3 = (d*v 0)^3-(d*u 0)^3
    simp only [mul_pow, ← mul_sub, hv j]

def integralRow (u v w : ℕ) : Key := ![u, v, w]

/-- Written isogeny-descent bound on the rational Jacobian rank of a row. -/
def IsogenyRankInput (rank : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ u v w : ℕ, 0 < u → u < v → v < w →
    rank u v w ≤ 10 + 20*(3*(v^3-u^3)*(w^3-u^3)*(w^3-v^3)).primeFactors.card

/-- Uniform Mordell bound on the smooth translate curve, restricted to its affine chart. -/
def UniformCurvePointInput (rank : ℕ → ℕ → ℕ → ℕ) (A : ℝ) : Prop :=
  ∀ u v w : ℕ, 0 < u → u < v → v < w →
    (shifts (integralRow u v w)).Finite ∧
      ((shifts (integralRow u v w)).ncard : ℝ) ≤ A^(1+rank u v w)

/-- Quantitative shift bound with the same constant for every eligible input row. -/
theorem uniform_shift_count (rank : ℕ → ℕ → ℕ → ℕ) {A ε : ℝ}
    (hrank : IsogenyRankInput rank) (hpoints : UniformCurvePointInput rank A)
    (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v w X : ℕ, 0 < u → u < v → v < w → w ≤ X →
      (shifts (integralRow u v w)).Finite ∧
        ((shifts (integralRow u v w)).ncard : ℝ) ≤ C*(X:ℝ)^ε := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hδ : 0 < ε/9 := by positivity
  obtain ⟨B,hB,support⟩ := prime_support_subpower (A^20) (ε/9)
    (one_le_pow₀ hA) hδ
  refine ⟨A^11*B*(3:ℝ)^(ε/9), by positivity, ?_⟩
  intro u v w X hu huv hvw hX
  let M := 3*(v^3-u^3)*(w^3-u^3)*(w^3-v^3)
  have hM : 0 < M ∧ M ≤ 3*X^9 := gap_product_bound huv hvw hX
  have rank_le : 1+rank u v w ≤ 11+20*M.primeFactors.card := by
    have := hrank u v w hu huv hvw
    change rank u v w ≤ 10+20*M.primeFactors.card at this
    omega
  obtain ⟨fU,bU⟩ := hpoints u v w hu huv hvw
  have hM' : (M : ℝ) ≤ 3*(X:ℝ)^9 := by exact_mod_cast hM.2
  have hpow : ((X:ℝ)^9)^(ε/9) = (X:ℝ)^ε := by
    calc
      _ = (X:ℝ)^((9:ℝ)*(ε/9)) := by
        simpa using (Real.rpow_natCast_mul (show 0 ≤ (X:ℝ) by positivity) 9 (ε/9)).symm
      _ = _ := by rw [show (9:ℝ)*(ε/9) = ε by ring]
  refine ⟨fU,bU.trans ?_⟩
  calc
    _ ≤ A^(11+20*M.primeFactors.card) := pow_le_pow_right₀ hA rank_le
    _ = A^11*(A^20)^M.primeFactors.card := by rw [pow_add, pow_mul]
    _ ≤ A^11*(B*(M:ℝ)^(ε/9)) :=
      mul_le_mul_of_nonneg_left (support M hM.1) (by positivity)
    _ ≤ A^11*(B*(3*(X:ℝ)^9)^(ε/9)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM' hδ.le) hB.le)
        (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity), hpow]; ring

private def translatedRow (i k : Fin 3) (g : Grid ℚ) : Key := fun j => g k j / g i 0

private theorem translated_row_mem {g : Grid ℚ} (hg : g ∈ normalized) (i k : Fin 3) :
    translatedRow i k g ∈ shifts (rowKey i g) := by
  intro j
  change (g k j/g i 0)^3-(g i j/g i 0)^3 =
    (g k 0/g i 0)^3-(g i 0/g i 0)^3
  simp only [div_pow, ← sub_div]
  have h : g k j^3-g i j^3 = g k 0^3-g i 0^3 := by
    linarith only [hg.1.2.2.2.2 k j, hg.1.2.2.2.2 i j]
  rw [h]

private theorem all_row_indices : ∀ i k : Fin 3, k = i ∨ k = i+1 ∨ k = i+2 := by decide

private theorem two_translates_injective {g h : Grid ℚ} (hg : g ∈ normalized)
    (hh : h ∈ normalized) (i : Fin 3)
    (key : rowKey i g = rowKey i h)
    (r₁ : translatedRow i (i+1) g = translatedRow i (i+1) h)
    (r₂ : translatedRow i (i+2) g = translatedRow i (i+2) h) : g = h := by
  have all (k : Fin 3) : translatedRow i k g = translatedRow i k h := by
    rcases all_row_indices i k with rfl | rfl | rfl
    · exact key
    · exact r₁
    · exact r₂
  have base : g i 0 = h i 0 := by
    have top := congrFun (all 0) 0
    change g 0 0/g i 0 = h 0 0/h i 0 at top
    rw [hg.2, hh.2, one_div, one_div] at top
    exact inv_injective top
  funext k j
  have e := congrFun (all k) j
  change g k j/g i 0 = h k j/h i 0 at e
  rw [← base] at e
  exact (div_left_inj' (hg.1.2.1 i 0).ne').mp e

abbrev LineLabel := Bool × Fin 3

private def oriented (b : Bool) (g : Grid ℚ) : Grid ℚ := if b then tr g else g

private theorem oriented_normalized (b : Bool) {g : Grid ℚ} (hg : g ∈ normalized) :
    oriented b g ∈ normalized := by
  cases b
  · exact hg
  · exact tr_normalized hg

private theorem oriented_injective (b : Bool) : Function.Injective (oriented b) := by
  intro g h e
  cases b
  · exact e
  · funext i j
    exact congrFun (congrFun e j) i

def lineKey (l : LineLabel) (g : Grid ℤ) : Key :=
  rowKey l.2 (oriented l.1 (normalize g))

theorem column_key (j : Fin 3) (g : Grid ℤ) :
    lineKey (true,j) g = colKey j (normalize g) := rfl

/-- One line key and the two companion affine points determine a primitive
grid, for either axis and any one of the three line positions. -/
theorem count_one_key {S : Set (Grid ℤ)} (hs : S ⊆ candidates)
    (l : LineLabel) (u : Key) (read : ∀ g ∈ S, lineKey l g = u)
    (hf : (shifts u).Finite) :
    S.Finite ∧ S.ncard ≤ (shifts u).ncard^2 := by
  let view (g : Grid ℤ) := oriented l.1 (normalize g)
  let code (g : Grid ℤ) :=
    (translatedRow l.2 (l.2+1) (view g), translatedRow l.2 (l.2+2) (view g))
  have good (g : Grid ℤ) (hg : g ∈ S) : view g ∈ normalized :=
    oriented_normalized l.1 (normalize_mem (hs hg))
  have maps : Set.MapsTo code S (shifts u ×ˢ shifts u) := by
    intro g hg
    have hkey : rowKey l.2 (view g) = u := read g hg
    rw [← hkey]
    exact ⟨translated_row_mem (good g hg) l.2 _, translated_row_mem (good g hg) l.2 _⟩
  have inj : Set.InjOn code S := by
    intro g hg h hh e
    apply normalize_inj (hs hg) (hs hh)
    apply oriented_injective l.1
    exact two_translates_injective (good g hg) (good h hh) l.2
      ((read g hg).trans (read h hh).symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
  have prodFinite := hf.prod hf
  exact ⟨Set.Finite.of_injOn maps inj prodFinite,
    by simpa [Set.ncard_prod, pow_two] using Set.ncard_le_ncard_of_injOn code maps inj prodFinite⟩

/-- One bounded catalogue of shared-line keys, with no second-axis premise.
The uniform affine-point bound is a named external input. -/
theorem count_from_one_axis {S : Set (Grid ℤ)} (hs : S ⊆ candidates)
    {K : Set Key} (fk : K.Finite) (M : ℕ)
    (bound : ∀ u ∈ K, (shifts u).Finite ∧ (shifts u).ncard ≤ M)
    (cover : ∀ g ∈ S, ∃ l : LineLabel, lineKey l g ∈ K) :
    S.Finite ∧ S.ncard ≤ 6*K.ncard*M^2 := by
  classical
  let F := (Finset.univ : Finset LineLabel).product fk.toFinset
  let T (a : LineLabel × Key) : Set (Grid ℤ) := {g | g ∈ S ∧ lineKey a.1 g = a.2}
  have sub : S ⊆ ⋃ a ∈ F, T a := by
    intro g hg
    obtain ⟨l,hl⟩ := cover g hg
    exact Set.mem_iUnion₂.mpr ⟨(l,lineKey l g), by simp [F,hl], hg, rfl⟩
  have cap (a : LineLabel × Key) (ha : a ∈ F) : (T a).Finite ∧ (T a).ncard ≤ M^2 := by
    have hk : a.2 ∈ K := fk.mem_toFinset.mp (Finset.mem_product.mp ha).2
    obtain ⟨fU,bU⟩ := bound a.2 hk
    obtain ⟨fT,bT⟩ := count_one_key (S := T a) (fun _ hg => hs hg.1) a.1 a.2
      (fun _ hg => hg.2) fU
    exact ⟨fT,bT.trans (Nat.pow_le_pow_left bU 2)⟩
  have hh : (⋃ a ∈ F, T a).Finite := F.finite_toSet.biUnion fun a ha => (cap a ha).1
  have cardK : fk.toFinset.card = K.ncard := (Set.ncard_eq_toFinset_card K fk).symm
  refine ⟨hh.subset sub, (Set.ncard_le_ncard sub hh).trans ?_⟩
  calc
    _ ≤ ∑ a ∈ F, (T a).ncard := F.set_ncard_biUnion_le T
    _ ≤ ∑ _ ∈ F, M^2 := Finset.sum_le_sum fun a ha => (cap a ha).2
    _ = 6*K.ncard*M^2 := by simp [F, cardK]

/-- Aggregate the shared-line catalogues over all possible pairs of allowed
cores. The two core labels can come from either axis of each grid. -/
theorem count_two_core_catalogues {Core : Type*} (cores : Finset Core)
    {S : Set (Grid ℤ)} (hs : S ⊆ candidates) (keys : Core × Core → Set Key)
    (L M : ℕ)
    (catalogue : ∀ p ∈ cores.product cores, (keys p).Finite ∧ (keys p).ncard ≤ L)
    (completion : ∀ p ∈ cores.product cores, ∀ u ∈ keys p,
      (shifts u).Finite ∧ (shifts u).ncard ≤ M)
    (cover : ∀ g ∈ S, ∃ l : LineLabel, ∃ p ∈ cores.product cores, lineKey l g ∈ keys p) :
    S.Finite ∧ S.ncard ≤ 6*cores.card^2*L*M^2 := by
  classical
  let F := cores.product cores
  let K := ⋃ p ∈ F, keys p
  have fK : K.Finite := F.finite_toSet.biUnion fun p hp => (catalogue p hp).1
  have hK : K.ncard ≤ cores.card^2*L := by
    calc
      _ ≤ ∑ p ∈ F, (keys p).ncard := F.set_ncard_biUnion_le keys
      _ ≤ ∑ _ ∈ F, L := Finset.sum_le_sum fun p hp => (catalogue p hp).2
      _ = _ := by simp [F, pow_two]
  obtain ⟨fS, hS⟩ := count_from_one_axis hs fK M
    (fun u hu => by
      obtain ⟨p,hp,hup⟩ := Set.mem_iUnion₂.mp hu
      exact completion p hp u hup)
    (fun g hg => by
      obtain ⟨l,p,hp,hgk⟩ := cover g hg
      exact ⟨l, Set.mem_iUnion₂.mpr ⟨p,hp,hgk⟩⟩)
  refine ⟨fS, hS.trans ?_⟩
  rw [mul_assoc 6 (cores.card^2) L]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hK)

#print axioms eisenstein_square
#print axioms rank_budget
#print axioms gap_product_bound
#print axioms prime_support_subpower
#print axioms shift_scale
#print axioms uniform_shift_count
#print axioms column_key
#print axioms count_one_key
#print axioms count_from_one_axis
#print axioms count_two_core_catalogues

end OMA.SemiMagicCubes.WholeSquareGenusTenUniformCount
