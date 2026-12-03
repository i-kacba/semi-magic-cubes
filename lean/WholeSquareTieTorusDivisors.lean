import WholeSquareMixedCubicDivisors

/-!
# The divisor step on a coset of `E³`

Put `Y = √D y` on `E_D : x³ + D y² = 1`, so `Y² = 1 - x³`, and
`t = (1+Y)/(1-Y)`. The flexes `±A = (0,±1)` satisfy `3A = 0`, and
`div t = 3(-A) - 3(A)`. A coset in `{t(P₀)t(P₁)t(P₂) = 1}` whose
projections are all nonconstant contains, through each of its points `c`,
a curve `Q ↦ (cᵢ + mᵢQ)` with an integer direction `m` and every `mᵢ ≠ 0`.
Each map `cᵢ + [mᵢ]` is étale, so `t(cᵢ + mᵢQ)` has order
`3 * ord A cᵢ mᵢ Q` at `Q`. The product is the constant `1`, which gives
`hdiv` in `three_translations`.

The results below use only the abelian group `G` of geometric points,
`MultiplicationData G` and the point `A`. A sign `e = ±1` on an exponent
moves into the translation and the multiplier by `ord_neg`.
-/
namespace OMA.SemiMagicCubes.WholeSquareTieTorusDivisors

open Finset
open WholeSquareMixedCubicDivisors (MultiplicationData torsion common_kernel)
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- One third of the order at `Q` of `t ∘ (c + m • ·)` when `div t = 3(-A) - 3(A)`. -/
noncomputable def ord (A c : G) (m : ℤ) (Q : G) : ℤ :=
  (if c + m • Q = -A then 1 else 0) - (if c + m • Q = A then 1 else 0)

/-- `t(-P) = 1/t(P)`: an exponent `-1` is absorbed by negating `c` and `m`. -/
theorem ord_neg (A c : G) (m : ℤ) (Q : G) : ord A (-c) (-m) Q = -ord A c m Q := by
  have h : -c + (-m) • Q = -(c + m • Q) := by rw [neg_smul, neg_add]
  unfold ord
  rw [h, show (-(c + m • Q) = -A) = (c + m • Q = A) from propext neg_inj,
    show (-(c + m • Q) = A) = (c + m • Q = -A) from propext neg_eq_iff_eq_neg]
  ring

theorem ord_neg_point (A c : G) (m : ℤ) (Q : G) : ord (-A) c m Q = -ord A c m Q := by
  unfold ord
  rw [neg_neg]
  ring

theorem ord_add_torsion {A c : G} {m : ℤ} {Q k : G} (hk : m • k = 0) :
    ord A c m (Q + k) = ord A c m Q := by
  unfold ord
  rw [smul_add, hk, add_zero]

theorem zsmul_surjective (geo : MultiplicationData G) {m : ℤ} (hm : m ≠ 0) (X : G) :
    ∃ Q : G, m • Q = X := by
  obtain ⟨Q, hQ⟩ := geo.surjective m.natAbs (Int.natAbs_pos.mpr hm) X
  have hQ' : m.natAbs • Q = X := hQ
  rcases Int.natAbs_eq m with h | h
  · exact ⟨Q, by rw [h, natCast_zsmul]; exact hQ'⟩
  · exact ⟨-Q, by rw [h, neg_smul, smul_neg, neg_neg, natCast_zsmul]; exact hQ'⟩

/-- A single nonconstant fibre has a zero: its divisor is never zero. -/
theorem exists_ord_one (geo : MultiplicationData G) {A : G} (hA : A ≠ -A) (c : G) {m : ℤ}
    (hm : m ≠ 0) : ∃ Q, ord A c m Q = 1 := by
  obtain ⟨Q, hQ⟩ := zsmul_surjective geo hm (-A - c)
  refine ⟨Q, ?_⟩
  have h : c + m • Q = -A := by rw [hQ]; abel
  unfold ord
  rw [if_pos h, if_neg (by rw [h]; exact fun e => hA e.symm)]
  norm_num

/-- A strictly smaller nonzero multiplier meets one coset of `G[M]` in at
most `M²/4` points: the common kernel is `G[gcd]` and `2 gcd ≤ M`. -/
theorem quarter_fibre (geo : MultiplicationData G) {M : ℕ} {m : ℤ} (hm : m ≠ 0)
    (lt : m.natAbs < M) (B : G) :
    4 * ({k | M • k = 0 ∧ m • k = B} : Set G).ncard ≤ M ^ 2 := by
  have hn : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hg : 0 < M.gcd m.natAbs := Nat.gcd_pos_of_pos_right _ hn
  have two : 2 * M.gcd m.natAbs ≤ M := by
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_left M m.natAbs
    have gn : M.gcd m.natAbs ≤ m.natAbs := Nat.le_of_dvd hn (Nat.gcd_dvd_right M m.natAbs)
    rcases r with _ | _ | r
    · omega
    · omega
    · nlinarith
  have bound : ({k | M • k = 0 ∧ m • k = B} : Set G).ncard ≤ (M.gcd m.natAbs) ^ 2 := by
    rcases ({k | M • k = 0 ∧ m • k = B} : Set G).eq_empty_or_nonempty with e | ⟨k₁, hk₁⟩
    · rw [e, Set.ncard_empty]
      exact Nat.zero_le _
    · rw [← geo.card _ hg]
      refine Set.ncard_le_ncard_of_injOn (fun k => k - k₁) ?_ ?_ (geo.finite _ hg)
      · intro k hk
        rw [← common_kernel]
        change M • (k - k₁) = 0 ∧ m.natAbs • (k - k₁) = 0
        refine ⟨by rw [nsmul_sub, hk.1, hk₁.1, sub_self], ?_⟩
        rw [natAbs_nsmul_eq_zero, smul_sub, hk.2, hk₁.2, sub_self]
      · intro a _ b _ h
        exact sub_left_inj.mp h
  calc 4 * _ ≤ 4 * (M.gcd m.natAbs) ^ 2 := Nat.mul_le_mul_left 4 bound
    _ = (2 * M.gcd m.natAbs) ^ 2 := by ring
    _ ≤ M ^ 2 := Nat.pow_le_pow_left two 2

/-- An unbalanced coset of `G[M]` at the top level would have to be covered
by the pole fibres of at most three smaller maps, each meeting it in at most
`M²/4` points. -/
theorem top_nonpos {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ 3)
    (geo : MultiplicationData G) (A : G) (c : ι → G) (m : ι → ℤ) (hm : ∀ i, m i ≠ 0)
    {M : ℕ} (hM : ∀ i, (m i).natAbs ≤ M)
    (hdiv : ∀ Q, ∑ i, ord A (c i) (m i) Q = 0) (Q : G) :
    ∑ i ∈ univ.filter (fun i => (m i).natAbs = M), ord A (c i) (m i) Q ≤ 0 := by
  by_contra! pos
  obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  have hM0 : 0 < M := by
    rw [← (mem_filter.mp hi).2]
    exact Int.natAbs_pos.mpr (hm i)
  let T : ι → Set G := fun j => {k | M • k = 0 ∧ m j • k = A - (c j + m j • Q)}
  let F := univ.filter fun j => (m j).natAbs < M
  have cover : (torsion M : Set G) ⊆ ⋃ j ∈ F, T j := by
    intro k hk
    change M • k = 0 at hk
    have top : ∑ i ∈ univ.filter (fun i => (m i).natAbs = M), ord A (c i) (m i) (Q + k) =
        ∑ i ∈ univ.filter (fun i => (m i).natAbs = M), ord A (c i) (m i) Q :=
      Finset.sum_congr rfl fun i hi => ord_add_torsion (by
        rw [← natAbs_nsmul_eq_zero, (mem_filter.mp hi).2, hk])
    have split := Finset.sum_filter_add_sum_filter_not univ (fun i => (m i).natAbs = M)
      (fun i => ord A (c i) (m i) (Q + k))
    rw [hdiv (Q + k), top] at split
    have neg : ∑ i ∈ univ.filter (fun i => ¬ (m i).natAbs = M), ord A (c i) (m i) (Q + k) <
        ∑ i ∈ univ.filter (fun i => ¬ (m i).natAbs = M), (0 : ℤ) := by
      rw [Finset.sum_const_zero]
      linarith
    obtain ⟨j, hj, hlt⟩ := Finset.exists_lt_of_sum_lt neg
    have hA : c j + m j • (Q + k) = A := by
      by_contra hne
      unfold ord at hlt
      rw [if_neg hne] at hlt
      split_ifs at hlt <;> omega
    refine Set.mem_iUnion₂.mpr ⟨j, mem_filter.mpr ⟨mem_univ j,
      lt_of_le_of_ne (hM j) (mem_filter.mp hj).2⟩, ?_⟩
    simp only [T, Set.mem_ofPred_eq]
    refine ⟨hk, ?_⟩
    rw [← hA, smul_add]
    abel
  have fin : (⋃ j ∈ F, T j).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet F) fun j _ =>
      (geo.finite M hM0).subset fun k hk => hk.1
  have le1 := Set.ncard_le_ncard cover fin
  rw [geo.card M hM0] at le1
  have le2 := F.set_ncard_biUnion_le T
  have le3 : ∑ j ∈ F, 4 * (T j).ncard ≤ ∑ _j ∈ F, M ^ 2 :=
    Finset.sum_le_sum fun j hj => quarter_fibre geo (hm j) (mem_filter.mp hj).2 _
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at le3
  have card : F.card ≤ 3 := (card_filter_le _ _).trans (by rw [card_univ]; exact hι)
  have sq : 0 < M ^ 2 := by positivity
  nlinarith

/-- With at most three nonzero fibres, the top level of a zero divisor is
balanced on its own. -/
theorem top_balanced {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ 3)
    (geo : MultiplicationData G) (A : G) (c : ι → G) (m : ι → ℤ) (hm : ∀ i, m i ≠ 0)
    {M : ℕ} (hM : ∀ i, (m i).natAbs ≤ M)
    (hdiv : ∀ Q, ∑ i, ord A (c i) (m i) Q = 0) (Q : G) :
    ∑ i ∈ univ.filter (fun i => (m i).natAbs = M), ord A (c i) (m i) Q = 0 := by
  refine le_antisymm (top_nonpos hι geo A c m hm hM hdiv Q) ?_
  have h := top_nonpos hι geo (-A) c m hm hM (fun Q => by
    simp only [ord_neg_point, Finset.sum_neg_distrib, hdiv Q, neg_zero]) Q
  simp only [ord_neg_point, Finset.sum_neg_distrib] at h
  linarith

/-- Three zeros and three poles with no zero on its own pole cancel exactly
when the matching is one of the two cyclic derangements. -/
theorem three_cycle {α : Type*} {z p : Fin 3 → α} (hzp : ∀ i, z i ≠ p i)
    (h : ∀ u, ∑ i, ((if u = z i then 1 else 0) - (if u = p i then 1 else 0) : ℤ) = 0) :
    (z 0 = p 1 ∧ z 1 = p 2 ∧ z 2 = p 0) ∨ (z 0 = p 2 ∧ z 1 = p 0 ∧ z 2 = p 1) := by
  have e : ∀ u, ((if u = z 0 then 1 else 0) - (if u = p 0 then 1 else 0) : ℤ) +
      ((if u = z 1 then 1 else 0) - (if u = p 1 then 1 else 0)) +
      ((if u = z 2 then 1 else 0) - (if u = p 2 then 1 else 0)) = 0 := fun u => by
    simpa only [Fin.sum_univ_three] using h u
  have hz0 : z 0 = p 1 ∨ z 0 = p 2 := by
    by_contra hc
    push Not at hc
    have := e (z 0)
    rw [if_pos rfl, if_neg (hzp 0), if_neg hc.1, if_neg hc.2] at this
    split_ifs at this <;> omega
  have hz1 : z 1 = p 0 ∨ z 1 = p 2 := by
    by_contra hc
    push Not at hc
    have := e (z 1)
    rw [if_pos rfl, if_neg (hzp 1), if_neg hc.1, if_neg hc.2] at this
    split_ifs at this <;> omega
  have hz2 : z 2 = p 0 ∨ z 2 = p 1 := by
    by_contra hc
    push Not at hc
    have := e (z 2)
    rw [if_pos rfl, if_neg (hzp 2), if_neg hc.1, if_neg hc.2] at this
    split_ifs at this <;> omega
  rcases hz0 with h01 | h02
  · rcases hz1 with h10 | h12
    · exfalso
      have := e (p 2)
      rw [← h10, ← h01, if_pos rfl, if_neg (Ne.symm (hzp 2))] at this
      split_ifs at this <;> omega
    · rcases hz2 with h20 | h21
      · exact Or.inl ⟨h01, h12, h20⟩
      · exfalso
        have := e (z 0)
        rw [← h12, if_pos rfl, if_neg (hzp 0), if_pos h01, if_pos (h01.trans h21.symm)] at this
        split_ifs at this <;> omega
  · rcases hz2 with h20 | h21
    · exfalso
      have := e (p 1)
      rw [← h20, ← h02, if_pos rfl, if_neg (Ne.symm (hzp 1))] at this
      split_ifs at this <;> omega
    · rcases hz1 with h10 | h12
      · exact Or.inr ⟨h02, h10, h21⟩
      · exfalso
        have := e (z 0)
        rw [← h21, if_pos rfl, if_neg (hzp 0), if_pos h02, if_pos (h02.trans h12.symm)] at this
        split_ifs at this <;> omega

private theorem sign_cancel {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {X Y : G} (h : ε • X = ε • Y) :
    X = Y := by
  rcases hε with rfl | rfl
  · simpa using h
  · simpa using h

/-- At the top level `m = ±M`, and the fibre only sees `M • Q`. -/
theorem ord_of_sign {A c : G} {M : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (Q : G) :
    ord A c (ε * M) Q =
      (if M • Q = ε • (-A - c) then 1 else 0) - (if M • Q = ε • (A - c) then 1 else 0) := by
  have key : ∀ B : G, (c + (ε * M) • Q = B) = (M • Q = ε • (B - c)) := by
    intro B
    apply propext
    rw [mul_smul, natCast_zsmul]
    constructor
    · intro h
      rw [← h]
      rcases hε with rfl | rfl <;> simp
    · intro h
      rw [h]
      rcases hε with rfl | rfl <;> simp
  unfold ord
  rw [key, key]

/-- In a cyclic matching of the top fibres the three signs agree, since a
mixed sign leaves `2A = 0`. The translations then differ by `∓A` and `±A`. -/
theorem cycle_translations {A : G} (hA3 : 3 • A = 0) (hA0 : A ≠ 0) {c : Fin 3 → G}
    {ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hcyc : (ε 0 • (-A - c 0) = ε 1 • (A - c 1) ∧ ε 1 • (-A - c 1) = ε 2 • (A - c 2) ∧
        ε 2 • (-A - c 2) = ε 0 • (A - c 0)) ∨
      (ε 0 • (-A - c 0) = ε 2 • (A - c 2) ∧ ε 1 • (-A - c 1) = ε 0 • (A - c 0) ∧
        ε 2 • (-A - c 2) = ε 1 • (A - c 1))) :
    ε 1 = ε 0 ∧ ε 2 = ε 0 ∧
      ((c 1 = c 0 - A ∧ c 2 = c 0 + A) ∨ (c 1 = c 0 + A ∧ c 2 = c 0 - A)) := by
  have h3 : A + A + A = 0 := by rw [← hA3]; abel
  have same : ε 1 = ε 0 ∧ ε 2 = ε 0 := by
    rcases hε 0 with e0 | e0 <;> rcases hε 1 with e1 | e1 <;> rcases hε 2 with e2 | e2 <;>
      rw [e0, e1, e2] at hcyc ⊢ <;>
      first
      | exact ⟨rfl, rfl⟩
      | (exfalso
         apply hA0
         rcases hcyc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
         first
         | linear_combination (norm := module) h3 + h0 + h1 + h2
         | linear_combination (norm := module) h3 - h0 - h1 - h2)
  refine ⟨same.1, same.2, ?_⟩
  rw [same.1, same.2] at hcyc
  rcases hε 0 with e0 | e0 <;> rw [e0] at hcyc <;>
    rcases hcyc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨by linear_combination (norm := module) h0 + h3,
      by linear_combination (norm := module) h0 + h1 + h3⟩
  · exact Or.inr ⟨by linear_combination (norm := module) -h1 - h3,
      by linear_combination (norm := module) h0 + h3⟩
  · exact Or.inl ⟨by linear_combination (norm := module) -h0 + h3,
      by linear_combination (norm := module) -h0 - h1 + h3⟩
  · exact Or.inr ⟨by linear_combination (norm := module) h1 - h3,
      by linear_combination (norm := module) -h0 + h3⟩

/-- Conversely, both orientations of the translation triangle have zero
divisor, so the alternative in `three_translations` is sharp. -/
theorem translations_balanced {A : G} (hA3 : 3 • A = 0) (c : G) (m : ℤ) (Q : G) :
    ord A c m Q + ord A (c - A) m Q + ord A (c + A) m Q = 0 := by
  have h3 : A + A + A = 0 := by rw [← hA3]; abel
  unfold ord
  rw [show c - A + m • Q = c + m • Q - A by abel, show c + A + m • Q = c + m • Q + A by abel]
  generalize c + m • Q = R
  have e1 : (R - A = -A) = (R = 0) := propext ⟨fun h => by linear_combination (norm := module) h,
    fun h => by linear_combination (norm := module) h⟩
  have e2 : (R - A = A) = (R = -A) := propext ⟨fun h => by linear_combination (norm := module) h + h3,
    fun h => by linear_combination (norm := module) h - h3⟩
  have e3 : (R + A = -A) = (R = A) := propext ⟨fun h => by linear_combination (norm := module) h - h3,
    fun h => by linear_combination (norm := module) h + h3⟩
  have e4 : (R + A = A) = (R = 0) := propext ⟨fun h => by linear_combination (norm := module) h,
    fun h => by linear_combination (norm := module) h⟩
  rw [e1, e2, e3, e4]
  ring

/-- **Divisor step.** If the product of `t(cᵢ + mᵢQ)` over three fibres has
zero divisor, then some projection is constant, or all multipliers agree
and the three points are `P, P ∓ A, P ± A`. -/
theorem three_translations (geo : MultiplicationData G) {A : G} (hA3 : 3 • A = 0)
    (hA0 : A ≠ 0) {c : Fin 3 → G} {m : Fin 3 → ℤ}
    (hdiv : ∀ Q, ∑ i, ord A (c i) (m i) Q = 0) :
    (∃ i, m i = 0) ∨
      (m 1 = m 0 ∧ m 2 = m 0 ∧
        ((c 1 = c 0 - A ∧ c 2 = c 0 + A) ∨ (c 1 = c 0 + A ∧ c 2 = c 0 - A))) := by
  by_cases hz : ∃ i, m i = 0
  · exact Or.inl hz
  push Not at hz
  right
  have hAA : A ≠ -A := fun h => hA0 (by
    have h3 : A + A + A = 0 := by rw [← hA3]; abel
    linear_combination (norm := module) h3 - h)
  have single : ∀ i, ¬ ∀ Q, ord A (c i) (m i) Q = 0 := fun i h => by
    obtain ⟨Q, hQ⟩ := exists_ord_one geo hAA (c i) (hz i)
    rw [h Q] at hQ
    exact zero_ne_one hQ
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup univ univ_nonempty fun i => (m i).natAbs
  set M := univ.sup fun i => (m i).natAbs with hMdef
  have hM : ∀ i, (m i).natAbs ≤ M := fun i =>
    Finset.le_sup (f := fun i => (m i).natAbs) (mem_univ i)
  have top := top_balanced (by simp) geo A c m hz hM hdiv
  -- Levels one and two would leave a single fibre with zero divisor.
  have hall : ∀ i, (m i).natAbs = M := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hT : i₀ ∈ univ.filter (fun i => (m i).natAbs = M) :=
      mem_filter.mpr ⟨mem_univ _, hi₀.symm⟩
    have hL : j ∈ univ.filter (fun i => ¬ (m i).natAbs = M) := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hcard := Finset.card_filter_add_card_filter_not (s := univ)
      (fun i : Fin 3 => (m i).natAbs = M)
    rw [card_univ, Fintype.card_fin] at hcard
    have low : ∀ Q, ∑ i ∈ univ.filter (fun i => ¬ (m i).natAbs = M), ord A (c i) (m i) Q = 0 :=
      fun Q => by
        have := Finset.sum_filter_add_sum_filter_not univ (fun i => (m i).natAbs = M)
          (fun i => ord A (c i) (m i) Q)
        rw [top Q, hdiv Q, zero_add] at this
        exact this
    have p1 := Finset.card_pos.mpr ⟨_, hT⟩
    have p2 := Finset.card_pos.mpr ⟨_, hL⟩
    rcases (show (univ.filter fun i => (m i).natAbs = M).card = 1 ∨
        (univ.filter fun i => ¬ (m i).natAbs = M).card = 1 by omega) with h | h
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      exact single a fun Q => by simpa [ha] using top Q
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      exact single a fun Q => by simpa [ha] using low Q
  have hM0 : 0 < M := by rw [← hall 0]; exact Int.natAbs_pos.mpr (hz 0)
  have sgn : ∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ m i = e * M := fun i => by
    rcases Int.natAbs_eq (m i) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hall i]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← hall i]; exact h⟩
  choose ε hε hm using sgn
  -- Level three: the divisor lives on `G/G[M]`, reached through `M • Q`.
  have hu : ∀ u : G, ∑ i, ((if u = ε i • (-A - c i) then 1 else 0) -
      (if u = ε i • (A - c i) then 1 else 0) : ℤ) = 0 := by
    intro u
    obtain ⟨Q, hQ⟩ := geo.surjective M hM0 u
    have hQ' : M • Q = u := hQ
    subst hQ'
    have e : ∀ i, ord A (c i) (m i) Q = (if M • Q = ε i • (-A - c i) then 1 else 0) -
        (if M • Q = ε i • (A - c i) then 1 else 0) := fun i => by
      rw [hm i]
      exact ord_of_sign (hε i) Q
    simpa only [e] using hdiv Q
  have hzp : ∀ i, ε i • (-A - c i) ≠ ε i • (A - c i) := fun i h =>
    hAA (sub_left_inj.mp (sign_cancel (hε i) h)).symm
  obtain ⟨s1, s2, hc⟩ := cycle_translations hA3 hA0 hε
    (three_cycle (z := fun i => ε i • (-A - c i)) (p := fun i => ε i • (A - c i)) hzp hu)
  exact ⟨by rw [hm 1, hm 0, s1], by rw [hm 2, hm 0, s2], hc⟩

#print axioms ord_neg
#print axioms quarter_fibre
#print axioms top_balanced
#print axioms three_cycle
#print axioms three_translations
#print axioms translations_balanced

end OMA.SemiMagicCubes.WholeSquareTieTorusDivisors
