import TwistedCubicProp4Roots

/-!
# Proposition 4: the real solutions of `X³ - Y³ = Δ`

General algebra for a real nonic `P` whose complex roots are nine distinct numbers `z i`, with
`z 0` real and `z (dn k) = conj (z (up k))` (`RootData`). A real solution of `X³ - Y³ = P` with
`deg X, deg Y ≤ 3` factors over `ℂ` as `(X - Y)(X - ζY)(X - ζ̄Y) = P`.

* `split`: `X - Y = a (X - z₀)(X - zᵤ)(X - z̄ᵤ)` for one pair `P0`, and `X - ζY = b ∏ (X - wⱼ)`
  with one root `wⱼ` from each other pair. This is a splitting `σ = (P0, s₀, s₁, s₂)`.
* `survivor`: for the actual roots of `ΔA`/`ΔB`, every `3 × 3` minor of `[F₀; Re F₁; Im F₁]`
  vanishes, so `σ` is one of the four survivors of the kernel check.
* `unique`: two real solutions with the same surviving splitting are equal.
* `classify`: four distinct known solutions are therefore all of them.

`prop4A`, `prop4B` (and `prop4_flips` for the four sign choices of the certificate script) state
the result for the actual nonics `ΔA = x₀³ - k₁x₁³` and `ΔB = x₀³ + k₁y₁³`.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp4

open Polynomial OMA.SemiMagicCubes.TwistedCubicIntervals ComplexConjugate

/-! ### A primitive cube root of unity -/

noncomputable def ζ : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ζ_add : ζ + conj ζ = -1 := by
  apply Complex.ext <;> norm_num [ζ]

theorem ζ_mul : ζ * conj ζ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ζ, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
    linear_combination (1 / 4 : ℝ) * h3
  · simp only [ζ, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

theorem ζ_ne_one : ζ ≠ 1 := fun h => by
  have := congrArg Complex.re h; norm_num [ζ] at this

theorem ζ_ne_zero : ζ ≠ 0 := fun h => by
  have := congrArg Complex.re h; norm_num [ζ] at this

/-! ### Root data and the finite combinatorics -/

/-- The index of the conjugate root. -/
def sig (i : Fin 9) : Fin 9 :=
  if i = 0 then 0 else if h : i.val ≤ 4 then ⟨i.val + 4, by omega⟩ else ⟨i.val - 4, by omega⟩

/-- The root `z (up k)` (`s = false`) or its conjugate `z (dn k)` (`s = true`). -/
def idx (k : Fin 4) (s : Bool) : Fin 9 := if s then dn k else up k

/-- The finite combinatorics of a splitting (all subsets of `Fin 9`). -/
theorem comb : ∀ SB : Finset (Fin 9), SB.card = 3 → Disjoint SB (SB.image sig) →
    (Finset.univ \ (SB ∪ SB.image sig)).card = 3 →
    ∃ P0 : Fin 4, ∃ s0 s1 s2 : Bool,
      Finset.univ \ (SB ∪ SB.image sig) = {0, up P0, dn P0} ∧
      SB = {idx ((others P0).getD 0 0) s0, idx ((others P0).getD 1 0) s1,
        idx ((others P0).getD 2 0) s2} := by
  decide +kernel

theorem sig_sig : ∀ i : Fin 9, sig (sig i) = i := by decide +kernel

theorem sig_cases : ∀ i : Fin 9, (i = 0 ∧ sig i = 0) ∨ (∃ k, i = up k ∧ sig i = dn k) ∨
    (∃ k, i = dn k ∧ sig i = up k) := by decide +kernel

theorem A_distinct : ∀ P0 : Fin 4, (0 : Fin 9) ≠ up P0 ∧ (0 : Fin 9) ≠ dn P0 ∧ up P0 ≠ dn P0 := by
  decide +kernel

theorem idx_distinct : ∀ (P0 : Fin 4) (s0 s1 s2 : Bool),
    idx ((others P0).getD 0 0) s0 ≠ idx ((others P0).getD 1 0) s1 ∧
    idx ((others P0).getD 0 0) s0 ≠ idx ((others P0).getD 2 0) s2 ∧
    idx ((others P0).getD 1 0) s1 ≠ idx ((others P0).getD 2 0) s2 := by
  decide +kernel

/-- Root data of a real nonic: nine distinct roots, `z 0` real, conjugate pairs `up`/`dn`. -/
structure RootData (P : ℝ[X]) (z : Fin 9 → ℂ) : Prop where
  inj : Function.Injective z
  real0 : (z 0).im = 0
  conjd : ∀ k, z (dn k) = conj (z (up k))
  lc_ne : P.leadingCoeff ≠ 0
  fac : P.map (algebraMap ℝ ℂ) = C ((P.leadingCoeff : ℝ) : ℂ) * ∏ i, (X - C (z i))

theorem RootData.z_sig {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) (i : Fin 9) :
    z (sig i) = conj (z i) := by
  rcases sig_cases i with ⟨rfl, h⟩ | ⟨k, rfl, h⟩ | ⟨k, rfl, h⟩
  · rw [h]; exact (Complex.conj_eq_iff_im.mpr D.real0).symm
  · rw [h, D.conjd]
  · rw [h, D.conjd, starRingEnd_self_apply]

theorem RootData.root {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) (i : Fin 9) :
    aeval (z i) P = 0 := by
  rw [← eval_map_algebraMap, D.fac, eval_mul, eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]

/-! ### Cubics -/

theorem F_monic (w0 w1 w2 : ℂ) : ((X - C w0) * (X - C w1) * (X - C w2)).Monic :=
  ((monic_X_sub_C w0).mul (monic_X_sub_C w1)).mul (monic_X_sub_C w2)

/-- A nonzero polynomial of degree at most three with three distinct roots. -/
theorem cubic_of_roots {q : ℂ[X]} (hq : q ≠ 0) (hd : q.natDegree ≤ 3) {w0 w1 w2 : ℂ}
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2) (r0 : q.eval w0 = 0) (r1 : q.eval w1 = 0)
    (r2 : q.eval w2 = 0) : q = C (q.coeff 3) * ((X - C w0) * (X - C w1) * (X - C w2)) := by
  have c01 : IsCoprime (X - C w0) (X - C w1) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h01).isUnit
  have c02 : IsCoprime (X - C w0) (X - C w2) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h02).isUnit
  have c12 : IsCoprime (X - C w1) (X - C w2) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h12).isUnit
  have hdvd : (X - C w0) * (X - C w1) * (X - C w2) ∣ q :=
    (c02.mul_left c12).mul_dvd (c01.mul_dvd (dvd_iff_isRoot.mpr r0) (dvd_iff_isRoot.mpr r1))
      (dvd_iff_isRoot.mpr r2)
  obtain ⟨r, hr⟩ := hdvd
  have hm := F_monic w0 w1 w2
  have hmd : ((X - C w0) * (X - C w1) * (X - C w2)).natDegree = 3 := by
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hr0 : r ≠ 0 := fun e => hq (by rw [hr, e, mul_zero])
  have hrd : r.natDegree = 0 := by
    have := natDegree_mul hm.ne_zero hr0
    rw [← hr, hmd] at this; omega
  obtain ⟨c, hc⟩ : ∃ c, r = C c := ⟨_, eq_C_of_natDegree_eq_zero hrd⟩
  have hcoef : q.coeff 3 = c := by
    rw [hr, hc, coeff_mul_C, ← hmd, hm.coeff_natDegree, one_mul]
  rw [hcoef, hr, hc, mul_comm]

/-- At most `natDegree` of the distinct `z i` are roots of a nonzero polynomial. -/
theorem card_roots_le {q : ℂ[X]} (hq : q ≠ 0) {z : Fin 9 → ℂ} (hz : Function.Injective z)
    (S : Finset (Fin 9)) (hS : ∀ i ∈ S, q.eval (z i) = 0) : S.card ≤ q.natDegree := by
  classical
  rw [← Finset.card_image_of_injective S hz]
  refine card_le_degree_of_subset_roots fun w hw => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  exact (mem_roots hq).mpr (hS i hi)

/-- Ascending coefficients of `(X - a)(X - b)(X - c)`. -/
theorem coeff_cubic (a b c : ℂ) (m : Fin 4) :
    ((X - C a) * (X - C b) * (X - C c)).coeff m = f1R a b c m := by
  have e : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X + C (-(a * b * c)) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [e]
  fin_cases m <;>
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] <;> simp [f1R]

theorem f1R_real (ρ : ℝ) (b : ℂ) (m : Fin 4) : f1R (ρ : ℂ) b (conj b) m = (f0R ρ b m : ℂ) := by
  fin_cases m <;> apply Complex.ext <;>
    simp [f1R, f0R, Complex.mul_re, Complex.mul_im] <;> ring

/-! ### Real solutions and their three complex factors -/

noncomputable abbrev cpx (p : ℝ[X]) : ℂ[X] := p.map (algebraMap ℝ ℂ)

theorem cpx_eval_conj (p : ℝ[X]) (w : ℂ) : (cpx p).eval (conj w) = conj ((cpx p).eval w) := by
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_conj]

theorem cpx_coeff (p : ℝ[X]) (m : ℕ) : (cpx p).coeff m = ((p.coeff m : ℝ) : ℂ) := by
  rw [coeff_map]; rfl

/-- The three complex cubic factors of `X³ - Y³`. -/
noncomputable def fA (X Y : ℝ[X]) : ℂ[X] := cpx X - cpx Y
noncomputable def fB (X Y : ℝ[X]) : ℂ[X] := cpx X - C ζ * cpx Y
noncomputable def fB' (X Y : ℝ[X]) : ℂ[X] := cpx X - C (conj ζ) * cpx Y

theorem prod_factors (X Y : ℝ[X]) : fA X Y * fB X Y * fB' X Y = cpx (X ^ 3 - Y ^ 3) := by
  have h1 : C ζ + C (conj ζ) = (-1 : ℂ[X]) := by rw [← C_add, ζ_add, C_neg, C_1]
  have h2 : C ζ * C (conj ζ) = (1 : ℂ[X]) := by rw [← C_mul, ζ_mul, C_1]
  simp only [fA, fB, fB', cpx, Polynomial.map_sub, Polynomial.map_pow]
  linear_combination (map (algebraMap ℝ ℂ) X * map (algebraMap ℝ ℂ) Y ^ 2 -
      map (algebraMap ℝ ℂ) X ^ 2 * map (algebraMap ℝ ℂ) Y) * h1 +
    (map (algebraMap ℝ ℂ) X * map (algebraMap ℝ ℂ) Y ^ 2 - map (algebraMap ℝ ℂ) Y ^ 3) * h2

theorem fA_rel (X Y : ℝ[X]) : fA X Y = -(C ζ * fB X Y) - C (conj ζ) * fB' X Y := by
  have h1 : C ζ + C (conj ζ) = (-1 : ℂ[X]) := by rw [← C_add, ζ_add, C_neg, C_1]
  have h2 : C ζ * C ζ + C (conj ζ) * C (conj ζ) = (-1 : ℂ[X]) := by
    rw [← C_mul, ← C_mul, ← C_add]
    have : ζ * ζ + conj ζ * conj ζ = -1 := by
      have e : ζ * ζ + conj ζ * conj ζ = (ζ + conj ζ) ^ 2 - 2 * (ζ * conj ζ) := by ring
      rw [e, ζ_add, ζ_mul]; norm_num
    rw [this, C_neg, C_1]
  simp only [fA, fB, fB']
  linear_combination cpx X * h1 - cpx Y * h2

theorem fB'_eval (X Y : ℝ[X]) (w : ℂ) : (fB' X Y).eval (conj w) = conj ((fB X Y).eval w) := by
  simp only [fB, fB', eval_sub, eval_mul, eval_C, cpx_eval_conj, map_sub, map_mul]

theorem fB'_coeff (X Y : ℝ[X]) (m : ℕ) : (fB' X Y).coeff m = conj ((fB X Y).coeff m) := by
  simp only [fB, fB', coeff_sub, coeff_C_mul, cpx_coeff, map_sub, map_mul, Complex.conj_ofReal]

theorem deg_le {X Y : ℝ[X]} (hX : X.natDegree ≤ 3) (hY : Y.natDegree ≤ 3) (c : ℂ) :
    (cpx X - C c * cpx Y).natDegree ≤ 3 :=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hX)
    ((natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans hY)))

/-- `Re (X - Y)_m = -2 Re (ζ (X - ζY)_m)`, from `X - Y = -ζ(X - ζY) - ζ̄(X - ζ̄Y)`. -/
theorem coeff_rel (X Y : ℝ[X]) (m : ℕ) :
    ((fA X Y).coeff m).re = -2 * (ζ * (fB X Y).coeff m).re := by
  rw [fA_rel, coeff_sub, coeff_neg, coeff_C_mul, coeff_C_mul, fB'_coeff]
  have : conj ζ * conj ((fB X Y).coeff m) = conj (ζ * (fB X Y).coeff m) := by rw [map_mul]
  rw [this, Complex.sub_re, Complex.neg_re, Complex.conj_re]; ring

/-! ### Splittings -/

/-- The roots of `F₁` for the splitting `σ = (P0, s₀, s₁, s₂)`. -/
noncomputable def wz (z : Fin 9 → ℂ) (σ : Fin 4 × Bool × Bool × Bool) : Fin 3 → ℂ :=
  ![z (idx ((others σ.1).getD 0 0) σ.2.1), z (idx ((others σ.1).getD 1 0) σ.2.2.1),
    z (idx ((others σ.1).getD 2 0) σ.2.2.2)]

noncomputable def F0p (z : Fin 9 → ℂ) (P0 : Fin 4) : ℂ[X] :=
  (X - C (z 0)) * (X - C (z (up P0))) * (X - C (z (dn P0)))

noncomputable def F1p (w : Fin 3 → ℂ) : ℂ[X] := (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2))

/-- The real solution `(X, Y)` has splitting `σ`. -/
def IsSplit (z : Fin 9 → ℂ) (X Y : ℝ[X]) (σ : Fin 4 × Bool × Bool × Bool) : Prop :=
  ∃ a : ℝ, ∃ b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ fA X Y = C (a : ℂ) * F0p z σ.1 ∧
    fB X Y = C b * F1p (wz z σ) ∧ fB' X Y = C (conj b) * F1p (fun j => conj (wz z σ j))

/-- **Every real solution has a splitting.** -/
theorem split {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) {X Y : ℝ[X]} (hX : X.natDegree ≤ 3)
    (hY : Y.natDegree ≤ 3) (h : X ^ 3 - Y ^ 3 = P) : ∃ σ, IsSplit z X Y σ := by
  classical
  have hP : cpx P ≠ 0 := by
    intro e
    apply D.lc_ne
    have := congrArg leadingCoeff e
    rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective, leadingCoeff_zero] at this
    exact (algebraMap ℝ ℂ).injective (by rw [this, map_zero])
  have hprod : fA X Y * fB X Y * fB' X Y = cpx P := by rw [prod_factors, h]
  have hA : fA X Y ≠ 0 := fun e => hP (by rw [← hprod, e, zero_mul, zero_mul])
  have hB : fB X Y ≠ 0 := fun e => hP (by rw [← hprod, e, mul_zero, zero_mul])
  have hB' : fB' X Y ≠ 0 := fun e => hP (by rw [← hprod, e, mul_zero])
  have dA : (fA X Y).natDegree ≤ 3 := by
    have := deg_le hX hY 1; rwa [C_1, one_mul] at this
  have dB : (fB X Y).natDegree ≤ 3 := deg_le hX hY ζ
  have dB' : (fB' X Y).natDegree ≤ 3 := deg_le hX hY (conj ζ)
  obtain ⟨SA, mA⟩ : ∃ S : Finset (Fin 9), ∀ i, i ∈ S ↔ (fA X Y).eval (z i) = 0 :=
    ⟨Finset.univ.filter fun i => (fA X Y).eval (z i) = 0, fun i => by simp⟩
  obtain ⟨SB, mB⟩ : ∃ S : Finset (Fin 9), ∀ i, i ∈ S ↔ (fB X Y).eval (z i) = 0 :=
    ⟨Finset.univ.filter fun i => (fB X Y).eval (z i) = 0, fun i => by simp⟩
  obtain ⟨SB', mB'⟩ : ∃ S : Finset (Fin 9), ∀ i, i ∈ S ↔ (fB' X Y).eval (z i) = 0 :=
    ⟨Finset.univ.filter fun i => (fB' X Y).eval (z i) = 0, fun i => by simp⟩
  have cA : SA.card ≤ 3 := (card_roots_le hA D.inj SA fun i hi => (mA i).mp hi).trans dA
  have cB : SB.card ≤ 3 := (card_roots_le hB D.inj SB fun i hi => (mB i).mp hi).trans dB
  have cB' : SB'.card ≤ 3 := (card_roots_le hB' D.inj SB' fun i hi => (mB' i).mp hi).trans dB'
  have cover : ∀ i, i ∈ SA ∨ i ∈ SB ∨ i ∈ SB' := by
    intro i
    have h0 : (cpx P).eval (z i) = 0 := by rw [eval_map_algebraMap]; exact D.root i
    rw [← hprod, eval_mul, eval_mul] at h0
    rw [mA, mB, mB']
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)
  have sigB : SB' = SB.image sig := by
    ext i
    rw [mB', Finset.mem_image]
    constructor
    · intro hi
      refine ⟨sig i, (mB _).mpr ?_, sig_sig i⟩
      have e := fB'_eval X Y (conj (z i))
      rw [starRingEnd_self_apply, hi] at e
      rw [D.z_sig]
      simpa using e.symm
    · rintro ⟨j, hj, rfl⟩
      rw [D.z_sig, fB'_eval, (mB j).mp hj, map_zero]
  have huniv : SA ∪ SB ∪ SB' = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases cover i with h' | h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  have h9 : (SA ∪ SB ∪ SB').card = 9 := by rw [huniv]; simp
  have u1 := Finset.card_union_add_card_inter SA SB
  have u2 := Finset.card_union_add_card_inter (SA ∪ SB) SB'
  have i1 : (SA ∩ SB).card = 0 := by omega
  have i2 : ((SA ∪ SB) ∩ SB').card = 0 := by omega
  have eA : SA.card = 3 := by omega
  have eB : SB.card = 3 := by omega
  have dAB : Disjoint SA SB :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp i1)
  have dABB' : Disjoint (SA ∪ SB) SB' :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp i2)
  have hSA : SA = Finset.univ \ (SB ∪ SB.image sig) := by
    rw [← sigB]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    constructor
    · intro hi
      exact ⟨fun hb => Finset.disjoint_left.mp dAB hi hb,
        fun hb' => Finset.disjoint_left.mp dABB' (Finset.mem_union_left _ hi) hb'⟩
    · rintro ⟨h1, h2⟩
      rcases cover i with h' | h' | h'
      · exact h'
      · exact absurd h' h1
      · exact absurd h' h2
  have dBB : Disjoint SB (SB.image sig) := by
    rw [← sigB]; exact Finset.disjoint_of_subset_left Finset.subset_union_right dABB'
  obtain ⟨P0, s0, s1, s2, hA3, hB3⟩ := comb SB eB dBB (by rw [← hSA]; exact eA)
  rw [← hSA] at hA3
  have zne : ∀ {i j : Fin 9}, i ≠ j → z i ≠ z j := fun hij e => hij (D.inj e)
  have cne : ∀ {i j : Fin 9}, i ≠ j → conj (z i) ≠ conj (z j) :=
    fun hij e => zne hij ((starRingEnd ℂ).injective e)
  obtain ⟨dA1, dA2, dA3⟩ := A_distinct P0
  obtain ⟨dB1, dB2, dB3⟩ := idx_distinct P0 s0 s1 s2
  have rA : ∀ i ∈ ({0, up P0, dn P0} : Finset (Fin 9)), (fA X Y).eval (z i) = 0 :=
    fun i hi => (mA i).mp (by rw [hA3]; exact hi)
  have rB : ∀ i ∈ ({idx ((others P0).getD 0 0) s0, idx ((others P0).getD 1 0) s1,
      idx ((others P0).getD 2 0) s2} : Finset (Fin 9)), (fB X Y).eval (z i) = 0 :=
    fun i hi => (mB i).mp (by rw [hB3]; exact hi)
  have rB' : ∀ i ∈ ({idx ((others P0).getD 0 0) s0, idx ((others P0).getD 1 0) s1,
      idx ((others P0).getD 2 0) s2} : Finset (Fin 9)), (fB' X Y).eval (conj (z i)) = 0 :=
    fun i hi => by rw [fB'_eval, rB i hi, map_zero]
  have eqA := cubic_of_roots hA dA (zne dA1) (zne dA2) (zne dA3) (rA 0 (by simp))
    (rA _ (by simp)) (rA _ (by simp))
  have eqB := cubic_of_roots hB dB (zne dB1) (zne dB2) (zne dB3) (rB _ (by simp))
    (rB _ (by simp)) (rB _ (by simp))
  have eqB' := cubic_of_roots hB' dB' (cne dB1) (cne dB2) (cne dB3) (rB' _ (by simp))
    (rB' _ (by simp)) (rB' _ (by simp))
  have ha : (fA X Y).coeff 3 = ((X.coeff 3 - Y.coeff 3 : ℝ) : ℂ) := by
    simp only [fA, coeff_sub, cpx_coeff, Complex.ofReal_sub]
  refine ⟨(P0, s0, s1, s2), X.coeff 3 - Y.coeff 3, (fB X Y).coeff 3, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; apply hA; rw [eqA, ha, e]; simp
  · intro e; apply hB; rw [eqB, e]; simp
  · rw [← ha]; exact eqA
  · exact eqB
  · rw [← fB'_coeff]; exact eqB'

/-! ### Survivors and uniqueness -/

theorem F0p_coeff {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) (P0 : Fin 4) (m : Fin 4) :
    (F0p z P0).coeff m = (f0R (z 0).re (z (up P0)) m : ℂ) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, z 0 = ρ := ⟨(z 0).re, Complex.ext (by simp) (by simp [D.real0])⟩
  rw [F0p, coeff_cubic, D.conjd, hρ, Complex.ofReal_re, f1R_real]

theorem ws_eq {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) (P0 : Fin 4) (s0 s1 s2 : Bool) :
    wz z (P0, s0, s1, s2) = ws (fun k => z (up k)) P0 s0 s1 s2 := by
  have h : ∀ k s, z (idx k s) = wR (fun k => z (up k)) k s := by
    intro k s; cases s
    · simp [idx, wR]
    · simp [idx, wR, D.conjd]
  simp only [wz, ws, h]

/-- **A real solution has a surviving splitting.** All `3 × 3` minors of `[F₀; Re F₁; Im F₁]`
vanish, so `reject` excludes every non-survivor. -/
theorem survivor {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) {cs : List (ℚ × ℚ)}
    {surv : List (Fin 4 × Bool × Bool × Bool)} (hs : splitOK cs surv = true)
    (hρ : (rhoI cs).mem (z 0).re) (hβ : ∀ k, (boxI cs k).mem (z (up k))) {X Y : ℝ[X]}
    {σ : Fin 4 × Bool × Bool × Bool} (hσ : IsSplit z X Y σ) : σ ∈ surv := by
  obtain ⟨P0, s0, s1, s2⟩ := σ
  obtain ⟨a, b, ha, -, hA, hB, -⟩ := hσ
  dsimp only at hA hB
  by_contra hns
  obtain ⟨c, -, hne⟩ := reject hs hρ hβ hns
  apply hne
  obtain ⟨w, hw⟩ : ∃ w, w = ws (fun k => z (up k)) P0 s0 s1 s2 := ⟨_, rfl⟩
  have key : ∀ m : Fin 4, f0R (z 0).re (z (up P0)) m =
      (-2 * (ζ * b).re / a) * (f1R (w 0) (w 1) (w 2) m).re +
        (2 * (ζ * b).im / a) * (f1R (w 0) (w 1) (w 2) m).im := by
    intro m
    have e := coeff_rel X Y m
    rw [hA, hB, coeff_C_mul, coeff_C_mul, F0p_coeff D, ws_eq D, ← hw, F1p, coeff_cubic,
      Complex.re_ofReal_mul, Complex.ofReal_re, ← mul_assoc, Complex.mul_re] at e
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff ha]
    linear_combination e
  simp only [minorR, det3R]
  rw [← hw]
  simp only [key]
  ring

/-- **Uniqueness.** Two real solutions with the same splitting, for which `Re F₁, Im F₁` are
independent, are equal. -/
theorem unique {P : ℝ[X]} {z : Fin 9 → ℂ} {X Y X' Y' : ℝ[X]} (h : X ^ 3 - Y ^ 3 = P)
    (h' : X' ^ 3 - Y' ^ 3 = P) {σ : Fin 4 × Bool × Bool × Bool} (hσ : IsSplit z X Y σ)
    (hσ' : IsSplit z X' Y' σ) (hind : ∃ c1 c2 : ℕ,
      ((F1p (wz z σ)).coeff c1).re * ((F1p (wz z σ)).coeff c2).im -
        ((F1p (wz z σ)).coeff c2).re * ((F1p (wz z σ)).coeff c1).im ≠ 0) :
    X = X' ∧ Y = Y' := by
  obtain ⟨a, b, ha, hb, hA, hB, hB'⟩ := hσ
  obtain ⟨a', b', ha', hb', hA', hB'', hB'''⟩ := hσ'
  obtain ⟨c1, c2, hdet⟩ := hind
  obtain ⟨f, hf⟩ : ∃ f, f = F1p (wz z σ) := ⟨_, rfl⟩
  rw [← hf] at hdet hB hB''
  have rel : ∀ m, a * ((F0p z σ.1).coeff m).re = -2 * ((ζ * b) * f.coeff m).re := by
    intro m
    have e := coeff_rel X Y m
    rw [hA, hB, coeff_C_mul, coeff_C_mul, Complex.re_ofReal_mul, ← mul_assoc] at e
    exact e
  have rel' : ∀ m, a' * ((F0p z σ.1).coeff m).re = -2 * ((ζ * b') * f.coeff m).re := by
    intro m
    have e := coeff_rel X' Y' m
    rw [hA', hB'', coeff_C_mul, coeff_C_mul, Complex.re_ofReal_mul, ← mul_assoc] at e
    exact e
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ζ * ((a' : ℂ) * b - (a : ℂ) * b') := ⟨_, rfl⟩
  have hγm : ∀ m, γ.re * (f.coeff m).re - γ.im * (f.coeff m).im = 0 := by
    intro m
    have e1 := rel m
    have e2 := rel' m
    rw [hγ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im] at e1 e2 ⊢
    linear_combination (a' * e1 - a * e2) / 2
  have g1 := hγm c1
  have g2 := hγm c2
  have hre : γ.re = 0 := by
    have : γ.re * ((f.coeff c1).re * (f.coeff c2).im - (f.coeff c2).re * (f.coeff c1).im) = 0 := by
      linear_combination (f.coeff c2).im * g1 - (f.coeff c1).im * g2
    exact (mul_eq_zero.mp this).resolve_right hdet
  have him : γ.im = 0 := by
    have : γ.im * ((f.coeff c1).re * (f.coeff c2).im - (f.coeff c2).re * (f.coeff c1).im) = 0 := by
      linear_combination (f.coeff c2).re * g1 - (f.coeff c1).re * g2
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hab : (a' : ℂ) * b = a * b' := by
    have h0 : γ = 0 := Complex.ext hre him
    rw [hγ] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ζ_ne_zero)
  have hab' : (a' : ℂ) * conj b = a * conj b' := by
    have := congrArg conj hab
    simpa only [map_mul, Complex.conj_ofReal] using this
  -- leading coefficients: `a b b̄ = a' b' b̄'`
  have hprod : fA X Y * fB X Y * fB' X Y = cpx P := by rw [prod_factors, h]
  have hprod' : fA X' Y' * fB X' Y' * fB' X' Y' = cpx P := by rw [prod_factors, h']
  rw [hA, hB, hB'] at hprod
  rw [hA', hB'', hB'''] at hprod'
  have hM : F0p z σ.1 * f * F1p (fun j => conj (wz z σ j)) ≠ 0 := by
    have m0 : (F0p z σ.1).Monic := F_monic _ _ _
    have m1 : f.Monic := by rw [hf]; exact F_monic _ _ _
    have m2 : (F1p (fun j => conj (wz z σ j))).Monic := F_monic _ _ _
    exact ((m0.mul m1).mul m2).ne_zero
  have hn : (a : ℂ) * b * conj b = a' * b' * conj b' := by
    have e : C ((a : ℂ) * b * conj b) * (F0p z σ.1 * f * F1p (fun j => conj (wz z σ j))) =
        C ((a' : ℂ) * b' * conj b') * (F0p z σ.1 * f * F1p (fun j => conj (wz z σ j))) := by
      simp only [map_mul]
      linear_combination hprod - hprod'
    exact C_injective (mul_right_cancel₀ hM e)
  have hbb : b * conj b ≠ 0 := mul_ne_zero hb (by simpa using hb)
  have h3 : ((a ^ 3 : ℝ) : ℂ) = ((a' ^ 3 : ℝ) : ℂ) := by
    push_cast
    have : ((a : ℂ) ^ 3 - (a' : ℂ) ^ 3) * (b * conj b) = 0 := by
      linear_combination (a : ℂ) ^ 2 * hn - (a' : ℂ) * a * conj b' * hab -
        (a' : ℂ) ^ 2 * b * hab'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hbb)
  have haa : a = a' :=
    (Odd.strictMono_pow (R := ℝ) (⟨1, by norm_num⟩ : Odd 3)).injective (by exact_mod_cast h3)
  subst haa
  have hbb' : b = b' := by
    have : (a : ℂ) * (b - b') = 0 := by linear_combination hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by exact_mod_cast ha))
  subst hbb'
  have E1 : cpx X - cpx Y = cpx X' - cpx Y' := hA.trans hA'.symm
  have E2 : cpx X - C ζ * cpx Y = cpx X' - C ζ * cpx Y' := hB.trans hB''.symm
  have hz1 : (C ζ - 1 : ℂ[X]) ≠ 0 := by
    rw [← C_1, ← C_sub]; exact C_ne_zero.mpr (sub_ne_zero.mpr ζ_ne_one)
  have hYY : cpx Y = cpx Y' := by
    have : (C ζ - 1) * (cpx Y - cpx Y') = 0 := by linear_combination E1 - E2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz1)
  have hXX : cpx X = cpx X' := by linear_combination E1 + hYY
  exact ⟨map_injective _ (algebraMap ℝ ℂ).injective hXX,
    map_injective _ (algebraMap ℝ ℂ).injective hYY⟩

/-- A real solution of `X³ - Y³ = P` in polynomials of degree at most three. -/
def Sol (P : ℝ[X]) (K : ℝ[X] × ℝ[X]) : Prop :=
  K.1.natDegree ≤ 3 ∧ K.2.natDegree ≤ 3 ∧ K.1 ^ 3 - K.2 ^ 3 = P

/-- **Counting.** If the splitting check holds for the actual roots and there are four distinct
known solutions, they are all the real solutions. -/
theorem classify {P : ℝ[X]} {z : Fin 9 → ℂ} (D : RootData P z) {cs : List (ℚ × ℚ)}
    {surv : List (Fin 4 × Bool × Bool × Bool)} (hs : splitOK cs surv = true)
    (hρ : (rhoI cs).mem (z 0).re) (hβ : ∀ k, (boxI cs k).mem (z (up k)))
    (hcard : surv.toFinset.card ≤ 4) {K0 K1 K2 K3 : ℝ[X] × ℝ[X]} (hK0 : Sol P K0)
    (hK1 : Sol P K1) (hK2 : Sol P K2) (hK3 : Sol P K3) (h01 : K0 ≠ K1) (h02 : K0 ≠ K2)
    (h03 : K0 ≠ K3) (h12 : K1 ≠ K2) (h13 : K1 ≠ K3) (h23 : K2 ≠ K3) {K : ℝ[X] × ℝ[X]}
    (hK : Sol P K) : K = K0 ∨ K = K1 ∨ K = K2 ∨ K = K3 := by
  classical
  have uniq : ∀ {L L' : ℝ[X] × ℝ[X]} {σ}, Sol P L → Sol P L' → IsSplit z L.1 L.2 σ →
      IsSplit z L'.1 L'.2 σ → L = L' := by
    intro L L' σ hL hL' hσ hσ'
    have hsv := survivor D hs hρ hβ hσ
    obtain ⟨P0, s0, s1, s2⟩ := σ
    obtain ⟨c, -, hc⟩ := indep hs hβ hsv
    obtain ⟨e1, e2⟩ := unique hL.2.2 hL'.2.2 hσ hσ' ⟨c.1, c.2, by
      rw [ws_eq D]; simp only [F1p, coeff_cubic]; exact hc⟩
    exact Prod.ext e1 e2
  have ne : ∀ {L L' : ℝ[X] × ℝ[X]} {τ τ'}, Sol P L → Sol P L' → IsSplit z L.1 L.2 τ →
      IsSplit z L'.1 L'.2 τ' → L ≠ L' → τ ≠ τ' := by
    intro L L' τ τ' hL hL' ht ht' hne e
    subst e
    exact hne (uniq hL hL' ht ht')
  obtain ⟨σ0, hs0⟩ := split D hK0.1 hK0.2.1 hK0.2.2
  obtain ⟨σ1, hs1⟩ := split D hK1.1 hK1.2.1 hK1.2.2
  obtain ⟨σ2, hs2⟩ := split D hK2.1 hK2.2.1 hK2.2.2
  obtain ⟨σ3, hs3⟩ := split D hK3.1 hK3.2.1 hK3.2.2
  obtain ⟨σ, hσ⟩ := split D hK.1 hK.2.1 hK.2.2
  have n01 := ne hK0 hK1 hs0 hs1 h01
  have n02 := ne hK0 hK2 hs0 hs2 h02
  have n03 := ne hK0 hK3 hs0 hs3 h03
  have n12 := ne hK1 hK2 hs1 hs2 h12
  have n13 := ne hK1 hK3 hs1 hs3 h13
  have n23 := ne hK2 hK3 hs2 hs3 h23
  have hc4 : ({σ0, σ1, σ2, σ3} : Finset (Fin 4 × Bool × Bool × Bool)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
      Finset.card_insert_of_notMem (by simp [n12, n13]), Finset.card_pair_eq_two_iff.mpr n23]
  have hsub : ({σ0, σ1, σ2, σ3} : Finset (Fin 4 × Bool × Bool × Bool)) ⊆ surv.toFinset := by
    intro τ hτ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    rw [List.mem_toFinset]
    rcases hτ with rfl | rfl | rfl | rfl
    · exact survivor D hs hρ hβ hs0
    · exact survivor D hs hρ hβ hs1
    · exact survivor D hs hρ hβ hs2
    · exact survivor D hs hρ hβ hs3
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc4]; exact hcard)
  have hmem : σ ∈ ({σ0, σ1, σ2, σ3} : Finset (Fin 4 × Bool × Bool × Bool)) := by
    rw [heq, List.mem_toFinset]; exact survivor D hs hρ hβ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl (uniq hK hK0 hσ hs0)
  · exact Or.inr (Or.inl (uniq hK hK1 hσ hs1))
  · exact Or.inr (Or.inr (Or.inl (uniq hK hK2 hσ hs2)))
  · exact Or.inr (Or.inr (Or.inr (uniq hK hK3 hσ hs3)))

/-! ### The exact row identity `D₀ = k₁D₁` and the known solutions -/

theorem xv_four : xv ^ 4 = xv ^ 2 + 3 := by
  have h1 : xv ^ 2 = (1 + Real.sqrt 13) / 2 := Real.sq_sqrt (by positivity)
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  linear_combination (xv ^ 2 + (1 + Real.sqrt 13) / 2 - 1) * h1 + (1 / 4 : ℝ) * h13

theorem rv_sq : rv ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- **`D₀ = k₁D₁`**, exactly: `x₀³ - y₀³ = k₁(x₁³ - y₁³)`. -/
theorem rows_ident : x0 ^ 3 - y0 ^ 3 = C k1 * (x1 ^ 3 - y1 ^ 3) := by
  apply Polynomial.funext
  intro t
  have hx := xv_four
  have hr := rv_sq
  simp only [x0, y0, x1, y1, k1, cubR, kv, Kel.val, kx0, ky0, kx1, ky1, kk1, eval_sub, eval_pow,
    eval_mul, eval_add, eval_C, eval_X, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  linear_combination ((-76 / 3 : ℝ) * rv + (686 / 81 : ℝ) * rv ^ 3 + (-142 / 9 : ℝ) * xv ^ 2 * rv + (1372 / 243 : ℝ) * xv ^ 2 * rv ^ 3 + (56 / 81 : ℝ) * xv ^ 4 * rv + (686 / 729 : ℝ) * xv ^ 4 * rv ^ 3 + (56 / 243 : ℝ) * xv ^ 6 * rv + (572 / 9 : ℝ) * t * xv * rv + (-196 / 9 : ℝ) * t * xv * rv ^ 3 + (-748 / 81 : ℝ) * t * xv ^ 3 * rv + (-496 / 243 : ℝ) * t * xv ^ 5 * rv + (196 / 243 : ℝ) * t * xv ^ 5 * rv ^ 3 + (16 / 243 : ℝ) * t * xv ^ 7 * rv + (-1126 / 9 : ℝ) * t ^ 2 * rv + (42 : ℝ) * t ^ 2 * rv ^ 3 + (2366 / 81 : ℝ) * t ^ 2 * xv ^ 2 * rv + (-56 / 9 : ℝ) * t ^ 2 * xv ^ 2 * rv ^ 3 + (1664 / 243 : ℝ) * t ^ 2 * xv ^ 4 * rv + (-434 / 243 : ℝ) * t ^ 2 * xv ^ 4 * rv ^ 3 + (-136 / 243 : ℝ) * t ^ 2 * xv ^ 6 * rv + (56 / 243 : ℝ) * t ^ 2 * xv ^ 6 * rv ^ 3 + (-1192 / 27 : ℝ) * t ^ 3 * xv * rv + (344 / 27 : ℝ) * t ^ 3 * xv * rv ^ 3 + (-904 / 81 : ℝ) * t ^ 3 * xv ^ 3 * rv + (128 / 81 : ℝ) * t ^ 3 * xv ^ 3 * rv ^ 3 + (464 / 243 : ℝ) * t ^ 3 * xv ^ 5 * rv + (-40 / 81 : ℝ) * t ^ 3 * xv ^ 5 * rv ^ 3 + (16 / 729 : ℝ) * t ^ 3 * xv ^ 7 * rv ^ 3 + (958 / 27 : ℝ) * t ^ 4 * rv + (-34 / 3 : ℝ) * t ^ 4 * rv ^ 3 + (766 / 81 : ℝ) * t ^ 4 * xv ^ 2 * rv + (-52 / 81 : ℝ) * t ^ 4 * xv ^ 2 * rv ^ 3 + (-824 / 243 : ℝ) * t ^ 4 * xv ^ 4 * rv + (110 / 243 : ℝ) * t ^ 4 * xv ^ 4 * rv ^ 3 + (-8 / 243 : ℝ) * t ^ 4 * xv ^ 6 * rv ^ 3 + (-4 : ℝ) * t ^ 5 * xv * rv + (4 / 27 : ℝ) * t ^ 5 * xv * rv ^ 3 + (92 / 27 : ℝ) * t ^ 5 * xv ^ 3 * rv + (-16 / 81 : ℝ) * t ^ 5 * xv ^ 3 * rv ^ 3 + (4 / 243 : ℝ) * t ^ 5 * xv ^ 5 * rv ^ 3 + (2 / 3 : ℝ) * t ^ 6 * rv + (-2 / 81 : ℝ) * t ^ 6 * rv ^ 3 + (-158 / 81 : ℝ) * t ^ 6 * xv ^ 2 * rv + (8 / 243 : ℝ) * t ^ 6 * xv ^ 2 * rv ^ 3 + (-2 / 729 : ℝ) * t ^ 6 * xv ^ 4 * rv ^ 3 + (16 / 27 : ℝ) * t ^ 7 * xv * rv + (-2 / 27 : ℝ) * t ^ 8 * rv) * hx +
    ((76 / 3 : ℝ) * rv + (686 / 27 : ℝ) * xv ^ 2 * rv + (-196 / 3 : ℝ) * t * xv * rv + (-196 / 9 : ℝ) * t * xv ^ 3 * rv + (1132 / 9 : ℝ) * t ^ 2 * rv + (70 / 3 : ℝ) * t ^ 2 * xv ^ 2 * rv + (344 / 9 : ℝ) * t ^ 3 * xv * rv + (-1288 / 27 : ℝ) * t ^ 3 * xv ^ 3 * rv + (-308 / 9 : ℝ) * t ^ 4 * rv + (98 / 3 : ℝ) * t ^ 4 * xv ^ 2 * rv + (-52 / 3 : ℝ) * t ^ 5 * xv * rv + (44 / 9 : ℝ) * t ^ 5 * xv ^ 3 * rv + (76 / 27 : ℝ) * t ^ 6 * rv + (-22 / 27 : ℝ) * t ^ 6 * xv ^ 2 * rv) * hr

/-- The real cube root `c = k₁^{1/3}`. -/
noncomputable def cr : ℝ := k1 ^ ((1 : ℝ) / 3)

theorem cr_pow : cr ^ 3 = k1 := by
  rw [cr, ← Real.rpow_natCast, ← Real.rpow_mul k1_pos.1.le]; norm_num

theorem cr_pos : 0 < cr := Real.rpow_pos_of_pos k1_pos.1 _

theorem cr_lt_one : cr < 1 := by
  by_contra hc
  have := one_le_pow₀ (n := 3) (not_lt.mp hc)
  rw [cr_pow] at this
  linarith [k1_pos.2]

theorem C_cr_cube : (C cr) ^ 3 = C k1 := by rw [← C_pow, cr_pow]

theorem cubR_coeff3 (l : List Kel) : (cubR l).coeff 3 = 1 := by
  have h := cubR_monic l
  rw [Monic, leadingCoeff, cubR_natDegree] at h
  exact h

theorem cubR_coeff0 (l : List Kel) : (cubR l).coeff 0 = kv (l.getD 0 []) := by
  simp [cubR, coeff_X, coeff_C, coeff_X_pow]

theorem x0_ne_y0 : x0 ≠ y0 := by
  intro e
  have h := congrArg (fun p => p.coeff 0) e
  simp only [x0, y0, cubR_coeff0] at h
  have c : (kI (kx0.getD 0 [])).hi < (kI (ky0.getD 0 [])).lo := by decide +kernel
  have c' : ((kI (kx0.getD 0 [])).hi : ℝ) < (kI (ky0.getD 0 [])).lo := by exact_mod_cast c
  have h1 := (kv_mem (kx0.getD 0 [])).2
  have h2 := (kv_mem (ky0.getD 0 [])).1
  linarith

theorem cubR_ne_neg (l l' : List Kel) : cubR l ≠ -(C cr * cubR l') := by
  intro e
  have h := congrArg (fun p => p.coeff 3) e
  simp only [coeff_neg, coeff_C_mul, cubR_coeff3] at h
  linarith [cr_pos]

theorem cubR_ne_C (l l' : List Kel) : cubR l ≠ C cr * cubR l' := by
  intro e
  have h := congrArg (fun p => p.coeff 3) e
  simp only [coeff_C_mul, cubR_coeff3] at h
  linarith [cr_lt_one]

theorem deg_cubR (l : List Kel) : (cubR l).natDegree ≤ 3 := (cubR_natDegree l).le

theorem deg_C_cubR (l : List Kel) : (C cr * cubR l).natDegree ≤ 3 :=
  (natDegree_C_mul_le _ _).trans (deg_cubR l)

/-! ### Proposition 4 -/

theorem rootDataA : ∃ z, RootData ΔA z ∧ (rhoI centersA).mem (z 0).re ∧
    ∀ k, (boxI centersA k).mem (z (up k)) := by
  obtain ⟨z, hinj, hnear, h0, -, hconj, hfac⟩ := isolateA
  refine ⟨z, ⟨hinj, h0, hconj, ?_, ?_⟩, boxes_of_near centersA z hnear⟩
  · rw [ΔA_deg.2]; exact sub_ne_zero.mpr (ne_of_lt k1_pos.2).symm
  · rw [ΔA_deg.2]; exact hfac

theorem rootDataB : ∃ z, RootData ΔB z ∧ (rhoI centersB).mem (z 0).re ∧
    ∀ k, (boxI centersB k).mem (z (up k)) := by
  obtain ⟨z, hinj, hnear, h0, -, hconj, hfac⟩ := isolateB
  refine ⟨z, ⟨hinj, h0, hconj, ?_, ?_⟩, boxes_of_near centersB z hnear⟩
  · rw [ΔB_deg.2]; exact (by linarith [k1_pos.1] : (0 : ℝ) < 1 + k1).ne'
  · rw [ΔB_deg.2]; exact hfac

theorem survA_card : survA.toFinset.card ≤ 4 := by decide +kernel

theorem survB_card : survB.toFinset.card ≤ 4 := by decide +kernel

/-- **Proposition 4 for `ΔA = x₀³ - k₁x₁³`.** The real solutions of `X³ - Y³ = ΔA` with
`deg X, deg Y ≤ 3` are exactly the two columns `(x₀, c x₁)`, `(y₀, c y₁)` and their images
`(-Y, -X)`. -/
theorem prop4A {X Y : ℝ[X]} (hX : X.natDegree ≤ 3) (hY : Y.natDegree ≤ 3)
    (h : X ^ 3 - Y ^ 3 = ΔA) :
    (X, Y) = (x0, C cr * x1) ∨ (X, Y) = (y0, C cr * y1) ∨ (X, Y) = (-(C cr * x1), -x0) ∨
      (X, Y) = (-(C cr * y1), -y0) := by
  obtain ⟨z, D, hρ, hβ⟩ := rootDataA
  have hc := C_cr_cube
  refine classify D splitA hρ hβ survA_card ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨hX, hY, h⟩
  · refine ⟨deg_cubR _, deg_C_cubR _, ?_⟩
    simp only [ΔA]; linear_combination (-(x1 ^ 3)) * hc
  · refine ⟨deg_cubR _, deg_C_cubR _, ?_⟩
    simp only [ΔA]; linear_combination (-1 : ℝ[X]) * rows_ident - y1 ^ 3 * hc
  · refine ⟨by rw [natDegree_neg]; exact deg_C_cubR _, by rw [natDegree_neg]; exact deg_cubR _, ?_⟩
    simp only [ΔA]; linear_combination (-(x1 ^ 3)) * hc
  · refine ⟨by rw [natDegree_neg]; exact deg_C_cubR _, by rw [natDegree_neg]; exact deg_cubR _, ?_⟩
    simp only [ΔA]; linear_combination (-1 : ℝ[X]) * rows_ident - y1 ^ 3 * hc
  · exact fun e => x0_ne_y0 (congrArg Prod.fst e)
  · exact fun e => cubR_ne_neg _ _ (congrArg Prod.fst e)
  · exact fun e => cubR_ne_neg _ _ (congrArg Prod.fst e)
  · exact fun e => cubR_ne_neg _ _ (congrArg Prod.fst e)
  · exact fun e => cubR_ne_neg _ _ (congrArg Prod.fst e)
  · exact fun e => x0_ne_y0 (neg_inj.mp (congrArg Prod.snd e))

/-- **Proposition 4 for `ΔB = x₀³ + k₁y₁³`.** The real solutions are `(x₀, -c y₁)`, `(y₀, -c x₁)`
and their images `(-Y, -X)`. -/
theorem prop4B {X Y : ℝ[X]} (hX : X.natDegree ≤ 3) (hY : Y.natDegree ≤ 3)
    (h : X ^ 3 - Y ^ 3 = ΔB) :
    (X, Y) = (x0, -(C cr * y1)) ∨ (X, Y) = (y0, -(C cr * x1)) ∨ (X, Y) = (C cr * y1, -x0) ∨
      (X, Y) = (C cr * x1, -y0) := by
  obtain ⟨z, D, hρ, hβ⟩ := rootDataB
  have hc := C_cr_cube
  refine classify D splitB hρ hβ survB_card ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨hX, hY, h⟩
  · refine ⟨deg_cubR _, by rw [natDegree_neg]; exact deg_C_cubR _, ?_⟩
    simp only [ΔB]; linear_combination y1 ^ 3 * hc
  · refine ⟨deg_cubR _, by rw [natDegree_neg]; exact deg_C_cubR _, ?_⟩
    simp only [ΔB]; linear_combination (-1 : ℝ[X]) * rows_ident + x1 ^ 3 * hc
  · refine ⟨deg_C_cubR _, by rw [natDegree_neg]; exact deg_cubR _, ?_⟩
    simp only [ΔB]; linear_combination y1 ^ 3 * hc
  · refine ⟨deg_C_cubR _, by rw [natDegree_neg]; exact deg_cubR _, ?_⟩
    simp only [ΔB]; linear_combination (-1 : ℝ[X]) * rows_ident + x1 ^ 3 * hc
  · exact fun e => x0_ne_y0 (congrArg Prod.fst e)
  · exact fun e => cubR_ne_C _ _ (congrArg Prod.fst e)
  · exact fun e => cubR_ne_C _ _ (congrArg Prod.fst e)
  · exact fun e => cubR_ne_C _ _ (congrArg Prod.fst e)
  · exact fun e => cubR_ne_C _ _ (congrArg Prod.fst e)
  · exact fun e => x0_ne_y0 (neg_inj.mp (congrArg Prod.snd e))

/-- The certificate script's row for a sign choice: `(x, y) ↦ (-y, -x)` when flipped. -/
noncomputable def rowX (f : Bool) (x y : ℝ[X]) : ℝ[X] := if f then -y else x

/-- The certificate script's nonic `Δ = X₀³ - k₁X₁³` for flips `(f₀, f₁)`. -/
noncomputable def deltaF (f0 f1 : Bool) : ℝ[X] := rowX f0 x0 y0 ^ 3 - C k1 * rowX f1 x1 y1 ^ 3

theorem deltaF_eq : deltaF false false = ΔA ∧ deltaF false true = ΔB ∧
    deltaF true false = -ΔB ∧ deltaF true true = -ΔA := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [deltaF, rowX, ΔA, ΔB, if_true, if_false, Bool.false_eq_true] <;>
    first | ring1 | linear_combination rows_ident

/-- **Proposition 4 for `-ΔA`** (flips `(1, 1)`): the solutions of `ΔA`, swapped. -/
theorem prop4A_neg {X Y : ℝ[X]} (hX : X.natDegree ≤ 3) (hY : Y.natDegree ≤ 3)
    (h : X ^ 3 - Y ^ 3 = -ΔA) :
    (Y, X) = (x0, C cr * x1) ∨ (Y, X) = (y0, C cr * y1) ∨ (Y, X) = (-(C cr * x1), -x0) ∨
      (Y, X) = (-(C cr * y1), -y0) :=
  prop4A hY hX (by linear_combination -h)

/-- **Proposition 4 for `-ΔB`** (flips `(1, 0)`): the solutions of `ΔB`, swapped. -/
theorem prop4B_neg {X Y : ℝ[X]} (hX : X.natDegree ≤ 3) (hY : Y.natDegree ≤ 3)
    (h : X ^ 3 - Y ^ 3 = -ΔB) :
    (Y, X) = (x0, -(C cr * y1)) ∨ (Y, X) = (y0, -(C cr * x1)) ∨ (Y, X) = (C cr * y1, -x0) ∨
      (Y, X) = (C cr * x1, -y0) :=
  prop4B hY hX (by linear_combination -h)

end OMA.SemiMagicCubes.TwistedCubicProp4

open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms comb
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms split
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms survivor
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms unique
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms classify
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms rows_ident
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms prop4A
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms prop4B
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms deltaF_eq
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms prop4A_neg
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms prop4B_neg
