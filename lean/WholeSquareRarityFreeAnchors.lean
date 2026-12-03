import Mathlib

/-! Reconstruction and spectral counting for the free anchors of a cube rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityFreeAnchors

open scoped BigOperators

/-- The untested value after selecting the two exact side pairs. -/
def candidate (X B D : ℤ) : ℤ := B^3 + D^3 - X

/-- The three original tests in the free anchor roots become two independent
gap equations and one cube test for the common corner. -/
theorem reconstruction {X Y Z W A B C D E : ℤ} (rectangle : X + W = Y + Z) :
    (B^3 + D^3 - A^3 = X ∧ B^3 + E^3 - A^3 = Y ∧
      C^3 + D^3 - A^3 = Z ∧ C^3 + E^3 - A^3 = W) ↔
      (C^3 - B^3 = Z-X ∧ E^3 - D^3 = Y-X ∧ A^3 = candidate X B D) := by
  unfold candidate
  constructor
  · rintro ⟨x, y, z, _⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨c, e, a⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem gap_polynomial (r t : ℤ) :
    (r+t)^3-r^3 = t*(3*r^2+3*r*t+t^2) := by ring

theorem gap_divisor {r t g : ℤ} (h : (r+t)^3-r^3 = g) : t ∣ g :=
  ⟨3*r^2+3*r*t+t^2, h.symm.trans (gap_polynomial r t)⟩

theorem gap_start_injective {r s t : ℤ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (t0 : 0 < t)
    (h : (r+t)^3-r^3 = (s+t)^3-s^3) : r = s := by
  have fac : 3*t*(r-s)*(r+s+t) = (r+t)^3-r^3-((s+t)^3-s^3) := by ring
  have H : 3*t*(r-s)*(r+s+t) = 0 := by rw [fac, h, sub_self]
  have sum0 : r+s+t ≠ 0 := by omega
  have diff0 : r-s = 0 := by
    rcases mul_eq_zero.mp H with H' | H'
    · rcases mul_eq_zero.mp H' with H'' | H''
      · omega
      · exact H''
    · exact (sum0 H').elim
  omega

/-- Exact error when the outer root is compared with the affine prediction. -/
theorem mixed_deficit {X A B D U : ℤ} (hx : X = U^3) (ha : A^3 = candidate X B D) :
    (B+D-U)^3 - A^3 = 3*(B-U)*(D-U)*(B+D) := by
  rw [ha, candidate, hx]
  ring

theorem deficit_error {B D U n k : ℤ} (hn : n = B+D-U-k) :
    candidate (U^3) B D - n^3 =
      k*(3*(B+D-U)^2-3*(B+D-U)*k+k^2)-3*(B-U)*(D-U)*(B+D) := by
  rw [hn, candidate]
  ring

/-- Integrality of the corner forces a positive mixed spacing. This form
uses the corner of maximal root, so both neighbouring roots exceed U. -/
theorem mixed_spacing {A B D U : ℤ} (a : 0 ≤ A) (u : 0 ≤ U) (b : U < B) (d : U < D)
    (ha : A^3 = candidate (U^3) B D) :
    3*A^2+3*A+1 ≤ 3*(B-U)*(D-U)*(B+D) := by
  let R := B+D-U
  have cap : 0 ≤ R := by dsimp [R]; omega
  have h : R^3-A^3 = 3*(B-U)*(D-U)*(B+D) := mixed_deficit rfl ha
  have prod : 0 < 3*(B-U)*(D-U)*(B+D) := by
    have bd : 0 < B+D := by omega
    exact mul_pos (mul_pos (mul_pos (by decide) (sub_pos.mpr b)) (sub_pos.mpr d)) bd
  have ar : A+1 ≤ R := by
    by_contra! e
    have ep : R ≤ A := by omega
    have q := pow_le_pow_left₀ cap ep 3
    omega
  calc
    3*A^2+3*A+1 = (A+1)^3-A^3 := by ring
    _ ≤ R^3-A^3 := sub_le_sub_right (pow_le_pow_left₀ (by omega : 0 ≤ A+1) ar 3) _
    _ = _ := h

/-- Two horizontal secants with the same value gap give an exact mixed
root difference after clearing the two quadratic denominators. -/
theorem mixed_rectangle_secants {a b c d : ℤ} (h : b^3-a^3 = d^3-c^3) :
    ((b-a)-(d-c))*(a^2+a*b+b^2)*(c^2+c*d+d^2) =
      (b^3-a^3)*((c^2+c*d+d^2)-(a^2+a*b+b^2)) := by
  linear_combination (a^2+a*b+b^2)*h

private def secant (a b : ℤ) : ℤ := a^2+a*b+b^2

private theorem secant_upper {H a b : ℤ} (a0 : 0 ≤ a)
    (ab : a ≤ b) (hb : b ≤ 2*H) : secant a b ≤ 12*H^2 := by
  have b0 := a0.trans ab
  have a2 := ab.trans hb
  have t0 := b0.trans hb
  unfold secant
  nlinarith [mul_le_mul a2 a2 a0 t0, mul_le_mul a2 hb b0 t0,
    mul_le_mul hb hb b0 t0]

private theorem secant_bounds {H a b : ℤ} (H0 : 0 ≤ H) (ha : H ≤ a)
    (ab : a ≤ b) (hb : b ≤ 2*H) :
    3*H^2 ≤ secant a b ∧ secant a b ≤ 12*H^2 := by
  have hB := ha.trans ab
  have a0 := H0.trans ha
  have b0 := H0.trans hB
  constructor
  · unfold secant
    nlinarith [mul_le_mul ha ha H0 a0, mul_le_mul ha hB H0 a0,
      mul_le_mul hB hB H0 b0]
  · exact secant_upper a0 ab hb

private theorem cube_gap_bounds {H a b : ℤ} (H0 : 0 ≤ H) (ha : H ≤ a)
    (ab : a ≤ b) (hb : b ≤ 2*H) :
    3*H^2*(b-a) ≤ b^3-a^3 ∧ b^3-a^3 ≤ 12*H^2*(b-a) := by
  have eq : b^3-a^3 = secant a b*(b-a) := by unfold secant; ring
  rw [eq]
  have bounds := secant_bounds H0 ha ab hb
  exact ⟨mul_le_mul_of_nonneg_right bounds.1 (sub_nonneg.mpr ab),
    mul_le_mul_of_nonneg_right bounds.2 (sub_nonneg.mpr ab)⟩

private theorem cube_gap_upper {H a b : ℤ} (a0 : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 2*H) :
    b^3-a^3 ≤ 12*H^2*(b-a) := by
  have eq : b^3-a^3 = secant a b*(b-a) := by unfold secant; ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (secant_upper a0 ab hb) (sub_nonneg.mpr ab)

/-- Four integral completions of the same rectangle must span a product
of free-root intervals of width at least H/64. -/
theorem four_completions_spacing {H B₀ B₁ D₀ D₁ a b c d : ℤ}
    (H0 : 0 < H)
    (b0 : 0 ≤ B₀) (bb : B₀ < B₁) (b1 : B₁ ≤ 2*H)
    (d0 : 0 ≤ D₀) (dd : D₀ < D₁) (d1 : D₁ ≤ 2*H)
    (ha : H ≤ a) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d) (hd : d ≤ 2*H)
    (hg : b^3-a^3 = B₁^3-B₀^3) (horizontal : b^3-a^3 = d^3-c^3)
    (hv : c^3-a^3 = D₁^3-D₀^3) (vertical : c^3-a^3 = d^3-b^3) :
    H ≤ 64*(B₁-B₀)*(D₁-D₀) := by
  let u := b^3-a^3
  let v := c^3-a^3
  let q := secant a b
  let q' := secant c d
  let δ := (b-a)-(d-c)
  have au := cube_gap_bounds H0.le ha ab.le (bd.le.trans hd)
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) au.1
  have qab := (secant_bounds H0.le ha ab.le (bd.le.trans hd)).1
  have qcd := (secant_bounds H0.le (ha.trans ac.le) cd.le hd).1
  have q0 : 0 ≤ q := le_trans (by positivity : 0 ≤ 3*H^2) qab
  have q'0 : 0 ≤ q' := le_trans (by positivity : 0 ≤ 3*H^2) qcd
  have ident : δ*q*q' = u*(q'-q) := mixed_rectangle_secants horizontal
  have dif : q'-q = (d-b)*(d+b+c)+(c-a)*(b+c+a) := by dsimp [q, q', secant]; ring
  have p1 : 0 < (d-b)*(d+b+c) := by
    exact mul_pos (sub_pos.mpr bd) (by omega)
  have p2 : 0 < (c-a)*(b+c+a) := by
    exact mul_pos (sub_pos.mpr ac) (by omega)
  have rhs : 0 < u*(q'-q) := mul_pos u0 (by rw [dif]; linarith)
  have dlt : 1 ≤ δ := by
    by_contra! h
    have low : δ ≤ 0 := by omega
    have up := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg low q0) q'0
    linarith
  have vlo : 3*H^2*(c-a) ≤ v := (cube_gap_bounds H0.le ha ac.le (cd.le.trans hd)).1
  have vlo' : 3*H^2*(d-b) ≤ v := by
    rw [show v = d^3-b^3 from vertical]
    exact (cube_gap_bounds H0.le (ha.trans ab.le) bd.le hd).1
  have cap : H*(q'-q) ≤ 4*v := by
    rw [dif]
    have up := add_le_add
      (mul_le_mul_of_nonneg_left (by omega : d+b+c ≤ 6*H) (sub_nonneg.mpr bd.le))
      (mul_le_mul_of_nonneg_left (by omega : b+c+a ≤ 6*H) (sub_nonneg.mpr ac.le))
    calc
      _ ≤ H*((d-b)*(6*H)+(c-a)*(6*H)) := mul_le_mul_of_nonneg_left up H0.le
      _ = 2*(3*H^2*(d-b))+2*(3*H^2*(c-a)) := by ring
      _ ≤ _ := by linarith
  have uup : u ≤ 12*H^2*(B₁-B₀) := by
    dsimp [u]
    rw [hg]
    exact cube_gap_upper b0 bb.le b1
  have vup : v ≤ 12*H^2*(D₁-D₀) := by
    dsimp [v]
    rw [hv]
    exact cube_gap_upper d0 dd.le d1
  have v0 : 0 ≤ v := le_trans (by positivity : 0 ≤ 3*H^2*(c-a)) vlo
  have qlow : 9*H^4 ≤ δ*q*q' := by
    calc
      _ = (3*H^2)*(3*H^2) := by ring
      _ ≤ q*q' := mul_le_mul qab qcd (by positivity) q0
      _ ≤ δ*q*q' := by
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dlt q0) q'0
  have total : 9*H^5 ≤ 576*H^4*(B₁-B₀)*(D₁-D₀) := by
    calc
      _ = H*(9*H^4) := by ring
      _ ≤ H*(δ*q*q') := mul_le_mul_of_nonneg_left qlow H0.le
      _ = u*(H*(q'-q)) := by rw [ident]; ring
      _ ≤ u*(4*v) := mul_le_mul_of_nonneg_left cap u0.le
      _ = 4*(u*v) := by ring
      _ ≤ 4*((12*H^2*(B₁-B₀))*(12*H^2*(D₁-D₀))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul uup vup v0 (u0.le.trans uup))
          (by norm_num)
      _ = _ := by ring
  by_contra! h
  have opp := mul_lt_mul_of_pos_left h (by positivity : 0 < 9*H^4)
  nlinarith

theorem value_to_root_error {H x n : ℝ} (h : 0 ≤ H) (hx : H ≤ x) (hn : H ≤ n) :
    3*H^2*|x-n| ≤ |x^3-n^3| := by
  have f : x^3-n^3 = (x-n)*(x^2+x*n+n^2) := by ring
  have x0 := h.trans hx
  have n0 := h.trans hn
  have xx := mul_le_mul hx hx h x0
  have nn := mul_le_mul hn hn h n0
  have xn := mul_le_mul hx hn h x0
  have bound : 3*H^2 ≤ x^2+x*n+n^2 := by nlinarith
  have pos : 0 ≤ x^2+x*n+n^2 := by positivity
  rw [f, abs_mul, abs_of_nonneg pos, mul_comm (3*H^2)]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)

/-- The mixed difference stays strictly between consecutive integers
after rounding if each of the four errors spends at most t. -/
theorem rounded_rectangle_excluded {a b c d t : ℝ} {A B C D : ℤ}
    (ha : |a-A| ≤ t) (hb : |b-B| ≤ t) (hc : |c-C| ≤ t) (hd : |d-D| ≤ t)
    (lo : 4*t < (b-a)-(d-c)) (hi : (b-a)-(d-c) < 1-4*t) : False := by
  rw [abs_le] at ha hb hc hd
  have hl : (0 : ℝ) < (((B-A)-(D-C) : ℤ) : ℝ) := by
    push_cast
    linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]
  have hu : (((B-A)-(D-C) : ℤ) : ℝ) < 1 := by
    push_cast
    linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]
  have low : (0 : ℤ) < (B-A)-(D-C) := by exact_mod_cast hl
  have high : (B-A)-(D-C) < (1 : ℤ) := by exact_mod_cast hu
  omega

/-- The unnormalised Fejér kernel, with argument in radians. -/
noncomputable def kernel (K : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range K, Real.cos ((j : ℝ)*t))^2 +
    (∑ j ∈ Finset.range K, Real.sin ((j : ℝ)*t))^2

theorem kernel_nonneg (K : ℕ) (t : ℝ) : 0 ≤ kernel K t := by
  unfold kernel
  positivity

theorem kernel_integer (K : ℕ) (n : ℤ) : (K : ℝ)^2 ≤ kernel K (n*(2*Real.pi)) := by
  have c (j : ℕ) : Real.cos ((j : ℝ)*(n*(2*Real.pi))) = 1 := by
    have eq : (j : ℝ)*(n*(2*Real.pi)) = (↑((j : ℤ)*n) : ℝ)*(2*Real.pi) := by
      push_cast
      ring
    rw [eq]
    exact Real.cos_int_mul_two_pi ((j : ℤ)*n)
  unfold kernel
  simp only [c, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem kernel_expand (K : ℕ) (t : ℝ) :
    kernel K t =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        Real.cos ((i : ℝ)*t-(j : ℝ)*t) := by
  rw [kernel, pow_two, pow_two, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.cos_sub]

noncomputable def offDiagonal (K : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
    if i=j then 0 else Real.cos ((i : ℝ)*t-(j : ℝ)*t)

theorem kernel_diagonal (K : ℕ) (t : ℝ) :
    kernel K t = (K : ℝ) + offDiagonal K t := by
  rw [kernel_expand]
  have split (i : ℕ) (hi : i ∈ Finset.range K) :
      ∑ j ∈ Finset.range K, Real.cos ((i : ℝ)*t-(j : ℝ)*t) =
        1 + ∑ j ∈ Finset.range K, if i=j then 0 else Real.cos ((i : ℝ)*t-(j : ℝ)*t) := by
    calc
      _ = ∑ j ∈ Finset.range K,
          ((if i=j then 1 else 0) +
            (if i=j then 0 else Real.cos ((i : ℝ)*t-(j : ℝ)*t))) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases H : i=j
        · subst j
          simp
        · simp [H]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]
  calc
    _ = ∑ i ∈ Finset.range K,
          (1 + ∑ j ∈ Finset.range K, if i=j then 0 else Real.cos ((i : ℝ)*t-(j : ℝ)*t)) :=
      Finset.sum_congr rfl split
    _ = _ := by simp [offDiagonal, Finset.sum_add_distrib]

theorem kernel_close_angle (K : ℕ) {t : ℝ}
    (near : ∀ j ∈ Finset.range K, |(j : ℝ)*t| ≤ Real.pi/3) :
    (K : ℝ)^2/4 ≤ kernel K t := by
  have each (j : ℕ) (hj : j ∈ Finset.range K) : 1/2 ≤ Real.cos ((j : ℝ)*t) := by
    have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((j : ℝ)*t))
      (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) (near j hj)
    rw [Real.cos_pi_div_three] at cmp
    by_cases jp : 0 ≤ (j : ℝ)*t
    · simpa only [abs_of_nonneg jp] using cmp
    · simpa only [abs_of_neg (lt_of_not_ge jp), Real.cos_neg] using cmp
  have sc := Finset.sum_le_sum each
  have sc' : (K : ℝ)/2 ≤ ∑ j ∈ Finset.range K, Real.cos ((j : ℝ)*t) := by
    simpa [div_eq_mul_inv] using sc
  have mono := pow_le_pow_left₀ (by positivity : 0 ≤ (K : ℝ)/2) sc' 2
  unfold kernel
  nlinarith [sq_nonneg (∑ j ∈ Finset.range K, Real.sin ((j : ℝ)*t))]

/-- The off-diagonal estimate also transfers to any subset whose individual
kernel scores admit a common lower bound. -/
theorem count_transfer {ι : Type*} (S G : Finset ι) (sub : G ⊆ S) (K : ℕ) (angle : ι → ℝ)
    {credit : ℝ} (low : ∀ i ∈ G, credit ≤ kernel K (angle i)) :
    (G.card : ℝ)*credit ≤ (S.card : ℝ)*K + max 0 (∑ i ∈ S, offDiagonal K (angle i)) := by
  classical
  calc
    _ = ∑ _ ∈ G, credit := by simp
    _ ≤ ∑ i ∈ G, kernel K (angle i) := Finset.sum_le_sum low
    _ ≤ ∑ i ∈ S, kernel K (angle i) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => kernel_nonneg K (angle i)
    _ = (S.card : ℝ)*K + ∑ i ∈ S, offDiagonal K (angle i) := by
      simp [kernel_diagonal, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      exact le_max_right _ _

theorem count_exact {ι : Type*} (S G : Finset ι) (sub : G ⊆ S) (K : ℕ) (angle : ι → ℝ)
    (exactPhase : ∀ i ∈ G, ∃ n : ℤ, angle i = n*(2*Real.pi)) :
    (G.card : ℝ)*(K : ℝ)^2 ≤
      (S.card : ℝ)*K + max 0 (∑ i ∈ S, offDiagonal K (angle i)) := by
  apply count_transfer S G sub K angle
  intro i hi
  obtain ⟨n, e⟩ := exactPhase i hi
  rw [e]
  exact kernel_integer K n

theorem cutoff {ι : Type*} (S G : Finset ι) (sub : G ⊆ S) (K : ℕ) (angle : ι → ℝ)
    (exactPhase : ∀ i ∈ G, ∃ n : ℤ, angle i = n*(2*Real.pi))
    (small : (S.card : ℝ)*K + max 0 (∑ i ∈ S, offDiagonal K (angle i)) < (K : ℝ)^2) :
    G = ∅ := by
  by_contra H
  have card : 1 ≤ (G.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr H))
  have ge := mul_le_mul_of_nonneg_right card (sq_nonneg (K : ℝ))
  have le := count_exact S G sub K angle exactPhase
  linarith

#print axioms reconstruction
#print axioms gap_polynomial
#print axioms gap_divisor
#print axioms gap_start_injective
#print axioms mixed_deficit
#print axioms deficit_error
#print axioms mixed_spacing
#print axioms mixed_rectangle_secants
#print axioms four_completions_spacing
#print axioms value_to_root_error
#print axioms rounded_rectangle_excluded
#print axioms kernel_integer
#print axioms kernel_expand
#print axioms kernel_diagonal
#print axioms kernel_close_angle
#print axioms count_transfer
#print axioms count_exact
#print axioms cutoff

end OMA.SemiMagicCubes.WholeSquareRarityFreeAnchors
