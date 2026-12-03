import Mathlib

/-! Spectral accounting for integer dilations of the missing-corner phase. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityDilation

open scoped BigOperators

theorem dilation_value (k x : ℝ) : (k*x)^3 = k^3*x^3 := by ring

/-- Distinct positive noncube dilation phases cannot coincide modulo one
unless their scaled cube values agree. -/
theorem shifted_cube_rational {m n d : ℚ} {x y : ℝ}
    (hx : x^3 = m) (hy : y^3 = n) (gap : x = y+d) (d0 : d ≠ 0) :
    ∃ r : ℚ, y = r := by
  let c : ℚ := (m-n-d^3)/(3*d)
  have dn : (d : ℝ) ≠ 0 := by exact_mod_cast d0
  have e : y^2 + d*y = (c : ℝ) := by
    have hc : (c : ℝ) = ((m : ℝ)-n-(d : ℝ)^3)/(3*d) := by
      dsimp [c]
      push_cast
      rfl
    rw [hc, eq_div_iff (by positivity : 3*(d : ℝ) ≠ 0)]
    rw [gap] at hx
    linear_combination hx-hy
  have eq : ((c : ℝ)+(d : ℝ)^2)*y = (n : ℝ)+d*c := by
    linear_combination hy+(d-y)*e
  have nc : (c : ℝ)+(d : ℝ)^2 ≠ 0 := by
    intro h
    have hp : 0 < (d : ℝ)^2 := sq_pos_of_ne_zero dn
    nlinarith [sq_nonneg (2*y+d)]
  refine ⟨(n+d*c)/(c+d^2), ?_⟩
  push_cast
  rw [eq_div_iff nc, mul_comm]
  exact eq

theorem nonrational_phase_collision {m n : ℚ} {x y : ℝ} {a : ℤ}
    (hx : x^3 = m) (hy : y^3 = n) (gap : x = y+a)
    (irr : ¬ ∃ r : ℚ, y = r) : x = y := by
  by_cases az : a = 0
  · simpa [az] using gap
  · have g : x = y+(↑(a : ℚ) : ℝ) := by exact_mod_cast gap
    have h : (a : ℚ) ≠ 0 := by exact_mod_cast az
    exact (irr (shifted_cube_rational hx hy g h)).elim

/-- Reduced positive subscripts describe all equal product frequencies. -/
theorem product_collision_param {j k j' k' : ℕ} (hj0 : 0 < j) (hk0 : 0 < k)
    (hj'0 : 0 < j') (h : j*k = j'*k') :
    ∃ r s u v : ℕ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      j = r*u ∧ j' = r*v ∧ k = s*v ∧ k' = s*u := by
  let r := j.gcd j'
  have r0 : 0 < r := Nat.gcd_pos_of_pos_left j' hj0
  let u := j/r
  let v := j'/r
  have hj : j = r*u := by
    dsimp [u, r]
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left j j')]
  have hj' : j' = r*v := by
    dsimp [v, r]
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right j j')]
  have u0 : 0 < u := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at hj
    exact (Nat.ne_of_gt hj0) hj
  have v0 : 0 < v := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at hj'
    exact (Nat.ne_of_gt hj'0) hj'
  have co : u.Coprime v := Nat.coprime_div_gcd_div_gcd r0
  have can : u*k = v*k' := by
    rw [hj, hj', Nat.mul_assoc, Nat.mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left r0 h
  have dvk : v ∣ k :=
    co.symm.dvd_of_dvd_mul_left (show v ∣ u*k from ⟨k', can⟩)
  obtain ⟨s, hs⟩ := dvk
  have s0 : 0 < s := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at hs
    exact (Nat.ne_of_gt hk0) hs
  refine ⟨r,s,u,v,r0,s0,u0,v0,co,hj,hj',by simpa [Nat.mul_comm] using hs,?_⟩
  apply Nat.eq_of_mul_eq_mul_left v0
  rw [← can, hs]
  ac_rfl

theorem prime_zero_residue {q p : ℕ} (pPrime : p.Prime) (q2 : 2 ≤ q) (div : q ∣ p) :
    q = p :=
  (Nat.dvd_prime_two_le pPrime q2).mp div

theorem prime_product_injective {J j j' p p' : ℕ}
    (j'0 : 0 < j') (j'cap : j' ≤ J) (pLarge : J < p)
    (pPrime : p.Prime) (p'Prime : p'.Prime) (h : j*p = j'*p') :
    j = j' ∧ p = p' := by
  have dv : p ∣ j'*p' := ⟨j, by rw [← h, Nat.mul_comm]⟩
  have pd : p ∣ p' := by
    rcases pPrime.dvd_mul.mp dv with small | large
    · have impossible := (Nat.le_of_dvd j'0 small).trans j'cap
      exact (not_le_of_gt pLarge impossible).elim
    · exact large
  have eq := (Nat.prime_dvd_prime_iff_eq pPrime p'Prime).mp pd
  subst p'
  exact ⟨Nat.eq_of_mul_eq_mul_left pPrime.pos (by simpa [Nat.mul_comm] using h), rfl⟩

/-- Score of a labelled list of frequencies, with argument in radians. -/
noncomputable def coherent {ι : Type*} (F : Finset ι) (freq : ι → ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ F, Real.cos ((freq i : ℝ)*t))^2 +
    (∑ i ∈ F, Real.sin ((freq i : ℝ)*t))^2

theorem coherent_expand {ι : Type*} (F : Finset ι) (freq : ι → ℕ) (t : ℝ) :
    coherent F freq t =
      ∑ i ∈ F, ∑ j ∈ F,
        Real.cos ((freq i : ℝ)*t-(freq j : ℝ)*t) := by
  rw [coherent, pow_two, pow_two, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.cos_sub]

noncomputable def collisions {ι : Type*} (F : Finset ι) (freq : ι → ℕ) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ F, if freq i=freq j then 1 else 0

theorem diagonal_of_injective {ι : Type*} (F : Finset ι) (freq : ι → ℕ)
    (inj : Set.InjOn freq ↑F) : collisions F freq = (F.card : ℝ) := by
  classical
  have line (i : ι) (hi : i ∈ F) :
      (∑ j ∈ F, if freq i=freq j then (1:ℝ) else 0) = 1 := by
    calc
      _ = ∑ j ∈ F, if i=j then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases ij : i = j
        · subst j
          simp
        · have ne : freq i ≠ freq j := fun h => ij (inj hi hj h)
          simp [ij, ne]
      _ = _ := by simp [hi]
  calc
    collisions F freq = ∑ _ ∈ F, (1 : ℝ) := Finset.sum_congr rfl line
    _ = _ := by simp

noncomputable def offDiagonal {ι : Type*} (F : Finset ι) (freq : ι → ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ F, if freq i=freq j then 0
    else Real.cos ((freq i : ℝ)*t-(freq j : ℝ)*t)

theorem coherent_diagonal {ι : Type*} (F : Finset ι) (freq : ι → ℕ) (t : ℝ) :
    coherent F freq t = collisions F freq + offDiagonal F freq t := by
  rw [coherent_expand, collisions, offDiagonal, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : freq i = freq j <;> simp [h]

theorem coherent_integer {ι : Type*} (F : Finset ι) (freq : ι → ℕ) (n : ℤ) :
    (F.card : ℝ)^2 ≤ coherent F freq (n*(2*Real.pi)) := by
  have c (i : ι) : Real.cos ((freq i : ℝ)*(n*(2*Real.pi))) = 1 := by
    have eq : (freq i : ℝ)*(n*(2*Real.pi)) = (↑((freq i : ℤ)*n) : ℝ)*(2*Real.pi) := by
      push_cast
      ring
    rw [eq]
    exact Real.cos_int_mul_two_pi ((freq i : ℤ)*n)
  unfold coherent
  simp only [c, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem coherent_count {ι σ : Type*} (F : Finset ι) (freq : ι → ℕ)
    (S G : Finset σ) (sub : G ⊆ S) (angle : σ → ℝ)
    (hit : ∀ s ∈ G, ∃ n : ℤ, angle s = n*(2*Real.pi)) :
    (G.card : ℝ)*(F.card : ℝ)^2 ≤
      (S.card : ℝ)*collisions F freq + max 0 (∑ s ∈ S, offDiagonal F freq (angle s)) := by
  classical
  calc
    _ = ∑ _ ∈ G, (F.card : ℝ)^2 := by simp
    _ ≤ ∑ s ∈ G, coherent F freq (angle s) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨n, e⟩ := hit s hs
      rw [e]
      exact coherent_integer F freq n
    _ ≤ ∑ s ∈ S, coherent F freq (angle s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro s _ _
      unfold coherent
      positivity
    _ = (S.card : ℝ)*collisions F freq + ∑ s ∈ S, offDiagonal F freq (angle s) := by
      simp [coherent_diagonal, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      exact le_max_right _ _

/-- Averaging normalized row scores does not change the normalized diagonal. -/
theorem normalized_row_diagonal {J L : ℝ} (j0 : J ≠ 0) (l0 : L ≠ 0) :
    (L*J)/(L*J^2) = 1/J := by field_simp

theorem rational_error_factor {x q p m : ℝ} (hx : x^3 = m) :
    q^3*m-p^3 = (q*x-p)*((q*x)^2+q*x*p+p^2) := by
  rw [← hx]
  ring

/-- The Dirichlet tolerance can be checked on the integer value by
clearing the denominator and cubing both endpoints. -/
theorem approximant_integer_tests {p q J x m : ℝ} (hx : x^3 = m)
    (lo : 0 ≤ 2*J*p-1) (x0 : 0 ≤ (2*J*q)*x) :
    |(2*J*q)*x-2*J*p| ≤ 1 ↔
      ((2*J*p-1)^3 ≤ (2*J*q)^3*m ∧ (2*J*q)^3*m ≤ (2*J*p+1)^3) := by
  have eq : ((2*J*q)*x)^3 = (2*J*q)^3*m := by rw [← hx]; ring
  rw [← eq, abs_le]
  constructor
  · intro h
    exact ⟨pow_le_pow_left₀ lo (by linarith [h.1]) 3,
      pow_le_pow_left₀ x0 (by linarith [h.2]) 3⟩
  · intro h
    constructor
    · by_contra! h'
      have lower : (2*J*q)*x < 2*J*p-1 := by linarith
      have lt := pow_lt_pow_left₀ lower x0 (by decide : (3:ℕ) ≠ 0)
      exact (not_lt_of_ge h.1) lt
    · by_contra! h'
      have upper : 2*J*p+1 < (2*J*q)*x := by linarith
      have lt := pow_lt_pow_left₀ upper (by linarith : 0 ≤ 2*J*p+1)
        (by decide : (3:ℕ) ≠ 0)
      exact (not_lt_of_ge h.2) lt

/-- Integer values far from cubes can still approximate a half-integer phase
at the inverse-square scale in the root. -/
theorem half_integer_rounding {n : ℤ} (h : 1 ≤ n) :
    let m := (2*n+1)^3/8
    n^3 < m ∧ m < (n+1)^3 ∧ 0 ≤ (2*n+1)^3-8*m ∧ (2*n+1)^3-8*m ≤ 7 := by
  let m := (2*n+1)^3/8
  change n^3 < m ∧ m < (n+1)^3 ∧ 0 ≤ (2*n+1)^3-8*m ∧ (2*n+1)^3-8*m ≤ 7
  have b : 0 ≤ (2*n+1)^3-8*m ∧ (2*n+1)^3-8*m ≤ 7 := by dsimp [m]; omega
  have lo : 8*(n^3+1) ≤ (2*n+1)^3-7 := by nlinarith [sq_nonneg (n-1)]
  have hi := pow_lt_pow_left₀ (by omega : 2*n+1 < 2*(n+1)) (by omega : 0 ≤ 2*n+1)
    (by decide : (3:ℕ) ≠ 0)
  have hhi : (2*n+1)^3 < 8*(n+1)^3 := by nlinarith
  exact ⟨by omega, by omega, b⟩

/-- A pointwise arc majorant plus a uniform error gives a finite upper
bound for exact hits. Scores here are already normalized. -/
theorem arc_transfer {σ : Type*} (S G : Finset σ) (sub : G ⊆ S)
    (score weight : σ → ℝ) (err : ℝ) (pos : ∀ s ∈ S, 0 ≤ score s)
    (hits : ∀ s ∈ G, 1 ≤ score s) (arc : ∀ s ∈ S, score s ≤ (weight s+err)^2) :
    (G.card : ℝ) ≤ (∑ s ∈ S, (weight s)^2) +
      2*err*(∑ s ∈ S, weight s)+(S.card : ℝ)*err^2 := by
  calc
    _ = ∑ _ ∈ G, (1:ℝ) := by simp
    _ ≤ ∑ s ∈ G, score s := Finset.sum_le_sum hits
    _ ≤ ∑ s ∈ S, score s := Finset.sum_le_sum_of_subset_of_nonneg sub fun s hs _ => pos s hs
    _ ≤ ∑ s ∈ S, (weight s+err)^2 := Finset.sum_le_sum arc
    _ = ∑ s ∈ S, ((weight s)^2+2*err*weight s+err^2) := by
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]

private theorem parity_row (J k : ℕ) :
    ∑ j ∈ Finset.range (2*J), (-1:ℝ)^((j+1)*(k+1)) =
      (J:ℝ)*(1+(-1:ℝ)^(k+1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2*(J+1)=2*J+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have even : (-1:ℝ)^((2*J+1+1)*(k+1)) = 1 := by
      rw [show (2*J+1+1)*(k+1) = 2*((J+1)*(k+1)) by ring, pow_mul]
      norm_num
    have odd : (-1:ℝ)^((2*J+1)*(k+1)) = (-1:ℝ)^(k+1) := by
      rw [show (2*J+1)*(k+1) = 2*(J*(k+1))+(k+1) by ring, pow_add, pow_mul]
      norm_num
    rw [even, odd]
    push_cast
    ring

/-- Even rectangles of product frequencies have one-half coherent amplitude
at a half-integer phase. -/
theorem half_integer_amplitude (J L : ℕ) :
    (∑ k ∈ Finset.range (2*L), ∑ j ∈ Finset.range (2*J),
      Real.cos (((j+1)*(k+1) : ℕ)*Real.pi)) = 2*(J:ℝ)*L := by
  simp_rw [Real.cos_nat_mul_pi, parity_row, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have z : (∑ k ∈ Finset.range (2*L), (-1:ℝ)^(k+1)) = 0 := by
    simpa using parity_row L 0
  rw [z]
  simp
  ring

#print axioms dilation_value
#print axioms shifted_cube_rational
#print axioms nonrational_phase_collision
#print axioms product_collision_param
#print axioms prime_zero_residue
#print axioms prime_product_injective
#print axioms diagonal_of_injective
#print axioms coherent_expand
#print axioms coherent_diagonal
#print axioms coherent_integer
#print axioms coherent_count
#print axioms normalized_row_diagonal
#print axioms rational_error_factor
#print axioms approximant_integer_tests
#print axioms half_integer_rounding
#print axioms arc_transfer
#print axioms half_integer_amplitude

end OMA.SemiMagicCubes.WholeSquareRarityDilation
