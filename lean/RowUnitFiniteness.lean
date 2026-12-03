import PrimitiveRootGrid
import RowUnitEquation

/-! Finitely many primitive sorted integer grids when every prime `p ≡ 1 (mod 3)` dividing
the three horizontal cube gaps lies in a fixed finite set `S`. Nothing bounds the gaps, the
inert primes or the vertical gaps.

Each row `a<b<c` gives the three ratios `R(x,y)=(x−ζy)/(x−ζ²y)` of `RowUnitEquation`. They are
units of `ℤ[ζ][1/M]` with `M = 3·∏S`, they satisfy the nondegenerate six-term relation of
`RowUnitEquation.nondegenerate`, and they determine the row up to scaling. The common horizontal
gap fixes the ratios of the three row scalars, and primitivity fixes the last scalar.

The only input not proved here is the `S`-unit equation theorem, stated as the hypothesis
`SUnitEquationFinite`. -/

namespace OMA.SemiMagicCubes.RowUnitFiniteness

open ResearchClaims PrimitiveRoots RowUnitEquation

instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + -1 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (2 * r + 1)]⟩

/-- The cube root of unity `ω` of `E = ℚ(ζ)`. -/
def ζ : E := ⟨0, 1⟩

theorem ζ_sq : ζ ^ 2 + ζ + 1 = 0 := by
  rw [sq]; ext <;> simp [ζ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem ζ_ne : ζ ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [ζ] at this

/- ### `S`-units of `ℚ(ζ)` -/

/-- Membership in `ℤ[ζ]`, the ring of integers of `ℚ(ζ)`. -/
def EisInt (z : E) : Prop := ∃ m n : ℤ, z.re = m ∧ z.im = n

theorem EisInt.mul {z w : E} (hz : EisInt z) (hw : EisInt w) : EisInt (z * w) := by
  obtain ⟨m, n, hm, hn⟩ := hz
  obtain ⟨m', n', hm', hn'⟩ := hw
  refine ⟨m * m' - n * n', m * n' + n * m' - n * n', ?_, ?_⟩ <;>
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hm, hn, hm', hn'] <;>
    push_cast <;> ring

/-- Units of `ℤ[ζ][1/M]`. For `M ≥ 1` these lie in the `S`-unit group of `ℚ(ζ)` for the set `S`
of the infinite place and the primes dividing `M`. -/
def SUnit (M : ℕ) (z : E) : Prop :=
  z ≠ 0 ∧ ∃ k : ℕ, EisInt ((M : E) ^ k * z) ∧ EisInt ((M : E) ^ k * z⁻¹)

theorem SUnit.mul {M : ℕ} {z w : E} (hz : SUnit M z) (hw : SUnit M w) : SUnit M (z * w) := by
  obtain ⟨z0, k, a, b⟩ := hz
  obtain ⟨w0, l, c, d⟩ := hw
  refine ⟨mul_ne_zero z0 w0, k + l, ?_, ?_⟩
  · convert a.mul c using 1; ring
  · convert b.mul d using 1; rw [mul_inv]; ring

/-- **Cited input, not proved in Lean.** The `S`-unit equation theorem over `ℚ(ζ)` with five
unknowns: for `M ≥ 1` and nonzero coefficients, `a₁x₁+⋯+a₅x₅ = 1` has finitely many solutions
in units of `ℤ[ζ][1/M]` with no vanishing nonempty subsum. This is the case `n = 5` of Evertse,
Compositio Math. 53 (1984) 225–244, and van der Poorten–Schlickewei (1982), and it follows from
Evertse–Schlickewei–Schmidt, Ann. of Math. 155 (2002), Theorem 1.1. See
`RowUnitFiniteness.md` for the exact citation and the count. -/
def SUnitEquationFinite : Prop :=
  ∀ M : ℕ, 0 < M → ∀ a : Fin 5 → E, (∀ i, a i ≠ 0) →
    {x : Fin 5 → E | (∀ i, SUnit M (x i)) ∧ ∑ i, a i * x i = 1 ∧
      ∀ I : Finset (Fin 5), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0}.Finite

/- ### Prime support of a primitive norm -/

/-- A prime dividing `x²+xy+y²` with `x,y` coprime is `3` or `1 (mod 3)`. -/
theorem norm_prime {x y : ℤ} (hxy : IsCoprime x y) {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2) : p = 3 ∨ p % 3 = 1 := by
  have := Fact.mk hp
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hy : (y : ZMod p) ≠ 0 := by
    intro h0
    have py : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0
    have px2 : (p : ℤ) ∣ x ^ 2 := by
      have e : x ^ 2 = (x ^ 2 + x * y + y ^ 2) - y * (x + y) := by ring
      rw [e]; exact dvd_sub hd (dvd_mul_of_dvd_left py _)
    have px := hpz.dvd_of_dvd_pow px2
    have hu := hxy.isUnit_of_dvd' px py
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
    exact hp.one_lt.ne' hu
  have hz : (x : ZMod p) ^ 2 + x * y + y ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at this; exact this
  set t : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹ with ht_def
  have ht : t ^ 2 + t + 1 = 0 := by
    have : t ^ 2 + t + 1 = ((x : ZMod p) ^ 2 + x * y + y ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by
      rw [ht_def]; field_simp
    rw [this, hz, zero_mul]
  have t3 : t ^ 3 = 1 := by linear_combination (t - 1) * ht
  by_cases t1 : t = 1
  · left
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by rw [t1] at ht; push_cast; linear_combination ht
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
  · right
    have t0 : t ≠ 0 := by rintro h; rw [h] at t3; simp at t3
    let u : (ZMod p)ˣ := Units.mk0 t t0
    have u3 : u ^ 3 = 1 := Units.ext (by simp [u, t3])
    have u1 : u ≠ 1 := fun h => t1 (by simpa [u] using congrArg Units.val h)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have ord : orderOf u = 3 := orderOf_eq_prime u3 u1
    have dvd : 3 ∣ p - 1 := by
      rw [← ZMod.card_units p, ← ord]; exact orderOf_dvd_card
    have := hp.two_le
    omega

/-- If every prime factor of `n ≠ 0` divides `m ≠ 0`, then `n ∣ mⁿ`. -/
theorem dvd_pow_self_of_primes {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : n ∣ m ^ n := by
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ hm), Finsupp.le_def]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpn : p ∣ n
    · have h1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm (h p hp hpn)
      have h2 := Nat.factorization_lt p hn
      nlinarith
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

/-- `3` times the product of the primes in `S`. -/
def modulus (S : Finset ℕ) : ℕ := 3 * ∏ p ∈ S.filter Nat.Prime, p

theorem modulus_pos (S : Finset ℕ) : 0 < modulus S :=
  Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)

theorem dvd_modulus {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : p = 3 ∨ p ∈ S) :
    p ∣ modulus S := by
  rcases h with rfl | h
  · exact dvd_mul_right 3 _
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨h, hp⟩)) 3

/- ### The row ratios are `S`-units -/

theorem den_ne {x y : ℚ} (hy : y ≠ 0) : ((x : E) + (y : E) + (y : E) * ζ) ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [ζ] at this
  exact hy this

theorem num_ne {x y : ℚ} (hy : y ≠ 0) : ((x : E) - (y : E) * ζ) ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [ζ] at this
  exact hy this

/-- With `Mᵏ = N q` for the primitive norm `N = x²+xy+y²`, the scaled ratio and its inverse are
`q(x−ζy)²` and `q(x−ζ²y)²`. -/
theorem eisInt_of_norm_dvd {x y g q : ℤ} (hy : y ≠ 0) (hg : g ≠ 0) {M k : ℕ}
    (hq : (M : ℤ) ^ k = (x ^ 2 + x * y + y ^ 2) * q) :
    EisInt ((M : E) ^ k * phase ζ ((x * g : ℤ) : ℚ) ((y * g : ℤ) : ℚ)) ∧
    EisInt ((M : E) ^ k * (phase ζ ((x * g : ℤ) : ℚ) ((y * g : ℤ) : ℚ))⁻¹) := by
  set X : ℚ := ((x * g : ℤ) : ℚ) with hX
  set Y : ℚ := ((y * g : ℤ) : ℚ) with hY
  have hyg : Y ≠ 0 := by rw [hY]; exact_mod_cast mul_ne_zero hy hg
  have hM : (M : E) ^ k = ⟨(((x ^ 2 + x * y + y ^ 2) * q : ℤ) : ℚ), 0⟩ := by
    rw [← Nat.cast_pow]
    ext
    · rw [QuadraticAlgebra.re_natCast]
      show _ = (((x ^ 2 + x * y + y ^ 2) * q : ℤ) : ℚ)
      exact_mod_cast hq
    · rw [QuadraticAlgebra.im_natCast]
  unfold phase
  constructor
  · have e : (M : E) ^ k * (((X : E) - (Y : E) * ζ) / ((X : E) + (Y : E) + (Y : E) * ζ)) =
        ⟨((q * (x ^ 2 - y ^ 2) : ℤ) : ℚ), ((q * (-2 * x * y - y ^ 2) : ℤ) : ℚ)⟩ := by
      rw [mul_div_assoc', div_eq_iff (den_ne hyg), hM]
      ext <;> simp [ζ, hX, hY] <;> ring
    rw [e]; exact ⟨_, _, rfl, rfl⟩
  · have e : (M : E) ^ k * (((X : E) - (Y : E) * ζ) / ((X : E) + (Y : E) + (Y : E) * ζ))⁻¹ =
        ⟨((q * (x ^ 2 + 2 * x * y) : ℤ) : ℚ), ((q * (2 * x * y + y ^ 2) : ℤ) : ℚ)⟩ := by
      rw [inv_div, mul_div_assoc', div_eq_iff (num_ne hyg), hM]
      ext <;> simp [ζ, hX, hY] <;> ring
    rw [e]; exact ⟨_, _, rfl, rfl⟩

/-- The ratio `R(x,y)` is a unit of `ℤ[ζ][1/M]`, `M = 3·∏S`, as soon as every prime `p ≡ 1 (mod 3)`
dividing `y³−x³` lies in `S`. Common factors of `x,y` and all inert primes drop out. -/
theorem phase_sUnit (S : Finset ℕ) {x y : ℤ} (hy : y ≠ 0)
    (hS : ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ y ^ 3 - x ^ 3 → p ∈ S) :
    SUnit (modulus S) (phase ζ x y) := by
  obtain ⟨g, x', y', g0, cop, rfl, rfl⟩ := Int.exists_gcd_one' (m := x) (n := y)
    (Int.gcd_pos_iff.mpr (Or.inr hy))
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast g0.ne'
  have hy' : y' ≠ 0 := by rintro rfl; simp at hy
  have cop' : IsCoprime x' y' := Int.isCoprime_iff_gcd_eq_one.mpr cop
  set N : ℤ := x' ^ 2 + x' * y' + y' ^ 2 with hN
  have Npos : 0 < N := by nlinarith [sq_nonneg (2 * x' + y'), sq_pos_of_ne_zero hy']
  have hprime : ∀ p : ℕ, p.Prime → p ∣ N.natAbs → p ∣ modulus S := by
    intro p hp hpN
    have hpN' : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpN
    rcases norm_prime cop' hp hpN' with h3 | h1
    · exact dvd_modulus hp (Or.inl h3)
    · refine dvd_modulus hp (Or.inr (hS p hp h1 ?_))
      exact hpN'.trans ⟨(y' - x') * (g : ℤ) ^ 3, by rw [hN]; ring⟩
  obtain ⟨q, hq⟩ := dvd_pow_self_of_primes (by omega) (modulus_pos S).ne' hprime
  have hq' : ((modulus S : ℕ) : ℤ) ^ N.natAbs = N * q := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hq
    push_cast at this
    rwa [abs_of_pos Npos] at this
  obtain ⟨e1, e2⟩ := eisInt_of_norm_dvd hy' hg hq'
  refine ⟨?_, N.natAbs, e1, e2⟩
  unfold phase
  exact div_ne_zero (num_ne (by exact_mod_cast mul_ne_zero hy' hg)) (den_ne (by exact_mod_cast mul_ne_zero hy' hg))

/-- `R` determines the ratio `x : y`. -/
theorem phase_inj {x y x' y' : ℚ} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : phase ζ x y = phase ζ x' y') : x * y' = x' * y := by
  unfold phase at h
  rw [div_eq_div_iff (den_ne hy) (den_ne hy')] at h
  have := congrArg QuadraticAlgebra.im h
  simp [ζ] at this
  linarith

/- ### The five-variable unit equation of a row -/

/-- Coefficients of `a₁x₁+⋯+a₅x₅ = 1` after moving the constant term of the six-term relation. -/
def coeff : Fin 5 → E := ![-1, -ζ, -ζ, -ζ ^ 2, -ζ ^ 2]

/-- The five unknowns `(UVW, UW, VW, U, V)` of a row `a<b<c`. -/
def rowTuple (a b c : ℚ) : Fin 5 → E :=
  let U := phase ζ a b
  let V := phase ζ b c
  let W := phase ζ a c
  ![U * V * W, U * W, V * W, U, V]

theorem coeff_ne_zero (i : Fin 5) : coeff i ≠ 0 := by
  fin_cases i <;> simp [coeff, ζ_ne]

theorem coeff_mul (a b c : ℚ) (i : Fin 5) :
    coeff i * rowTuple a b c i = -terms ζ a b c i.succ := by
  fin_cases i <;> simp [coeff, rowTuple, terms] <;> ring

/-- The parent relation and nondegeneracy, in the inhomogeneous form of the cited theorem. -/
theorem rowTuple_solution {a b c : ℚ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∑ i, coeff i * rowTuple a b c i = 1 ∧
      ∀ I : Finset (Fin 5), I.Nonempty → ∑ i ∈ I, coeff i * rowTuple a b c i ≠ 0 := by
  obtain ⟨hsum, hsub⟩ := nondegenerate ζ ζ_sq ha hab hbc
  simp only [coeff_mul, Finset.sum_neg_distrib]
  constructor
  · rw [Fin.sum_univ_succ] at hsum
    have h0 : terms ζ a b c 0 = 1 := by simp [terms]
    rw [h0] at hsum
    linear_combination -hsum
  · intro I hI
    have hne : I.map (Fin.succEmb 5) ≠ Finset.univ := by
      intro h
      have : (0 : Fin 6) ∈ I.map (Fin.succEmb 5) := h ▸ Finset.mem_univ 0
      simp at this
    have := hsub (I.map (Fin.succEmb 5)) (hI.map) hne
    rw [Finset.sum_map] at this
    simpa using this

/- ### From row shapes to primitive grids -/

/-- Every prime `p ≡ 1 (mod 3)` dividing one of the three horizontal cube gaps lies in `S`.
The gaps are read on the first row; they are the same on every row. -/
def SplitGapSupport (S : Finset ℕ) (g : Grid ℤ) : Prop :=
  ∀ j k : Fin 3, j < k → ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ g 0 k ^ 3 - g 0 j ^ 3 → p ∈ S

def SupportedGrids (S : Finset ℕ) : Set (Grid ℤ) :=
  {g | SortedRootGrid g ∧ Primitive g ∧ SplitGapSupport S g}

theorem gap_row {g : Grid ℤ} (hg : SortedRootGrid g) (i j k : Fin 3) :
    g i k ^ 3 - g i j ^ 3 = g 0 k ^ 3 - g 0 j ^ 3 := by
  linarith [hg.2.2.2.2 i k, hg.2.2.2.2 i j]

/-- Solutions of the cited equation for the coefficients `coeff`. -/
def Sol (M : ℕ) : Set (Fin 5 → E) :=
  {x | (∀ i, SUnit M (x i)) ∧ ∑ i, coeff i * x i = 1 ∧
    ∀ I : Finset (Fin 5), I.Nonempty → ∑ i ∈ I, coeff i * x i ≠ 0}

def rowMap (g : Grid ℤ) : Fin 3 → Fin 5 → E := fun i => rowTuple (g i 0) (g i 1) (g i 2)

theorem row_mem {S : Finset ℕ} {g : Grid ℤ} (hg : g ∈ SupportedGrids S) (i : Fin 3) :
    rowMap g i ∈ Sol (modulus S) := by
  obtain ⟨sorted, -, supp⟩ := hg
  have pos (j : Fin 3) : 0 < g i j := sorted.2.1 i j
  have lt {j k : Fin 3} (h : j < k) : g i j < g i k := sorted.2.2.1 i h
  have unit {j k : Fin 3} (h : j < k) : SUnit (modulus S) (phase ζ (g i j) (g i k)) := by
    refine phase_sUnit S (pos k).ne' fun p hp h1 hd => supp j k h p hp h1 ?_
    rwa [gap_row sorted i j k] at hd
  have U := unit (show (0 : Fin 3) < 1 by decide)
  have V := unit (show (1 : Fin 3) < 2 by decide)
  have W := unit (show (0 : Fin 3) < 2 by decide)
  refine ⟨?_, rowTuple_solution (by exact_mod_cast pos 0) (by exact_mod_cast lt (by decide))
    (by exact_mod_cast lt (by decide))⟩
  intro j
  fin_cases j
  · exact (U.mul V).mul W
  · exact U.mul W
  · exact V.mul W
  · exact U
  · exact V

/-- If `q·u = p·v` entrywise with `p,q` coprime and `u` primitive, then `p` is a unit. -/
theorem isUnit_of_primitive {u v : Grid ℤ} (hu : Primitive u) {p q : ℤ} (hpq : IsCoprime p q)
    (h : ∀ i j, q * u i j = p * v i j) : IsUnit p := by
  by_contra hne
  obtain ⟨r, hr, hrp⟩ := Int.exists_prime_and_dvd (n := p)
    fun h1 => hne (Int.isUnit_iff_natAbs_eq.mpr h1)
  apply hu r.natAbs (Int.prime_iff_natAbs_prime.mp hr)
  intro i j
  rw [Int.natCast_natAbs, abs_dvd]
  have : r ∣ q * u i j := by rw [h]; exact dvd_mul_of_dvd_left hrp _
  rcases hr.dvd_or_dvd this with hq | hu'
  · exact absurd (hpq.isUnit_of_dvd' hrp hq) hr.not_isUnit
  · exact hu'

/-- Two primitive integer grids with positive proportionality factor `p/q` are equal. -/
theorem eq_of_proportional {u v : Grid ℤ} (hu : Primitive u) (hv : Primitive v) {p q : ℤ}
    (hp : 0 < p) (hq : 0 < q) (h : ∀ i j, q * u i j = p * v i j) : u = v := by
  obtain ⟨d, p', q', d0, cop, rfl, rfl⟩ := Int.exists_gcd_one' (m := p) (n := q)
    (Int.gcd_pos_iff.mpr (Or.inl hp.ne'))
  have hd : (0 : ℤ) < d := by exact_mod_cast d0
  have hp' : 0 < p' := pos_of_mul_pos_left hp hd.le
  have hq' : 0 < q' := pos_of_mul_pos_left hq hd.le
  have h' (i j : Fin 3) : q' * u i j = p' * v i j := by
    have := h i j
    apply mul_left_cancel₀ hd.ne'
    linear_combination this
  have cop' : IsCoprime p' q' := Int.isCoprime_iff_gcd_eq_one.mpr cop
  have up := isUnit_of_primitive hu cop' h'
  have uq := isUnit_of_primitive hv cop'.symm fun i j => (h' i j).symm
  rw [Int.isUnit_iff] at up uq
  have p1 : p' = 1 := by omega
  have q1 : q' = 1 := by omega
  funext i j
  simpa [p1, q1] using h' i j

/-- The row ratios `U,V` of all three rows determine a primitive supported grid: the common
horizontal gap fixes the ratios of the row scalars and primitivity fixes their common value. -/
theorem rowMap_injOn (S : Finset ℕ) : Set.InjOn rowMap (SupportedGrids S) := by
  intro g hg g' hg' h
  obtain ⟨sg, pg, -⟩ := hg
  obtain ⟨sg', pg', -⟩ := hg'
  have pos (i j : Fin 3) : (0 : ℚ) < g i j := by exact_mod_cast sg.2.1 i j
  have pos' (i j : Fin 3) : (0 : ℚ) < g' i j := by exact_mod_cast sg'.2.1 i j
  have A (i : Fin 3) : g i 0 * g' i 1 = g' i 0 * g i 1 := by
    have e : phase ζ (g i 0) (g i 1) = phase ζ (g' i 0) (g' i 1) := by
      simpa [rowMap, rowTuple] using congrFun (congrFun h i) 3
    exact_mod_cast phase_inj (pos i 1).ne' (pos' i 1).ne' e
  have B (i : Fin 3) : g i 1 * g' i 2 = g' i 1 * g i 2 := by
    have e : phase ζ (g i 1) (g i 2) = phase ζ (g' i 1) (g' i 2) := by
      simpa [rowMap, rowTuple] using congrFun (congrFun h i) 4
    exact_mod_cast phase_inj (pos i 2).ne' (pos' i 2).ne' e
  have H : 0 < g 0 1 ^ 3 - g 0 0 ^ 3 := by
    have l := sg.2.2.1 0 (show (0 : Fin 3) < 1 by decide)
    have := pow_lt_pow_left₀ l (sg.2.1 0 0).le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have key (i : Fin 3) : g i 1 ^ 3 * (g' 0 1 ^ 3 - g' 0 0 ^ 3) =
      g' i 1 ^ 3 * (g 0 1 ^ 3 - g 0 0 ^ 3) := by
    rw [← gap_row sg' i 0 1, ← gap_row sg i 0 1]
    linear_combination ((g i 0 * g' i 1) ^ 2 + (g i 0 * g' i 1) * (g' i 0 * g i 1) +
      (g' i 0 * g i 1) ^ 2) * A i
  have r (i : Fin 3) : g' i 1 * g 0 1 = g' 0 1 * g i 1 := by
    have c : (g' i 1 * g 0 1) ^ 3 * (g 0 1 ^ 3 - g 0 0 ^ 3) =
        (g' 0 1 * g i 1) ^ 3 * (g 0 1 ^ 3 - g 0 0 ^ 3) := by
      linear_combination (-(g 0 1 ^ 3)) * key i + g i 1 ^ 3 * key 0
    have c' := mul_right_cancel₀ H.ne' c
    exact (pow_left_inj₀ (mul_pos (sg'.2.1 i 1) (sg.2.1 0 1)).le
      (mul_pos (sg'.2.1 0 1) (sg.2.1 i 1)).le (by norm_num)).mp c'
  have p0 (i : Fin 3) : g 0 1 * g' i 0 = g' 0 1 * g i 0 := by
    apply mul_right_cancel₀ (sg.2.1 i 1).ne'
    linear_combination (-(g 0 1)) * A i + g i 0 * r i
  have p1 (i : Fin 3) : g 0 1 * g' i 1 = g' 0 1 * g i 1 := by
    linear_combination r i
  have p2 (i : Fin 3) : g 0 1 * g' i 2 = g' 0 1 * g i 2 := by
    apply mul_right_cancel₀ (sg.2.1 i 1).ne'
    linear_combination g 0 1 * B i + g i 2 * r i
  have prop (i j : Fin 3) : g 0 1 * g' i j = g' 0 1 * g i j := by
    fin_cases j
    · exact p0 i
    · exact p1 i
    · exact p2 i
  exact (eq_of_proportional pg' pg (sg'.2.1 0 1) (sg.2.1 0 1) prop).symm

/-- **Main theorem.** Assume the cited `S`-unit equation theorem. For every finite set `S`, there
are finitely many primitive sorted positive integer grids in which every prime `p ≡ 1 (mod 3)`
dividing one of the three horizontal cube gaps lies in `S`. -/
theorem supportedGrids_finite (hess : SUnitEquationFinite) (S : Finset ℕ) :
    (SupportedGrids S).Finite := by
  have hfin : (Sol (modulus S)).Finite := hess (modulus S) (modulus_pos S) coeff coeff_ne_zero
  have hpi : (Set.univ.pi fun _ : Fin 3 => Sol (modulus S)).Finite := Set.Finite.pi fun _ => hfin
  refine Set.Finite.of_finite_image (hpi.subset ?_) (rowMap_injOn S)
  rintro _ ⟨g, hg, rfl⟩
  exact fun i _ => row_mem hg i

/-- The count transfer: at most `B³` grids if the cited equation has at most `B` solutions. -/
theorem supportedGrids_ncard_le (S : Finset ℕ) (hfin : (Sol (modulus S)).Finite) :
    (SupportedGrids S).ncard ≤ (Sol (modulus S)).ncard ^ 3 := by
  have hpi : (Set.univ.pi fun _ : Fin 3 => Sol (modulus S)).Finite := Set.Finite.pi fun _ => hfin
  calc (SupportedGrids S).ncard
      ≤ (Set.univ.pi fun _ : Fin 3 => Sol (modulus S)).ncard :=
        Set.ncard_le_ncard_of_injOn rowMap (fun g hg i _ => row_mem hg i) (rowMap_injOn S) hpi
    _ = (Sol (modulus S)).ncard ^ 3 := by
        have e := Set.Finite.cast_ncard_eq hpi
        rw [Set.encard_pi_eq_prod_encard, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Set.Finite.cast_ncard_eq hfin] at e
        exact_mod_cast e

#print axioms supportedGrids_finite
#print axioms supportedGrids_ncard_le

end OMA.SemiMagicCubes.RowUnitFiniteness
