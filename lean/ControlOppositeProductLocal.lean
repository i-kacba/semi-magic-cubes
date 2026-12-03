import ControlOppositeProduct

/-!
# The opposite-product curve: local conditions of the 2-descent

`ControlOppositeProduct` reduces `E(ℚ) = {O}` to `DescentTrivial`: the descent map
`P ↦ x − θ ∈ K*/K*²`, `K = ℚ(φ)`, `φ³ = 60`, `x − θ = x + 45φ + 75φ²`, is trivial. This file
splits `DescentTrivial` into a global and a local half and kernel-checks the local half.

* **Global, the remaining input.** `DescentImage`: the image lies in the 8-element group
  `classes`. This group is the kernel of the norm `K(S, 2) → ℚ*/ℚ*²`, `S = {2, 3, 5, 47, 53}`;
  the class group `ℤ/3` and the `S`-units of `ℚ(∛60)` enter here.
* **Local, kernel-checked.** None of the seven nontrivial classes is in the image.
  - `local_obstruction`: let `p ≡ 2 (mod 3)` be a prime of split multiplicative reduction. For
    every rational point, the residue of `x − θ` at the degree-one prime above `p` is a nonzero
    square. The proof uses a Hensel cube root of 60 in `ℤ_[p]` and the norm to the conjugate
    pair. Classes 1, 3, 5, 7 have non-square residue at 47 (`not_inClass_47`); classes 2 and 4
    at 53 (`not_inClass_53`).
  - `not_inClass_six`: class 6, `36 + 60φ + 6φ² = 4(9 + 3π + π²)` with `π = φ²/2`, `π³ = 450`,
    is excluded at 2. The argument is an integer descent in `ℤ[π]` with finite checks mod 4 and
    mod 8.
* `descentTrivial_of_image`: `DescentImage → DescentTrivial`. Hence `E(ℚ) = {O}` and the
  exclusions of `ControlGlobalObstruction` follow from `DescentImage` alone.
-/

namespace OMA.SemiMagicCubes.ControlOppositeProductLocal

open ControlGlobalObstruction ControlOppositeProduct

/- ## Arithmetic of `K = ℚ(φ)` -/

/-- Multiplication in `K = ℚ(φ)`, `φ³ = 60`, in the basis `1, φ, φ²`. -/
def mulK (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (u.1 * v.1 + 60 * (u.2.1 * v.2.2 + u.2.2 * v.2.1),
    u.1 * v.2.1 + u.2.1 * v.1 + 60 * u.2.2 * v.2.2,
    u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1)

/-- `x − θ ∈ δ K*²`: `δγ² = x + 45φ + 75φ²` for some `γ ∈ K`. -/
def InClass (δ : ℚ × ℚ × ℚ) (x : ℚ) : Prop := ∃ γ : ℚ × ℚ × ℚ, mulK δ (mulK γ γ) = (x, 45, 75)

theorem cubicSquare_of_inClass {x : ℚ} (h : InClass (1, 0, 0) x) : CubicSquare x := by
  obtain ⟨⟨a, b, c⟩, h⟩ := h
  simp only [mulK, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  exact ⟨a, b, c, by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

/-- Evaluation `a + bφ + cφ² ↦ a + br + cr²` at a cube root `r` of 60. -/
def ev {R : Type*} [Field R] [CharZero R] (r : R) (u : ℚ × ℚ × ℚ) : R :=
  (u.1 : R) + (u.2.1 : R) * r + (u.2.2 : R) * r ^ 2

theorem ev_mul {R : Type*} [Field R] [CharZero R] {r : R} (hr : r ^ 3 = 60)
    (u v : ℚ × ℚ × ℚ) : ev r (mulK u v) = ev r u * ev r v := by
  simp only [ev, mulK]
  push_cast
  linear_combination
    (-((u.2.1 : R) * v.2.2 + (u.2.2 : R) * v.2.1 + (u.2.2 : R) * v.2.2 * r)) * hr

/-- `N₂(a + bφ + cφ²) = (a + bζr + cζ²r²)(a + bζ²r + cζr²)`, the norm to the conjugate pair:
`(a + br + cr²) N₂ = a³ + 60b³ + 3600c³ − 180abc` when `r³ = 60`. -/
def n2 {R : Type*} [CommRing R] (r a b c : R) : R :=
  a ^ 2 + r ^ 2 * b ^ 2 + 60 * r * c ^ 2 - r * a * b - r ^ 2 * a * c - 60 * b * c

theorem n2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r a b c : R) :
    f (n2 r a b c) = n2 (f r) (f a) (f b) (f c) := by
  simp only [n2, map_sub, map_add, map_mul, map_pow, map_ofNat]

/- ## Degree-one primes above split multiplicative primes -/

section Padic

variable {p : ℕ} [Fact p.Prime]

@[simp, norm_cast]
theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    (((no_index (OfNat.ofNat n) : ℤ_[p])) : ℚ_[p]) = OfNat.ofNat n :=
  map_ofNat (PadicInt.Coe.ringHom (p := p)) n

theorem toZMod_ne_zero_iff {z : ℤ_[p]} : PadicInt.toZMod z ≠ 0 ↔ ‖z‖ = 1 := by
  rw [← PadicInt.isUnit_iff, ne_eq, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- If `a t² = V` with `t ∈ ℚ_[p]` and `a, V` are `p`-adic units, the residues of `a` and `V`
have the same quadratic character. -/
theorem residue_isSquare {a V : ℤ_[p]} {t : ℚ_[p]} (hat : (a : ℚ_[p]) * t ^ 2 = V)
    (ha : PadicInt.toZMod a ≠ 0) (hV : PadicInt.toZMod V ≠ 0)
    (hsq : IsSquare (PadicInt.toZMod V)) : IsSquare (PadicInt.toZMod a) := by
  have hna := toZMod_ne_zero_iff.mp ha
  have hnV := toZMod_ne_zero_iff.mp hV
  have hnt : ‖t‖ = 1 := by
    have h := congrArg norm hat
    rw [norm_mul, norm_pow, PadicInt.padic_norm_e_of_padicInt, hna, one_mul,
      PadicInt.padic_norm_e_of_padicInt, hnV] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) two_ne_zero).mp h
  let t₀ : ℤ_[p] := ⟨t, hnt.le⟩
  have ht₀ : PadicInt.toZMod t₀ ≠ 0 := toZMod_ne_zero_iff.mpr hnt
  have h0 : a * t₀ ^ 2 = V := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, PadicInt.coe_pow]
    exact hat
  have h1 := congrArg PadicInt.toZMod h0
  rw [map_mul, map_pow] at h1
  obtain ⟨s, hs⟩ := hsq
  refine ⟨s * (PadicInt.toZMod t₀)⁻¹, ?_⟩
  rw [← h1] at hs
  field_simp
  linear_combination hs

/-- A Hensel cube root of 60 in `ℤ_[p]` lifting `r₀`. -/
theorem exists_cube_root (r₀ : ℤ) (h1 : (p : ℤ) ∣ r₀ ^ 3 - 60) (h2 : ¬ (p : ℤ) ∣ 3 * r₀ ^ 2) :
    ∃ r : ℤ_[p], r ^ 3 = 60 ∧ PadicInt.toZMod r = (r₀ : ZMod p) := by
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 3 - Polynomial.C 60
  have hev : ∀ z : ℤ_[p], F.aeval z = z ^ 3 - 60 := fun z => by
    simp only [F, Polynomial.coe_aeval_eq_eval, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
  have hder : ∀ z : ℤ_[p], F.derivative.aeval z = 3 * z ^ 2 := fun z => by
    simp only [F, Polynomial.coe_aeval_eq_eval, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  have hn1 : ‖F.aeval (r₀ : ℤ_[p])‖ < 1 := by
    rw [hev, show (r₀ : ℤ_[p]) ^ 3 - 60 = ((r₀ ^ 3 - 60 : ℤ) : ℤ_[p]) by push_cast; ring]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr h1
  have hn2 : ‖F.derivative.aeval (r₀ : ℤ_[p])‖ = 1 := by
    rw [hder, show 3 * (r₀ : ℤ_[p]) ^ 2 = ((3 * r₀ ^ 2 : ℤ) : ℤ_[p]) by push_cast; ring]
    exact le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp fun h => h2 ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
  obtain ⟨z, hz, hzr, -⟩ := hensels_lemma (F := F) (a := (r₀ : ℤ_[p]))
    (by rw [hn2, one_pow]; exact hn1)
  refine ⟨z, by rw [hev] at hz; linear_combination hz, ?_⟩
  rw [hn2] at hzr
  have hm : z - r₀ ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact hzr
  rw [RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at hm
  exact hm

/-- **Local obstruction at a degree-one prime.** Let `r₀³ ≡ 60 (mod p)` with `p ∤ 3r₀²`, and let
the cubic factor as `(X − e'Z²)(X − eZ²)²` mod `p` with `e − e'` a nonzero square (split
multiplicative reduction, `e'` the simple root). Then for every rational point, `x − θ` has a
nonzero square residue at the degree-one prime `φ ↦ r₀`. So no point has `x − θ ∈ δ K*²` when the
residue of `δ` is a non-square. Case split mod `p`: away from the 2-torsion point `(e', 0)` the
residue of `x − θ` is a square by the curve equation; at that point we use `N₂(x − θ)` instead. -/
theorem local_obstruction (r₀ : ℤ) (e e' s₀ : ZMod p)
    (hr1 : (p : ℤ) ∣ r₀ ^ 3 - 60) (hr2 : ¬ (p : ℤ) ∣ 3 * r₀ ^ 2)
    (hF : ∀ X Z : ZMod p, X ^ 3 - 607500 * X * Z ^ 4 + 1524217500 * Z ^ 6 =
      (X - e' * Z ^ 2) * (X - e * Z ^ 2) ^ 2)
    (hU : 45 * (r₀ : ZMod p) + 75 * (r₀ : ZMod p) ^ 2 = -e')
    (hN : ∀ X Z : ZMod p, n2 (r₀ : ZMod p) X (45 * Z ^ 2) (75 * Z ^ 2) = (X - e * Z ^ 2) ^ 2)
    (hee : e ≠ e') (hs : s₀ ^ 2 = e - e') (d₀ d₁ d₂ : ℤ)
    (hd0 : (d₀ : ZMod p) + d₁ * r₀ + d₂ * r₀ ^ 2 ≠ 0)
    (hd : ¬ IsSquare ((d₀ : ZMod p) + d₁ * r₀ + d₂ * r₀ ^ 2))
    {x y : ℚ} (hc : OnMordellWeilCurve x y) : ¬ InClass ((d₀ : ℚ), (d₁ : ℚ), (d₂ : ℚ)) x := by
  rintro ⟨γ, hγ⟩
  obtain ⟨r, hr3, hrz⟩ := exists_cube_root (p := p) r₀ hr1 hr2
  obtain ⟨X, Y, Z, hZ, hXZ, hX, hY⟩ := integral_model hc
  have hZq : (Z : ℚ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hint := int_eq hZq hX hY hc
  have hY0 : Y ≠ 0 := by
    rintro rfl
    exact y_ne_zero hc (by rw [hY]; simp)
  -- The `p`-adic picture: `U = Z²(x − θ)`, its conjugate norm `N`, and `D = δ`.
  have hR : (r : ℚ_[p]) ^ 3 = 60 := by
    have := congrArg (PadicInt.Coe.ringHom (p := p)) hr3
    rw [map_pow, map_ofNat] at this
    exact this
  have hev := congrArg (ev (r : ℚ_[p])) hγ
  rw [ev_mul hR, ev_mul hR] at hev
  let U : ℤ_[p] := (X : ℤ_[p]) + ((45 * Z ^ 2 : ℤ) : ℤ_[p]) * r + ((75 * Z ^ 2 : ℤ) : ℤ_[p]) * r ^ 2
  let N : ℤ_[p] := n2 r (X : ℤ_[p]) ((45 * Z ^ 2 : ℤ) : ℤ_[p]) ((75 * Z ^ 2 : ℤ) : ℤ_[p])
  let D : ℤ_[p] := (d₀ : ℤ_[p]) + (d₁ : ℤ_[p]) * r + (d₂ : ℤ_[p]) * r ^ 2
  have hUN : U * N = (Y : ℤ_[p]) ^ 2 := by
    have hYp : (Y : ℤ_[p]) ^ 2 = (X : ℤ_[p]) ^ 3 - 607500 * (X : ℤ_[p]) * (Z : ℤ_[p]) ^ 4 +
        1524217500 * (Z : ℤ_[p]) ^ 6 := by exact_mod_cast hint
    simp only [U, N, n2]
    push_cast
    linear_combination
      ((45 * (Z : ℤ_[p]) ^ 2) ^ 3 + 60 * (75 * (Z : ℤ_[p]) ^ 2) ^ 3 -
        2 * (X : ℤ_[p]) * (45 * (Z : ℤ_[p]) ^ 2) * (75 * (Z : ℤ_[p]) ^ 2) -
        (X : ℤ_[p]) * (75 * (Z : ℤ_[p]) ^ 2) ^ 2 * r +
        (45 * (Z : ℤ_[p]) ^ 2) ^ 2 * (75 * (Z : ℤ_[p]) ^ 2) * r) * hr3 - hYp
  have hUN' : (U : ℚ_[p]) * (N : ℚ_[p]) = (Y : ℚ_[p]) ^ 2 := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hUN
    simpa using this
  have hxX : (x : ℚ_[p]) * (Z : ℚ_[p]) ^ 2 = (X : ℚ_[p]) := by
    have hq : x * (Z : ℚ) ^ 2 = X := by rw [hX]; field_simp
    have := congrArg (fun q : ℚ => (q : ℚ_[p])) hq
    simpa using this
  have hUD : (D : ℚ_[p]) * ((Z : ℚ_[p]) * ev (r : ℚ_[p]) γ) ^ 2 = (U : ℚ_[p]) := by
    simp only [ev] at hev
    simp only [U, D, ev]
    push_cast at hev ⊢
    linear_combination (Z : ℚ_[p]) ^ 2 * hev + hxX
  have hYq : ((Y : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    rw [PadicInt.coe_intCast]; exact_mod_cast hY0
  have hND : (D : ℚ_[p]) * ((Z : ℚ_[p]) * ev (r : ℚ_[p]) γ * N / (Y : ℚ_[p])) ^ 2 =
      (N : ℚ_[p]) := by
    have hY2 : ((Y : ℚ_[p])) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hYq)
    calc (D : ℚ_[p]) * ((Z : ℚ_[p]) * ev (r : ℚ_[p]) γ * N / (Y : ℚ_[p])) ^ 2
        = ((D : ℚ_[p]) * ((Z : ℚ_[p]) * ev (r : ℚ_[p]) γ) ^ 2) * (N : ℚ_[p]) ^ 2 /
            (Y : ℚ_[p]) ^ 2 := by ring
      _ = ((U : ℚ_[p]) * (N : ℚ_[p])) * (N : ℚ_[p]) / (Y : ℚ_[p]) ^ 2 := by rw [hUD]; ring
      _ = (N : ℚ_[p]) := by rw [hUN']; field_simp
  -- Residues.
  have hDres : PadicInt.toZMod D = (d₀ : ZMod p) + d₁ * r₀ + d₂ * r₀ ^ 2 := by
    simp only [D, map_add, map_mul, map_pow, map_intCast, hrz]
  have hUres : PadicInt.toZMod U = (X : ZMod p) - e' * (Z : ZMod p) ^ 2 := by
    simp only [U, map_add, map_mul, map_pow, map_intCast, hrz]
    push_cast
    linear_combination (Z : ZMod p) ^ 2 * hU
  have hNres : PadicInt.toZMod N = ((X : ZMod p) - e * (Z : ZMod p) ^ 2) ^ 2 := by
    simp only [N, n2_map, map_intCast, hrz]
    push_cast
    exact hN _ _
  have hcurve : (Y : ZMod p) ^ 2 =
      ((X : ZMod p) - e' * (Z : ZMod p) ^ 2) * ((X : ZMod p) - e * (Z : ZMod p) ^ 2) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hint
    push_cast at this
    rw [this, hF]
  have hcop : ¬ ((X : ZMod p) = 0 ∧ (Z : ZMod p) = 0) := by
    rintro ⟨h1, h2⟩
    have := hXZ.intCast (R := ZMod p)
    rw [h1, h2] at this
    exact not_isCoprime_zero_zero this
  -- The case split mod `p`.
  have key : (PadicInt.toZMod U ≠ 0 ∧ IsSquare (PadicInt.toZMod U)) ∨
      (PadicInt.toZMod N ≠ 0 ∧ IsSquare (PadicInt.toZMod N)) := by
    rw [hUres, hNres]
    generalize (X : ZMod p) = X' at hcurve hcop ⊢
    generalize (Z : ZMod p) = Z' at hcurve hcop ⊢
    generalize (Y : ZMod p) = Y' at hcurve
    by_cases hZ0 : Z' = 0
    · have hX0 : X' ≠ 0 := fun h => hcop ⟨h, hZ0⟩
      subst hZ0
      left
      refine ⟨by simpa using hX0, Y' / X', ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hX0 hX0)]
      linear_combination -hcurve
    · by_cases h1 : X' = e' * Z' ^ 2
      · right
        refine ⟨?_, X' - e * Z' ^ 2, by ring⟩
        rw [h1, ← sub_mul]
        exact pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hee.symm) (pow_ne_zero 2 hZ0))
      · by_cases h2 : X' = e * Z' ^ 2
        · left
          rw [h2, ← sub_mul, ← hs]
          exact ⟨mul_ne_zero (by rw [hs]; exact sub_ne_zero.mpr hee) (pow_ne_zero 2 hZ0),
            s₀ * Z', by ring⟩
        · left
          have hA : X' - e' * Z' ^ 2 ≠ 0 := sub_ne_zero.mpr h1
          have hB : X' - e * Z' ^ 2 ≠ 0 := sub_ne_zero.mpr h2
          refine ⟨hA, Y' / (X' - e * Z' ^ 2), ?_⟩
          rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hB hB)]
          linear_combination -hcurve
  have hDne : PadicInt.toZMod D ≠ 0 := by rw [hDres]; exact hd0
  apply hd
  rw [← hDres]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact residue_isSquare hUD hDne h1 h2
  · exact residue_isSquare hND hDne h1 h2

end Padic

/- ### The primes 47 and 53 -/

instance fact_prime_47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
instance fact_prime_53 : Fact (Nat.Prime 53) := ⟨by norm_num⟩

/-- At 47: `φ ↦ 10`, `f ≡ (X − 40Z²)(X − 27Z²)²`, `27 − 40 = 9²`. -/
theorem not_inClass_47 (d₀ d₁ d₂ : ℤ)
    (hd0 : (d₀ : ZMod 47) + d₁ * ((10 : ℤ) : ZMod 47) + d₂ * ((10 : ℤ) : ZMod 47) ^ 2 ≠ 0)
    (hd : ¬ IsSquare ((d₀ : ZMod 47) + d₁ * ((10 : ℤ) : ZMod 47) + d₂ * ((10 : ℤ) : ZMod 47) ^ 2))
    {x y : ℚ} (hc : OnMordellWeilCurve x y) : ¬ InClass ((d₀ : ℚ), (d₁ : ℚ), (d₂ : ℚ)) x := by
  have h47 : (47 : ZMod 47) = 0 := by decide
  refine local_obstruction (p := 47) 10 27 40 9 (by norm_num) (by norm_num) (fun X Z => ?_)
    (by decide) (fun X Z => ?_) (by decide) (by decide) d₀ d₁ d₂ hd0 hd hc
  · linear_combination (2 * X ^ 2 * Z ^ 2 - 12987 * X * Z ^ 4 + 32430780 * Z ^ 6) * h47
  · simp only [n2]
    push_cast
    linear_combination (-168 * X * Z ^ 2 + 71793 * Z ^ 4) * h47

/-- At 53: `φ ↦ 43`, `f ≡ (X − 52Z²)(X − 27Z²)²`, `27 − 52 = 9²`. -/
theorem not_inClass_53 (d₀ d₁ d₂ : ℤ)
    (hd0 : (d₀ : ZMod 53) + d₁ * ((43 : ℤ) : ZMod 53) + d₂ * ((43 : ℤ) : ZMod 53) ^ 2 ≠ 0)
    (hd : ¬ IsSquare ((d₀ : ZMod 53) + d₁ * ((43 : ℤ) : ZMod 53) + d₂ * ((43 : ℤ) : ZMod 53) ^ 2))
    {x y : ℚ} (hc : OnMordellWeilCurve x y) : ¬ InClass ((d₀ : ℚ), (d₁ : ℚ), (d₂ : ℚ)) x := by
  have h53 : (53 : ZMod 53) = 0 := by decide
  refine local_obstruction (p := 53) 43 27 52 9 (by norm_num) (by norm_num) (fun X Z => ?_)
    (by decide) (fun X Z => ?_) (by decide) (by decide) d₀ d₁ d₂ hd0 hd hc
  · linear_combination (2 * X ^ 2 * Z ^ 2 - 11529 * X * Z ^ 4 + 28759536 * Z ^ 6) * h53
  · simp only [n2]
    push_cast
    linear_combination (-2652 * X * Z ^ 2 + 340632 * Z ^ 4) * h53

/- ## Class 6 at the prime 2

`K ⊗ ℚ₂` is totally ramified with uniformizer `π = φ²/2`, `π³ = 450`, and `ℤ[π]` is 2-maximal.
In the basis `1, π, π²`: `x − θ = x + 150π + 3π²` and `36 + 60φ + 6φ² = 4(9 + 3π + π²)`. -/

/-- Coordinates of `(9 + 3π + π²)(A + Bπ + Cπ²)²` in `ℤ[π]`, `π³ = 450`. -/
def tw0 {R : Type*} [CommRing R] (A B C : R) : R :=
  9 * (A ^ 2 + 900 * B * C) + 450 * (3 * (B ^ 2 + 2 * A * C) + (2 * A * B + 450 * C ^ 2))

def tw1 {R : Type*} [CommRing R] (A B C : R) : R :=
  9 * (2 * A * B + 450 * C ^ 2) + 3 * (A ^ 2 + 900 * B * C) + 450 * (B ^ 2 + 2 * A * C)

def tw2 {R : Type*} [CommRing R] (A B C : R) : R :=
  9 * (B ^ 2 + 2 * A * C) + 3 * (2 * A * B + 450 * C ^ 2) + (A ^ 2 + 900 * B * C)

theorem cast_tw {R : Type*} [CommRing R] (A B C : ℤ) :
    ((tw0 A B C : ℤ) : R) = tw0 (A : R) B C ∧ ((tw1 A B C : ℤ) : R) = tw1 (A : R) B C ∧
      ((tw2 A B C : ℤ) : R) = tw2 (A : R) B C := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tw0, tw1, tw2] <;> push_cast <;> ring

/-- If `(9 + 3π + π²)γ² ≡ 0 (mod 4)` then `γ ≡ 0 (mod 2)`. -/
theorem mod4_even : ∀ a b c : ZMod 4, tw0 a b c = 0 → tw1 a b c = 0 → tw2 a b c = 0 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 := by
  unfold tw0 tw1 tw2; decide

/-- `(9 + 3π + π²)γ²` is never `≡ 1 + 150z²π + 3z²π² (mod 8)`. -/
theorem mod8_none : ∀ a b c z : ZMod 8, tw0 a b c = 1 → tw1 a b c = 150 * z ^ 2 →
    tw2 a b c ≠ 3 * z ^ 2 := by
  unfold tw0 tw1 tw2; decide +kernel

/-- On the integral model, an odd `X` is `1 (mod 8)`. -/
theorem mod8_x : ∀ x y z : ZMod 8, 4 * x ≠ 0 →
    y ^ 2 = x ^ 3 - 607500 * x * z ^ 4 + 1524217500 * z ^ 6 → x = 1 := by
  decide +kernel

theorem mod8_sq : ∀ d : ZMod 8, 4 * d ≠ 0 → d ^ 2 = 1 := by decide

theorem odd_iff_four (n : ℤ) : ¬ (2 : ℤ) ∣ n ↔ 4 * (n : ZMod 8) ≠ 0 := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (4 * n) 8
  push_cast at h
  rw [ne_eq, h]
  omega

/-- **2-adic descent.** No `D ≠ 0, A, B, C ∈ ℤ` satisfy `D²(X + 150Z²π + 3Z²π²) =
(9 + 3π + π²)(A + Bπ + Cπ²)²` when `X ≡ 1 (mod 8)`. For even `D` the right side is `0 (mod 4)`,
so `A, B, C` are even and all four halve. For odd `D` the equation fails mod 8. -/
theorem two_descent {X Z : ℤ} (hX : (X : ZMod 8) = 1) (n : ℕ) :
    ∀ D A B C : ℤ, D.natAbs = n → D ≠ 0 → D ^ 2 * X = tw0 A B C →
      D ^ 2 * (150 * Z ^ 2) = tw1 A B C → D ^ 2 * (3 * Z ^ 2) = tw2 A B C → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D A B C hn hD e0 e1 e2
  by_cases h2 : (2 : ℤ) ∣ D
  · obtain ⟨D', rfl⟩ := h2
    have hD' : D' ≠ 0 := by rintro rfl; simp at hD
    have h4 : (4 : ZMod 4) = 0 := by decide
    have z4 : ∀ {u v : ℤ}, (2 * D') ^ 2 * u = v → (v : ZMod 4) = 0 := by
      intro u v h
      rw [← h]
      push_cast
      linear_combination ((D' : ZMod 4) ^ 2 * u) * h4
    obtain ⟨c0, c1, c2⟩ := cast_tw (R := ZMod 4) A B C
    obtain ⟨hA, hB, hC⟩ := mod4_even (A : ZMod 4) B C (c0 ▸ z4 e0) (c1 ▸ z4 e1) (c2 ▸ z4 e2)
    have ev2 : ∀ {u : ℤ}, 2 * (u : ZMod 4) = 0 → (2 : ℤ) ∣ u := by
      intro u h
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u) 4).mp (by push_cast; exact h)
      push_cast at h'
      omega
    obtain ⟨A', rfl⟩ := ev2 hA
    obtain ⟨B', rfl⟩ := ev2 hB
    obtain ⟨C', rfl⟩ := ev2 hC
    have hlt : D'.natAbs < n := by
      have h1 : (2 * D').natAbs = 2 * D'.natAbs := by rw [Int.natAbs_mul]; rfl
      have h3 := Int.natAbs_pos.mpr hD'
      omega
    refine ih _ hlt D' A' B' C' rfl hD' ?_ ?_ ?_
    · have : (4 : ℤ) * (D' ^ 2 * X) = 4 * tw0 A' B' C' := by
        simp only [tw0] at e0 ⊢; linear_combination e0
      exact mul_left_cancel₀ (by norm_num) this
    · have : (4 : ℤ) * (D' ^ 2 * (150 * Z ^ 2)) = 4 * tw1 A' B' C' := by
        simp only [tw1] at e1 ⊢; linear_combination e1
      exact mul_left_cancel₀ (by norm_num) this
    · have : (4 : ℤ) * (D' ^ 2 * (3 * Z ^ 2)) = 4 * tw2 A' B' C' := by
        simp only [tw2] at e2 ⊢; linear_combination e2
      exact mul_left_cancel₀ (by norm_num) this
  · have hD8 : (D : ZMod 8) ^ 2 = 1 := mod8_sq _ ((odd_iff_four D).mp h2)
    obtain ⟨c0, c1, c2⟩ := cast_tw (R := ZMod 8) A B C
    have f0 := congrArg (Int.cast : ℤ → ZMod 8) e0
    have f1 := congrArg (Int.cast : ℤ → ZMod 8) e1
    have f2 := congrArg (Int.cast : ℤ → ZMod 8) e2
    rw [c0] at f0
    rw [c1] at f1
    rw [c2] at f2
    push_cast at f0 f1 f2
    rw [hD8, hX, one_mul] at f0
    rw [hD8, one_mul] at f1 f2
    exact mod8_none (A : ZMod 8) B C Z f0.symm f1.symm f2.symm

/-- Class 6 is not in the image: the 2-adic obstruction. -/
theorem not_inClass_six {x y : ℚ} (hc : OnMordellWeilCurve x y) : ¬ InClass (36, 60, 6) x := by
  rintro ⟨⟨a, b, c⟩, hγ⟩
  simp only [mulK, Prod.mk.injEq] at hγ
  obtain ⟨h0, h1, h2⟩ := hγ
  obtain ⟨X, Y, Z, hZ, hXZ, hX, hY⟩ := integral_model hc
  have hZq : (Z : ℚ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hint := int_eq hZq hX hY hc
  obtain ⟨hXo, -⟩ := odd_coords hXZ hint
  have hX8 : (X : ZMod 8) = 1 := by
    refine mod8_x _ (Y : ZMod 8) (Z : ZMod 8) ((odd_iff_four X).mp hXo) ?_
    have := congrArg (Int.cast : ℤ → ZMod 8) hint
    push_cast at this
    exact this
  have hxX : x * (Z : ℚ) ^ 2 = X := by rw [hX]; field_simp
  -- Clear denominators: `D γ` in the basis `1, π, π²`, scaled by `2Z`.
  let D : ℤ := 15 * a.den * b.den * c.den
  have hD : D ≠ 0 := by simp only [D]; positivity
  let A : ℤ := 2 * Z * a.num * (15 * b.den * c.den)
  let B : ℤ := 4 * Z * c.num * (15 * a.den * b.den)
  let C : ℤ := 2 * Z * b.num * (a.den * c.den)
  have hA : (A : ℚ) = 2 * Z * D * a := by
    simp only [A, D]; push_cast; rw [← Rat.mul_den_eq_num a]; ring
  have hB : (B : ℚ) = 4 * Z * D * c := by
    simp only [B, D]; push_cast; rw [← Rat.mul_den_eq_num c]; ring
  have hC : (C : ℚ) = 2 / 15 * Z * D * b := by
    simp only [C, D]; push_cast; rw [← Rat.mul_den_eq_num b]; ring
  refine two_descent (Z := Z) hX8 D.natAbs D A B C rfl hD ?_ ?_ ?_
  · have : ((D ^ 2 * X : ℤ) : ℚ) = ((tw0 A B C : ℤ) : ℚ) := by
      rw [(cast_tw (R := ℚ) A B C).1, hA, hB, hC]
      simp only [tw0]
      push_cast
      linear_combination (-(D : ℚ) ^ 2) * hxX + (-(Z : ℚ) ^ 2 * (D : ℚ) ^ 2) * h0
    exact_mod_cast this
  · have : ((D ^ 2 * (150 * Z ^ 2) : ℤ) : ℚ) = ((tw1 A B C : ℤ) : ℚ) := by
      rw [(cast_tw (R := ℚ) A B C).2.1, hA, hB, hC]
      simp only [tw1]
      push_cast
      linear_combination (-2 * (Z : ℚ) ^ 2 * (D : ℚ) ^ 2) * h2
    exact_mod_cast this
  · have : ((D ^ 2 * (3 * Z ^ 2) : ℤ) : ℚ) = ((tw2 A B C : ℤ) : ℚ) := by
      rw [(cast_tw (R := ℚ) A B C).2.2, hA, hB, hC]
      simp only [tw2]
      push_cast
      linear_combination (-(Z : ℚ) ^ 2 * (D : ℚ) ^ 2 / 15) * h1
    exact_mod_cast this

/- ## The global input and its consequences -/

/-- Representatives, in the basis `1, φ, φ²`, of the eight classes of the kernel of the norm
`K(S, 2) → ℚ*/ℚ*²`, `S = {2, 3, 5, 47, 53}`. With PARI's `S`-unit basis `−1, ε, s₁, …, s₇` they
are `u₁^{e₁} u₂^{e₂} u₃^{e₃}` for `u₁ = −ε`, `u₂ = 3s₇`, `u₃ = s₅s₇`, in the order
`e = 000, 100, 010, 110, 001, 101, 011, 111`. -/
def classes : List (ℚ × ℚ × ℚ) :=
  [(1, 0, 0), (4, -1, 0), (36, 60, -6), (126, 51, -21), (9, 15, 25), (-1464, 51, 85),
    (36, 60, 6), (-54, 51, -9)]

/-- **The remaining input.** The image of the 2-descent map lies in the 8-element group
`classes`. It follows from the standard fact that `x − θ` lies in `K(S, 2)` with square norm,
together with the class group `ℤ/3` and the `S`-unit group of `ℚ(∛60)` (PARI `bnfinit`,
`bnfsunit`, certified by `bnfcertify`). -/
def DescentImage : Prop := ∀ x y : ℚ, OnMordellWeilCurve x y → ∃ δ ∈ classes, InClass δ x

theorem descentTrivial_of_image (hI : DescentImage) : DescentTrivial := by
  intro x y hc
  obtain ⟨δ, hδ, hin⟩ := hI x y hc
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cubicSquare_of_inClass hin
  · exact absurd hin (by
      simpa using not_inClass_47 4 (-1) 0 (by decide) (by unfold IsSquare; decide) hc)
  · exact absurd hin (by
      simpa using not_inClass_53 36 60 (-6) (by decide) (by unfold IsSquare; decide) hc)
  · exact absurd hin (by
      simpa using not_inClass_47 126 51 (-21) (by decide) (by unfold IsSquare; decide) hc)
  · exact absurd hin (by
      simpa using not_inClass_53 9 15 25 (by decide) (by unfold IsSquare; decide) hc)
  · exact absurd hin (by
      simpa using not_inClass_47 (-1464) 51 85 (by decide) (by unfold IsSquare; decide) hc)
  · exact absurd hin (not_inClass_six hc)
  · exact absurd hin (by
      simpa using not_inClass_47 (-54) 51 (-9) (by decide) (by unfold IsSquare; decide) hc)

/-- Under `DescentImage`, `E(ℚ) = {O}`. -/
theorem no_point_of_image (hI : DescentImage) (x y : ℚ) : ¬ OnMordellWeilCurve x y :=
  no_point (descentTrivial_of_image hI) x y

/-- The rectangle `0, 47, 53, 100` and the 36-quotient control are not realizable. -/
theorem excluded_of_image (hI : DescentImage) :
    ¬ ShapeTranslate.Realizable corners ∧
      ¬ ShapeTranslate.Realizable CommonBaseDenominator.shape :=
  excluded (descentTrivial_of_image hI)

/-- Perpendicular cube-gap ratios `47/53` and `53/47` are excluded in every sorted root grid. -/
theorem grid_of_image (hI : DescentImage) {g : ResearchClaims.Grid ℚ}
    (hg : ResearchClaims.SortedRootGrid g) {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (g i l ^ 3 - g i j ^ 3) / (g k j ^ 3 - g i j ^ 3) ≠ 47 / 53 ∧
      (g i l ^ 3 - g i j ^ 3) / (g k j ^ 3 - g i j ^ 3) ≠ 53 / 47 :=
  grid (descentTrivial_of_image hI) hg hik hjl

/-- Four cubes at offsets `0, 47, 53, 100` are in arithmetic proportion only on the diagonal. -/
theorem four_cubes_of_image (hI : DescentImage) (u v w z : ℚ) :
    (53 * (v ^ 3 - u ^ 3) = 47 * (w ^ 3 - u ^ 3) ∧ 100 * (v ^ 3 - u ^ 3) = 47 * (z ^ 3 - u ^ 3)) ↔
      u = v ∧ v = w ∧ w = z :=
  four_cubes (descentTrivial_of_image hI) u v w z

end OMA.SemiMagicCubes.ControlOppositeProductLocal

#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.residue_isSquare
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.exists_cube_root
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.local_obstruction
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.not_inClass_47
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.not_inClass_53
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.two_descent
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.not_inClass_six
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.descentTrivial_of_image
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.no_point_of_image
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.excluded_of_image
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.grid_of_image
#print axioms OMA.SemiMagicCubes.ControlOppositeProductLocal.four_cubes_of_image
