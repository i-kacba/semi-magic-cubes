import WholeSquareShiftRank

/-! Finite reduction certificates and the affine cube filter for the fixed 3367 shift. -/
namespace OMA.SemiMagicCubes.Fixed3367Rank

open WholeSquareShiftCurve CubeProgressions

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private def red (p : ℕ) [Fact p.Prime] (n : ℤ) (d : ℕ) : ZMod p :=
  (n : ZMod p) / (d : ZMod p)

private def κ (p : ℕ) [Fact p.Prime] (h : ℤ) : ZMod p := 4 * (35929 - (h : ZMod p)) / (h : ZMod p)

private def cubic (p : ℕ) [Fact p.Prime] (h : ℤ) (x : ZMod p) : ZMod p := x^3 + (3*x - κ p h)^2

private def place (p : ℕ) (h : ℤ) (τ : ZMod p) : Prop :=
  p.Prime ∧ (6 * (h : ZMod p) * 35929 * (35929-(h : ZMod p)) ≠ 0) ∧ τ^3 = (h : ZMod p)

private def image (p : ℕ) [Fact p.Prime] (h t : ℤ) (τ u : ZMod p) : ZMod p × ZMod p :=
  (κ p h * τ*u/(u+τ)^2, κ p h * (2*(t : ZMod p)+(h : ZMod p)-u^3)/(u+τ)^3)

private def reciprocalImage (p : ℕ) [Fact p.Prime] (h t : ℤ) (τ w : ZMod p) : ZMod p × ZMod p :=
  (κ p h * τ*w/(1+τ*w)^2, κ p h * ((2*(t : ZMod p)+(h : ZMod p))*w^3-1)/(1+τ*w)^3)

private def IsSquareMod (p : ℕ) (a : ZMod p) : Prop := ∃ x : ZMod p, x^2 = a

private def witness {p : ℕ} [Fact p.Prime] (h : ℤ) (r : ZMod p) : Prop :=
  (∀ x : ZMod p, cubic p h x = 0 ↔ x = r) ∧
  (3*r^2 + 18*r - 6*κ p h ≠ 0)

/-- The two quadratic characters on the first extreme. -/
theorem first_finite_certificates :
    place 5 721 1 ∧ (∀ x : ZMod 5, cubic 5 721 x ≠ 0) ∧
    place 17 721 14 ∧ witness 721 (2 : ZMod 17) ∧
    (red 17 6 11 + 14) ≠ 0 ∧
    (1+14*(red 17 17 120) : ZMod 17) ≠ 0 ∧
    image 17 721 8 14 (red 17 6 11) = (8,1) ∧
    reciprocalImage 17 721 3375 14 (red 17 17 120) = (0,14) ∧
    ¬ IsSquareMod 17 (8-2) ∧ IsSquareMod 17 (0-2) ∧
    place 23 721 2 ∧ witness 721 (5 : ZMod 23) ∧
    (red 23 6 11 + 2) ≠ 0 ∧ (red 23 120 17 + 2) ≠ 0 ∧
    image 23 721 8 2 (red 23 6 11) = (19,3) ∧ image 23 721 3375 2 (red 23 120 17) = (4,2) ∧
    ¬ IsSquareMod 23 (19-5) ∧ ¬ IsSquareMod 23 (4-5) := by
  unfold place witness IsSquareMod
  decide +kernel

/-- The first point at five is the 2-torsion point, so its Kummer value is
    the cubic derivative at the unique root, instead of an abscissa difference. -/
theorem reflected_finite_certificates :
    place 11 35208 2 ∧ (∀ x : ZMod 11, cubic 11 35208 x ≠ 0) ∧
    place 5 35208 2 ∧ witness 35208 (4 : ZMod 5) ∧
    (red 5 (-297) 2 + 2) ≠ 0 ∧ (1+2*(red 5 (-15) 544) : ZMod 5) ≠ 0 ∧
    image 5 35208 (-35937) 2 (red 5 (-297) 2) = (4,0) ∧
    reciprocalImage 5 35208 (-39304) 2 (red 5 (-15) 544) = (0,2) ∧
    ¬ IsSquareMod 5 (3*4^2 + 18*4 - 6*κ 5 35208) ∧ IsSquareMod 5 (0-4) ∧
    place 41 35208 35 ∧ witness 35208 (8 : ZMod 41) ∧
    (red 41 (-297) 2 + 35) ≠ 0 ∧ (red 41 (-544) 15 + 35) ≠ 0 ∧
    image 41 35208 (-35937) 35 (red 41 (-297) 2) = (34,6) ∧
    image 41 35208 (-39304) 35 (red 41 (-544) 15) = (14,22) ∧
    ¬ IsSquareMod 41 (34-8) ∧ ¬ IsSquareMod 41 (14-8) := by
  unfold place witness IsSquareMod
  decide +kernel

/-- Two mod-2 characters with these rows detect both coefficients independently. -/
theorem no_nonzero_relation_mod_two : ∀ a b : ZMod 2, a = 0 → a+b = 0 → a = 0 ∧ b = 0 := by
  decide +kernel

/-- Given the two cube-class conditions on the numerator factors from the
    dual `(3,3)` Kummer map, the denominator factor is also a cube. -/
theorem all_cubes_iff_kummer {h k t u : ℚ} (ht : t ≠ 0)
    (hy : t+h ≠ 0) (hq : QuotientAt h k t u) :
    (CubeValue t ∧ CubeValue (t+h) ∧ CubeValue (t+k)) ↔
    (CubeValue t ∧ CubeValue (t+h)) := by
  constructor
  · rintro ⟨a,b,_⟩
    exact ⟨a,b⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨⟨a,ha⟩,⟨b,hb⟩,⟨a*b/u,?_⟩⟩
    unfold QuotientAt at hq
    have hu : u ≠ 0 := by
      intro H
      apply mul_ne_zero ht hy
      calc
        t*(t+h) = u^3*(t+k) := hq
        _ = 0 := by simp [H]
    rw [div_pow, mul_pow, ha, hb]
    exact (div_eq_iff (pow_ne_zero 3 hu)).mpr (by simpa [mul_comm] using hq)

/-- The elliptic image's 3-isogeny function records the middle cube class over
    the pure cubic field. The transport of cube classes is external. -/
theorem elliptic_kummer_identity {F : Type*} [Field F] {h t v u b τ : F}
    (hτ : τ^3 = h) (hv : v = 2*t+h-u^3) (hd : u+τ ≠ 0) :
    b*v/(u+τ)^3 - 3*(b*τ*u/(u+τ)^2) + b = 2*b*(t+h)/(u+τ)^3 := by
  field_simp [hd]
  rw [hv, ← hτ]
  ring

/-- The order-three endomorphism generates a commutative subring. In that
subring the skew element defining the twist isogeny squares to minus three. -/
theorem twist_isogeny_square {R : Type*} [CommRing R] {ρ : R}
    (h : ρ^2 + ρ + 1 = 0) : (ρ-ρ^2)^2 = -3 := by
  linear_combination (ρ^2 - 3*ρ + 3)*h

/-- The two tangent-type expressions in the `(3,3)` descent come from
    the two cubic decompositions of the sextic at its marked points. -/
theorem kummer_decompositions {h k u v : ℚ} (hv : Sextic h k u v) :
    v^2 - (u^3-h)^2 = 4*k*u^3 ∧ v^2 - (u^3+h)^2 = 4*(k-h)*u^3 := by
  unfold Sextic at hv
  constructor <;> linear_combination hv

#print axioms first_finite_certificates
#print axioms reflected_finite_certificates
#print axioms no_nonzero_relation_mod_two
#print axioms all_cubes_iff_kummer
#print axioms elliptic_kummer_identity
#print axioms twist_isogeny_square
#print axioms kummer_decompositions

end OMA.SemiMagicCubes.Fixed3367Rank
