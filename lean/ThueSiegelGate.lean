import Mathlib.Tactic

/-! The Thue–Siegel uniqueness gate is closed on every pair of columns.

Rows with cube values `x³ < y³ < z³` in one column have gaps `d = y³ - x³` and
`h = z³ - y³`, and `(d + h) y³ - d z³ = h x³`. After division by a common divisor `g`
this is `a Y³ - b Z³ = c` with `a = (d+h)/g`, `b = d/g`, `c = h x³/g`. Siegel's
uniqueness criterion for `0 < |a Y³ - b Z³| ≤ c` requires `a b ≥ 314928 c⁸`, and the
height criteria of Mueller–Schmidt type require `c ≤ a^(2/3 - ρ)`. Two distinct columns
on the same gaps force `(a b)² < c³` and `a² < c³` at the larger column, at the common
integer scale.

Siegel's criterion counts primitive solutions. Dividing a column's pair `(y, z)` by
`u = gcd(y, z)` divides its value by `u³`. With the reduced value the criterion can hold
only if `u⁹ > 314928² c¹³`, so `u ≥ 17`. That range is not excluded here. -/
namespace OMA.SemiMagicCubes.ThueSiegelGate

/-- The linear relation between the three cubes of one column. -/
theorem column_relation (x y z d h : ℤ) (h1 : y ^ 3 = x ^ 3 + d) (h2 : z ^ 3 = y ^ 3 + h) :
    (d + h) * y ^ 3 - d * z ^ 3 = h * x ^ 3 := by
  rw [h2, h1]; ring

/-- Cube spacing: the larger of two columns on one gap has `3 y² < x'³`. -/
theorem column_spacing (x y x' y' d : ℕ) (hxx : x < x')
    (h1 : y ^ 3 = x ^ 3 + d) (h1' : y' ^ 3 = x' ^ 3 + d) : 3 * y ^ 2 + 1 ≤ x' ^ 3 := by
  have hxc : x ^ 3 < x' ^ 3 := Nat.pow_lt_pow_left hxx (by norm_num)
  have hyc : y ^ 3 < y' ^ 3 := by linarith
  have hy : y < y' := by
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.pow_le_pow_left hcon 3
    linarith
  have hy1 : (y + 1) ^ 3 ≤ y' ^ 3 := Nat.pow_le_pow_left hy 3
  have e1 : (y + 1) ^ 3 = y ^ 3 + 3 * y ^ 2 + 3 * y + 1 := by ring
  rw [e1] at hy1
  linarith [Nat.zero_le (x ^ 3)]

/-- A positive gap above a cube `y³` is larger than `3 y²`. -/
theorem gap_spacing (y z h : ℕ) (hh : 0 < h) (h2 : z ^ 3 = y ^ 3 + h) : 3 * y ^ 2 + 1 ≤ h := by
  have hyc : y ^ 3 < z ^ 3 := by linarith
  have hy : y < z := by
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.pow_le_pow_left hcon 3
    linarith
  have hy1 : (y + 1) ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left hy 3
  have e1 : (y + 1) ^ 3 = y ^ 3 + 3 * y ^ 2 + 3 * y + 1 := by ring
  rw [e1] at hy1
  linarith

/-- The gate inequality fails in the strong form `(a b)² < c³`, written without
    denominators and before division by a common divisor. -/
theorem gate_closed (x y z x' y' d h : ℕ) (hx : 0 < x) (hxx : x < x') (hh : 0 < h)
    (h1 : y ^ 3 = x ^ 3 + d) (h2 : z ^ 3 = y ^ 3 + h) (h1' : y' ^ 3 = x' ^ 3 + d) :
    d ^ 2 * (d + h) ^ 2 < h ^ 3 * x' ^ 9 := by
  have hA : 3 * y ^ 2 ≤ x' ^ 3 := by
    have := column_spacing x y x' y' d hxx h1 h1'
    linarith
  have hH : 3 * y ^ 2 ≤ h := by
    have := gap_spacing y z h hh h2
    linarith
  have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx
  have hyd : d + 1 ≤ y ^ 3 := by linarith
  have t1 : (d + 1) ^ 2 ≤ (y ^ 3) ^ 2 := Nat.pow_le_pow_left hyd 2
  have e2 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
  have e3 : (y ^ 3) ^ 2 = y ^ 6 := by ring
  rw [e2, e3] at t1
  have hd6 : d ^ 2 + 1 ≤ y ^ 6 := by linarith
  have e4 : (3 * y ^ 2) ^ 3 = 27 * y ^ 6 := by ring
  have t2 : (3 * y ^ 2) ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left hH 3
  rw [e4] at t2
  have t3 : (3 * y ^ 2) ^ 3 ≤ (x' ^ 3) ^ 3 := Nat.pow_le_pow_left hA 3
  have e5 : (x' ^ 3) ^ 3 = x' ^ 9 := by ring
  rw [e4, e5] at t3
  have G1 : 27 * (d ^ 2 + 1) ≤ h ^ 3 := by linarith
  have G2 : 27 * (d ^ 2 + 1) ≤ x' ^ 9 := by linarith
  have h2le : h ^ 2 ≤ h ^ 3 := Nat.pow_le_pow_right hh (by norm_num)
  have F1 : 729 * (d ^ 2 + 1) ^ 2 ≤ h ^ 3 * x' ^ 9 := by
    have e : 729 * (d ^ 2 + 1) ^ 2 = 27 * (d ^ 2 + 1) * (27 * (d ^ 2 + 1)) := by ring
    rw [e]
    exact Nat.mul_le_mul G1 G2
  have F2 : 27 * (d ^ 2 + 1) * h ^ 2 ≤ h ^ 3 * x' ^ 9 := by
    have e : 27 * (d ^ 2 + 1) * h ^ 2 = h ^ 2 * (27 * (d ^ 2 + 1)) := by ring
    rw [e]
    exact Nat.mul_le_mul h2le G2
  have key : (d : ℤ) ^ 2 * ((d : ℤ) + h) ^ 2 < (h : ℤ) ^ 3 * (x' : ℤ) ^ 9 := by
    have F1' : (729 : ℤ) * ((d : ℤ) ^ 2 + 1) ^ 2 ≤ (h : ℤ) ^ 3 * (x' : ℤ) ^ 9 := by
      exact_mod_cast F1
    have F2' : (27 : ℤ) * ((d : ℤ) ^ 2 + 1) * (h : ℤ) ^ 2 ≤ (h : ℤ) ^ 3 * (x' : ℤ) ^ 9 := by
      exact_mod_cast F2
    nlinarith [mul_nonneg (sq_nonneg (d : ℤ)) (sq_nonneg ((d : ℤ) - h)),
      sq_nonneg ((d : ℤ) ^ 2), sq_nonneg (d : ℤ), sq_nonneg ((d : ℤ) * h), sq_nonneg (h : ℤ)]
  exact_mod_cast key

/-- The height gate fails: `a² < c³` for every common divisor `g ≤ h`, cleared of
    denominators. Here `a = (d+h)/g` is the larger coefficient and `c = h x'³/g`. -/
theorem height_gate_closed (x y x' y' d h g : ℕ) (hx : 0 < x) (hxx : x < x') (hh : 0 < h)
    (hg : g ≤ h) (h1 : y ^ 3 = x ^ 3 + d) (h1' : y' ^ 3 = x' ^ 3 + d) :
    g * (d + h) ^ 2 < h ^ 3 * x' ^ 9 := by
  have hA : 3 * y ^ 2 ≤ x' ^ 3 := by
    have := column_spacing x y x' y' d hxx h1 h1'
    linarith
  have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx
  have hyd : d + 1 ≤ y ^ 3 := by linarith
  have t1 : (d + 1) ^ 2 ≤ (y ^ 3) ^ 2 := Nat.pow_le_pow_left hyd 2
  have e2 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
  have e3 : (y ^ 3) ^ 2 = y ^ 6 := by ring
  rw [e2, e3] at t1
  have e4 : (3 * y ^ 2) ^ 3 = 27 * y ^ 6 := by ring
  have t3 : (3 * y ^ 2) ^ 3 ≤ (x' ^ 3) ^ 3 := Nat.pow_le_pow_left hA 3
  have e5 : (x' ^ 3) ^ 3 = x' ^ 9 := by ring
  rw [e4, e5] at t3
  have G2 : 27 * (d ^ 2 + 1) ≤ x' ^ 9 := by linarith
  have hh2 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have F : h ^ 2 * (27 * (d ^ 2 + 1)) ≤ h ^ 2 * x' ^ 9 := Nat.mul_le_mul_left _ G2
  have key : ((d : ℤ) + h) ^ 2 < (h : ℤ) ^ 2 * (x' : ℤ) ^ 9 := by
    have F' : (h : ℤ) ^ 2 * (27 * ((d : ℤ) ^ 2 + 1)) ≤ (h : ℤ) ^ 2 * (x' : ℤ) ^ 9 := by
      exact_mod_cast F
    have hh2' : (1 : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hh2
    nlinarith [sq_nonneg ((d : ℤ) - h), sq_nonneg (d : ℤ),
      mul_nonneg (sq_nonneg (d : ℤ)) (sub_nonneg.mpr hh2')]
  have key' : (d + h) ^ 2 < h ^ 2 * x' ^ 9 := by exact_mod_cast key
  have step1 : g * (d + h) ^ 2 ≤ h * (d + h) ^ 2 := Nat.mul_le_mul_right _ hg
  have step2 : h * (d + h) ^ 2 < h * (h ^ 2 * x' ^ 9) := Nat.mul_lt_mul_of_pos_left key' hh
  have e6 : h * (h ^ 2 * x' ^ 9) = h ^ 3 * x' ^ 9 := by ring
  rw [e6] at step2
  linarith

/-- Siegel's hypothesis `a b ≥ 314928 c⁸` fails for every common divisor `g ≤ h`:
    cleared of denominators it would read `314928 h⁸ x'²⁴ ≤ d (d + h) g⁶`. -/
theorem siegel_gate_fails (x y z x' y' d h g : ℕ) (hx : 0 < x) (hxx : x < x') (hh : 0 < h)
    (hg : g ≤ h)
    (h1 : y ^ 3 = x ^ 3 + d) (h2 : z ^ 3 = y ^ 3 + h) (h1' : y' ^ 3 = x' ^ 3 + d) :
    d * (d + h) * g ^ 6 < 314928 * h ^ 8 * x' ^ 24 := by
  have gate := gate_closed x y z x' y' d h hx hxx hh h1 h2 h1'
  have hx' : 1 ≤ x' := by omega
  have hpow : x' ^ 9 ≤ x' ^ 48 := Nat.pow_le_pow_right hx' (by norm_num)
  have hpow' : h ^ 3 ≤ h ^ 4 := Nat.pow_le_pow_right hh (by norm_num)
  have big : h ^ 3 * x' ^ 9 ≤ h ^ 4 * x' ^ 48 := Nat.mul_le_mul hpow' hpow
  have small : d * (d + h) < h ^ 2 * x' ^ 24 := by
    by_contra hcon
    rw [not_lt] at hcon
    have sq := Nat.pow_le_pow_left hcon 2
    have e1 : (h ^ 2 * x' ^ 24) ^ 2 = h ^ 4 * x' ^ 48 := by ring
    have e2 : (d * (d + h)) ^ 2 = d ^ 2 * (d + h) ^ 2 := by ring
    rw [e1, e2] at sq
    linarith
  have g6 : g ^ 6 ≤ h ^ 6 := Nat.pow_le_pow_left hg 6
  have h6 : 0 < h ^ 6 := pow_pos hh 6
  have step1 : d * (d + h) * g ^ 6 ≤ d * (d + h) * h ^ 6 := Nat.mul_le_mul_left _ g6
  have step2 : d * (d + h) * h ^ 6 < h ^ 2 * x' ^ 24 * h ^ 6 := mul_lt_mul_of_pos_right small h6
  have e3 : h ^ 2 * x' ^ 24 * h ^ 6 = h ^ 8 * x' ^ 24 := by ring
  rw [e3] at step2
  have pos : 0 ≤ h ^ 8 * x' ^ 24 := Nat.zero_le _
  linarith

/-- Primitive reduction of one column: dividing `(y, z)` by a common factor `u` divides
    the value of the form by `u³`. -/
theorem reduced_value (x u Y Z d h : ℤ) (h1 : (u * Y) ^ 3 = x ^ 3 + d)
    (h2 : (u * Z) ^ 3 = (u * Y) ^ 3 + h) :
    u ^ 3 * ((d + h) * Y ^ 3 - d * Z ^ 3) = h * x ^ 3 := by
  have e : u ^ 3 * ((d + h) * Y ^ 3 - d * Z ^ 3)
      = (d + h) * (u * Y) ^ 3 - d * (u * Z) ^ 3 := by ring
  rw [e, h2, h1]; ring

/-- After primitive reduction at the larger column, Siegel's hypothesis
    `a b ≥ 314928 c⁸` forces a large common factor. Here `c` is the reduced value,
    `u³ (g c) = h x'³`, and the hypothesis is written as `314928 c⁸ g² ≤ d (d + h)`. -/
theorem reduced_gate_needs_factor (x y z x' y' d h g c u : ℕ) (hx : 0 < x) (hxx : x < x')
    (hh : 0 < h) (hgpos : 0 < g)
    (h1 : y ^ 3 = x ^ 3 + d) (h2 : z ^ 3 = y ^ 3 + h) (h1' : y' ^ 3 = x' ^ 3 + d)
    (hred : u ^ 3 * (g * c) = h * x' ^ 3)
    (hgate : 314928 * c ^ 8 * g ^ 2 ≤ d * (d + h)) :
    314928 ^ 2 * c ^ 13 * g < u ^ 9 := by
  have gate := gate_closed x y z x' y' d h hx hxx hh h1 h2 h1'
  have hx' : 0 < x' := by omega
  have hpos : 0 < h * x' ^ 3 := Nat.mul_pos hh (pow_pos hx' 3)
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hred; simp at hred; omega
    · exact h0
  have sq := Nat.pow_le_pow_left hgate 2
  have e1 : (314928 * c ^ 8 * g ^ 2) ^ 2 = 314928 ^ 2 * c ^ 13 * g * (g ^ 3 * c ^ 3) := by ring
  have e2 : (d * (d + h)) ^ 2 = d ^ 2 * (d + h) ^ 2 := by ring
  have e3 : h ^ 3 * x' ^ 9 = (h * x' ^ 3) ^ 3 := by ring
  have e4 : (u ^ 3 * (g * c)) ^ 3 = u ^ 9 * (g ^ 3 * c ^ 3) := by ring
  rw [e1, e2] at sq
  rw [e3, ← hred, e4] at gate
  have fpos : 0 < g ^ 3 * c ^ 3 := Nat.mul_pos (pow_pos hgpos 3) (pow_pos hcpos 3)
  have lt : 314928 ^ 2 * c ^ 13 * g * (g ^ 3 * c ^ 3) < u ^ 9 * (g ^ 3 * c ^ 3) :=
    lt_of_le_of_lt sq gate
  exact Nat.lt_of_mul_lt_mul_right lt

/-- In particular the common factor of the larger column's pair is at least 17. -/
theorem reduced_gate_needs_seventeen (x y z x' y' d h g c u : ℕ) (hx : 0 < x) (hxx : x < x')
    (hh : 0 < h) (hgpos : 0 < g)
    (h1 : y ^ 3 = x ^ 3 + d) (h2 : z ^ 3 = y ^ 3 + h) (h1' : y' ^ 3 = x' ^ 3 + d)
    (hred : u ^ 3 * (g * c) = h * x' ^ 3)
    (hgate : 314928 * c ^ 8 * g ^ 2 ≤ d * (d + h)) :
    17 ≤ u := by
  have key := reduced_gate_needs_factor x y z x' y' d h g c u hx hxx hh hgpos h1 h2 h1' hred hgate
  have hx' : 0 < x' := by omega
  have hpos : 0 < h * x' ^ 3 := Nat.mul_pos hh (pow_pos hx' 3)
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hred; simp at hred; omega
    · exact h0
  have c13 : 1 ≤ c ^ 13 := Nat.one_le_pow _ _ hcpos
  have low : 314928 ^ 2 * 1 * 1 ≤ 314928 ^ 2 * c ^ 13 * g :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ c13) hgpos
  by_contra hcon
  rw [not_le] at hcon
  have hu : u ≤ 16 := by omega
  have u9 : u ^ 9 ≤ 16 ^ 9 := Nat.pow_le_pow_left hu 9
  have chain : 314928 ^ 2 * 1 * 1 < 16 ^ 9 := lt_of_lt_of_le (lt_of_le_of_lt low key) u9
  norm_num at chain

/-- The gate is open for a single column. The column `(1, 15, 30)` has gaps
    `d = 3374 = 7 · 482` and `h = 23625 = 7 · 3375`, reduced pair `(1, 2)`, reduced
    value `1`, and `3857 · 482 ≥ 314928`. -/
theorem single_column_gate_open :
    (15 : ℕ) ^ 3 = 1 ^ 3 + 3374 ∧ (30 : ℕ) ^ 3 = 15 ^ 3 + 23625
      ∧ (3374 : ℕ) = 7 * 482 ∧ (3374 : ℕ) + 23625 = 7 * 3857
      ∧ (3857 : ℤ) * 1 ^ 3 - 482 * 2 ^ 3 = 1 ∧ (314928 : ℕ) * 1 ^ 8 ≤ 3857 * 482 := by
  norm_num

end OMA.SemiMagicCubes.ThueSiegelGate

#print axioms OMA.SemiMagicCubes.ThueSiegelGate.column_relation
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.column_spacing
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.gap_spacing
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.gate_closed
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.height_gate_closed
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.siegel_gate_fails
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.reduced_value
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.reduced_gate_needs_factor
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.reduced_gate_needs_seventeen
#print axioms OMA.SemiMagicCubes.ThueSiegelGate.single_column_gate_open
