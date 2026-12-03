import Mathlib

/-!
# The pencil of twisted cubics on Euler's surface through the base point `(1, 0)`

Statements behind `witness_search_twisted_cubic.py` (`witness_search.md` §15).  Build from the publication repository with `lake build +WitnessTwistedCubic`.

Euler's parametrization of `a³ + b³ = c³ + d³` (`aE`, `bE`, `cE`, `dE`, as in
`WitnessTripleContact.lean`) is a quartic map of the `(p, q)` plane with the rational base point
`(1, 0)`.  The line `(p, q) = (1 + L s, s)` through it maps to a rational curve of degree 3 on the
surface, a twisted cubic; its cells `aT, bT` are quadratic and `cT, dT` cubic in `s`.

Proved here.

1. `euler_identity`: Euler's parametrization satisfies `aE³ + bE³ = cE³ + dE³`.
2. `euler_line`: on the line through `(1, 0)` with slope `1/L`, Euler's cells are `s` times the
   pencil cells: `aE (1 + L s) s = s · aT L s`, and likewise for `b`, `c`, `d`.
3. `pencil_rect`: `aT³ + bT³ = cT³ + dT³` for all rational `L, s`, so every rational point of every
   line of the pencil is a rational rectangle.
4. `pencil_trivial`: at `s = 0` the rectangle is the trivial one, `a = c` and `b = d`.
5. `pencil_example`: `L = 0`, `s = 1/4` gives, after scaling by `64/3`, the positive rectangle
   `29³ + 99³ = 60³ + 92³`.
6. `third_row_rectangle`, `third_row_grid`, `third_row_ninth`: the pencil point `L = −4/5`,
   `s = 3/7` is the rectangle `3095³ + 5505³ = 3324³ + 5426³`, whose row curve has rank 4 there
   (PARI).  A row from an extra generator gives the positive eight-cube grid of `third_row_grid`;
   its ninth value is positive and not a rational cube (`18 mod 31`), the criterion it tests.

7. `line_zero`, `family_T13`, `ninth_T13`, `degenerate_T13`, `box_T13`: over the line `L = 0` the
   lowest-genus positive lattice family (row `M₀ + M₁`, a polynomial section, column `M₀' − M₁'`)
   is an eight-cube grid at every `s ≠ 0`, with ninth value `GT s / (2s)³`.  `s = −1` is a cube point
   with repeated cells, and **no other `s` with numerator and denominator at most 40 gives a rational
   cube** (kernel reflection, `checkBoxT_40`).  `FamilyT13OpenGoal` is the exact open statement.

Not proved here (computational, `witness_search.md` §15–16): the 2-descent rank bounds at
specializations (they leave the generic rank over `Q(s)` open: no specialization is certified
injective), the genus 13 of the family, the independence of the third row (a height determinant),
and the sieves.
-/

namespace OMA.WitnessTwistedCubic

def mE (p q : ℚ) : ℚ := p ^ 2 + 3 * q ^ 2
def aE (p q : ℚ) : ℚ := 1 - (p - 3 * q) * mE p q
def bE (p q : ℚ) : ℚ := -1 + (p + 3 * q) * mE p q
def cE (p q : ℚ) : ℚ := (p + 3 * q) - mE p q ^ 2
def dE (p q : ℚ) : ℚ := -(p - 3 * q) + mE p q ^ 2

/-- The cells of the twisted cubic of slope parameter `L`, at the curve parameter `s`. -/
def aT (L s : ℚ) : ℚ := (8 - (L - 1) ^ 3) * s ^ 2 - 3 * (L - 1) ^ 2 * s - 3 * (L - 1)
def bT (L s : ℚ) : ℚ := ((L + 1) ^ 3 + 8) * s ^ 2 + 3 * (L + 1) ^ 2 * s + 3 * (L + 1)
def cT (L s : ℚ) : ℚ :=
  -(L ^ 2 + 3) ^ 2 * s ^ 3 - 4 * L * (L ^ 2 + 3) * s ^ 2 - 6 * (L ^ 2 + 1) * s - 3 * (L - 1)
def dT (L s : ℚ) : ℚ :=
  (L ^ 2 + 3) ^ 2 * s ^ 3 + 4 * L * (L ^ 2 + 3) * s ^ 2 + 6 * (L ^ 2 + 1) * s + 3 * (L + 1)

theorem euler_identity (p q : ℚ) : aE p q ^ 3 + bE p q ^ 3 = cE p q ^ 3 + dE p q ^ 3 := by
  simp only [aE, bE, cE, dE, mE]
  ring

theorem euler_line (L s : ℚ) :
    aE (1 + L * s) s = s * aT L s ∧ bE (1 + L * s) s = s * bT L s ∧
      cE (1 + L * s) s = s * cT L s ∧ dE (1 + L * s) s = s * dT L s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aE, bE, cE, dE, mE, aT, bT, cT, dT] <;> ring

theorem pencil_rect (L s : ℚ) : aT L s ^ 3 + bT L s ^ 3 = cT L s ^ 3 + dT L s ^ 3 := by
  simp only [aT, bT, cT, dT]
  ring

theorem pencil_trivial (L : ℚ) : aT L 0 = cT L 0 ∧ bT L 0 = dT L 0 := by
  simp only [aT, bT, cT, dT]
  constructor <;> ring

theorem pencil_example :
    64 / 3 * aT 0 (1 / 4) = 60 ∧ 64 / 3 * bT 0 (1 / 4) = 92 ∧ 64 / 3 * cT 0 (1 / 4) = 29 ∧
      64 / 3 * dT 0 (1 / 4) = 99 ∧ (29 : ℤ) ^ 3 + 99 ^ 3 = 60 ^ 3 + 92 ^ 3 := by
  norm_num [aT, bT, cT, dT]

/- ## An independent third row at a specialization -/

/-- The pencil point `L = −4/5`, `s = 3/7`, scaled by `4375/3`, is the rectangle
`3095³ + 5505³ = 3324³ + 5426³`. -/
theorem third_row_rectangle :
    4375 / 3 * aT (-4 / 5) (3 / 7) = 5505 ∧ 4375 / 3 * bT (-4 / 5) (3 / 7) = 3095 ∧
      4375 / 3 * cT (-4 / 5) (3 / 7) = 3324 ∧ 4375 / 3 * dT (-4 / 5) (3 / 7) = 5426 := by
  norm_num [aT, bT, cT, dT]

/-- The positive eight-cube grid `[[x₁, x₂, s], [y₂, y₁, s'], [u, u', ·]]` on that rectangle, scaled by
`38140501 = 30103 · 1267`.  Its new row `(u, u')` is a point of `Y³ − X³ = x₂³ − x₁³` independent of
`(x₁, x₂)` and `(y₂, y₁)` (height determinant 260.4, PARI; not proved here). -/
theorem third_row_grid :
    ([118044850595, 126779025324, 4973530100574, 206950358426, 209963458005, 4973627371965,
        105775108619, 116379221502] : List ℕ).Nodup ∧
      (∀ x ∈ ([118044850595, 126779025324, 4973530100574, 206950358426, 209963458005,
        4973627371965, 105775108619, 116379221502] : List ℕ), 0 < x) ∧
      (118044850595 : ℤ) = 3095 * 38140501 ∧ (126779025324 : ℤ) = 3324 * 38140501 ∧
      (206950358426 : ℤ) = 5426 * 38140501 ∧ (209963458005 : ℤ) = 5505 * 38140501 ∧
      (118044850595 : ℤ) ^ 3 + 209963458005 ^ 3 = 126779025324 ^ 3 + 206950358426 ^ 3 ∧
      (116379221502 : ℤ) ^ 3 - 105775108619 ^ 3 = 126779025324 ^ 3 - 118044850595 ^ 3 ∧
      (4973627371965 : ℤ) ^ 3 - 4973530100574 ^ 3 = 206950358426 ^ 3 - 118044850595 ^ 3 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/- Kernel certificates for non-cubes, as in `WitnessTripleContact.lean`. -/

def primesL : List ℕ :=
  [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199]

def nonCubeRes (p r : ℕ) : Bool := (List.range p).all fun x => x * x * x % p != r

def certified (v : ℤ) : Bool :=
  primesL.any fun p => (v % (p : ℤ)).toNat != 0 && nonCubeRes p (v % (p : ℤ)).toNat

theorem int_cube_of_rat_cube {M : ℤ} {r : ℚ} (h : (M : ℚ) = r ^ 3) : ∃ k : ℤ, M = k ^ 3 := by
  have hden : r.den ^ 3 = 1 := by rw [← Rat.den_pow, ← h, Rat.den_intCast]
  have h1 : r.den = 1 := by
    rcases Nat.pow_eq_one.mp hden with h1 | h1
    · exact h1
    · omega
  refine ⟨r.num, ?_⟩
  have hr : (r.num : ℚ) = r := Rat.coe_int_num_of_den_eq_one h1
  have hM : (M : ℚ) = (r.num : ℚ) ^ 3 := by rw [hr]; exact h
  exact_mod_cast hM

theorem not_rat_cube_of_zmod {p : ℕ} {M : ℤ} (hnc : ∀ x : ZMod p, x ^ 3 ≠ (M : ZMod p)) :
    ¬ ∃ r : ℚ, (M : ℚ) = r ^ 3 := by
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := int_cube_of_rat_cube hr
  exact hnc k (by push_cast; ring)

theorem certified_spec {v : ℤ} (h : certified v = true) : ¬ ∃ r : ℚ, (v : ℚ) = r ^ 3 := by
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hpv
  obtain ⟨-, hres⟩ := hpv
  have hp0 : 0 < p := by
    simp only [primesL, List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have : NeZero p := ⟨hp0.ne'⟩
  have hvp : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hvlt : v % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp0)
  apply not_rat_cube_of_zmod (p := p)
  intro x hx
  have hval := List.all_eq_true.mp hres x.val (List.mem_range.mpr (ZMod.val_lt x))
  simp only [bne_iff_ne, ne_eq] at hval
  apply hval
  have key : ((x.val * x.val * x.val : ℕ) : ZMod p) = (((v % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    have e : ((((v % (p : ℤ)).toNat : ℕ) : ℤ) : ZMod p) = ((v % (p : ℤ) : ℤ) : ZMod p) := by
      rw [Int.toNat_of_nonneg hvp]
    rw [Int.cast_natCast] at e
    rw [e, ZMod.intCast_mod, ← hx]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at key
  rw [key, Nat.mod_eq_of_lt (by omega)]

/-- The ninth value of `third_row_grid` is positive and not a rational cube (it is `18 mod 31`). -/
theorem third_row_ninth :
    0 < (105775108619 : ℤ) ^ 3 + 4973530100574 ^ 3 - 118044850595 ^ 3 ∧
      ¬ ∃ r : ℚ, ((((105775108619 : ℤ) ^ 3 + 4973530100574 ^ 3 - 118044850595 ^ 3 : ℤ)) : ℚ) = r ^ 3 :=
  ⟨by norm_num, certified_spec (by decide +kernel)⟩

/- ## The genus-13 family on the line `L = 0` and its bounded exclusion -/

/-- The cells of the line `L = 0`, divided by 3. -/
def a0 (s : ℚ) : ℚ := 3 * s ^ 2 - s + 1
def b0 (s : ℚ) : ℚ := 3 * s ^ 2 + s + 1
def c0 (s : ℚ) : ℚ := -3 * s ^ 3 - 2 * s + 1
def d0 (s : ℚ) : ℚ := 3 * s ^ 3 + 2 * s + 1

theorem line_zero (s : ℚ) :
    aT 0 s = 3 * a0 s ∧ bT 0 s = 3 * b0 s ∧ cT 0 s = 3 * c0 s ∧ dT 0 s = 3 * d0 s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aT, bT, cT, dT, a0, b0, c0, d0] <;> ring

/-- The row `M₀ + M₁` of the curve `Y³ − X³ = c0³ − a0³`, a polynomial section. -/
def uX (s : ℚ) : ℚ := -3 / 2 * s ^ 4 - 3 / 2 * s ^ 2 + 2 * s + 1 / 2
def uY (s : ℚ) : ℚ := -3 / 2 * s ^ 4 - 3 / 2 * s ^ 2 - 2 * s + 1 / 2
/-- The column `M₀' − M₁'` of the curve `Y³ − X³ = d0³ − a0³` is `(vX/s, vY/s)`. -/
def vX (s : ℚ) : ℚ := -3 * s ^ 4 - 2 * s ^ 2 - 1
def vY (s : ℚ) : ℚ := -2 * s ^ 2 - 1

theorem rect0 (s : ℚ) : a0 s ^ 3 + b0 s ^ 3 = c0 s ^ 3 + d0 s ^ 3 := by
  simp only [a0, b0, c0, d0]
  ring

theorem row_sum0 (s : ℚ) : uY s ^ 3 - uX s ^ 3 = c0 s ^ 3 - a0 s ^ 3 := by
  simp only [uX, uY, a0, c0]
  ring

theorem col_diff0 (s : ℚ) : vY s ^ 3 - vX s ^ 3 = (d0 s ^ 3 - a0 s ^ 3) * s ^ 3 := by
  simp only [vX, vY, a0, d0]
  ring

/-- **The genus-13 family** `(M₀ + M₁; M₀' − M₁')` over `L = 0`: for every rational `s ≠ 0` the grid
`[[a0, c0, vX/s], [d0, b0, vY/s], [uX, uY, ·]]` is additive. -/
theorem family_T13 (s : ℚ) (hs : s ≠ 0) :
    a0 s ^ 3 + b0 s ^ 3 = c0 s ^ 3 + d0 s ^ 3 ∧ uY s ^ 3 - uX s ^ 3 = c0 s ^ 3 - a0 s ^ 3 ∧
      (vY s / s) ^ 3 - (vX s / s) ^ 3 = d0 s ^ 3 - a0 s ^ 3 := by
  refine ⟨rect0 s, row_sum0 s, ?_⟩
  rw [div_pow, div_pow, div_sub_div_same, div_eq_iff (pow_ne_zero 3 hs)]
  exact col_diff0 s

def UT (s : ℚ) : ℚ := -3 * s ^ 4 - 3 * s ^ 2 + 4 * s + 1
def GT (s : ℚ) : ℚ := (s * UT s) ^ 3 + (2 * vX s) ^ 3 - (2 * s * a0 s) ^ 3

theorem ninth_T13 (s : ℚ) (hs : s ≠ 0) :
    uX s ^ 3 + (vX s / s) ^ 3 - a0 s ^ 3 = GT s / (2 * s) ^ 3 := by
  simp only [GT, UT, uX, vX, a0]
  field_simp
  ring

/-- `s = −1` is a cube point with repeated cells: `c0 = vX/s`, `b0 = vY/s`, ninth value `(−1/2)³`. -/
theorem degenerate_T13 :
    c0 (-1) = vX (-1) / (-1) ∧ b0 (-1) = vY (-1) / (-1) ∧
      uX (-1) ^ 3 + (vX (-1) / (-1)) ^ 3 - a0 (-1) ^ 3 = (-1 / 2) ^ 3 := by
  norm_num [c0, vX, b0, vY, uX, a0]

def UTh (m n : ℤ) : ℤ := -3 * m ^ 4 - 3 * m ^ 2 * n ^ 2 + 4 * m * n ^ 3 + n ^ 4
def vXh (m n : ℤ) : ℤ := -3 * m ^ 4 - 2 * m ^ 2 * n ^ 2 - n ^ 4
def a0h (m n : ℤ) : ℤ := 3 * m ^ 2 - m * n + n ^ 2
def GTh (m n : ℤ) : ℤ := (m * UTh m n) ^ 3 + (2 * n * vXh m n) ^ 3 - (2 * m * n ^ 2 * a0h m n) ^ 3

theorem GT_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) : GT ((m : ℚ) / n) * (n : ℚ) ^ 15 = (GTh m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [GT, UT, vX, a0, GTh, UTh, vXh, a0h]
  push_cast
  field_simp

/-- The ninth value at `m/n` is a cube iff `GTh m n` is. -/
def checkBoxT (H : ℕ) : Bool :=
  (List.range (2 * H + 1)).all fun i => (List.range H).all fun j =>
    (Int.gcd ((i : ℤ) - H) ((j : ℤ) + 1) != 1) || ((i : ℤ) - H == 0) ||
      (((i : ℤ) - H == -1) && ((j : ℤ) + 1 == 1)) || certified (GTh ((i : ℤ) - H) ((j : ℤ) + 1))

theorem checkBoxT_40 : checkBoxT 40 = true := by decide +kernel

lemma gcd_num_den (t : ℚ) : Int.gcd t.num t.den = 1 := by
  simpa [Int.gcd, Int.natAbs_natCast] using t.reduced

/-- **Bounded exclusion on the genus-13 family over `L = 0`.** For every rational `s ≠ 0, −1` whose
numerator and denominator are at most 40 in absolute value, the ninth value of `family_T13` is not
a rational cube (1,957 points; `s = 0` is the pole of the column, `s = −1` is `degenerate_T13`). -/
theorem box_T13 (s : ℚ) (hs : s ≠ 0) (h1 : s ≠ -1) (hnum : s.num.natAbs ≤ 40) (hden : s.den ≤ 40) :
    ¬ ∃ Z : ℚ, uX s ^ 3 + (vX s / s) ^ 3 - a0 s ^ 3 = Z ^ 3 := by
  rintro ⟨Z, hZ⟩
  rw [ninth_T13 s hs, div_eq_iff (pow_ne_zero 3 (mul_ne_zero two_ne_zero hs))] at hZ
  have hn := s.den_pos
  have hrow := List.all_eq_true.mp checkBoxT_40 (s.num + 40).toNat
    (List.mem_range.mpr (by omega))
  have hcell := List.all_eq_true.mp hrow (s.den - 1) (List.mem_range.mpr (by omega))
  have e1 : (((s.num + 40).toNat : ℕ) : ℤ) - (40 : ℕ) = s.num := by omega
  have e2 : (((s.den - 1 : ℕ) : ℕ) : ℤ) + 1 = (s.den : ℤ) := by omega
  simp only [e1, e2, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcell
  rcases hcell with ((hg | h0) | ⟨hm1, hd1⟩) | hc
  · exact hg (gcd_num_den s)
  · exact hs (Rat.num_eq_zero.mp h0)
  · apply h1
    have hd : s.den = 1 := by exact_mod_cast hd1
    have h := Rat.num_div_den s
    rw [hm1, hd] at h
    norm_num at h
    linarith
  · apply certified_spec hc
    have hhom := GT_hom s.num s.den_nz
    rw [Rat.num_div_den] at hhom
    refine ⟨Z * (2 * s) * (s.den : ℚ) ^ 5, ?_⟩
    rw [← hhom, hZ]
    ring

/-- **Exact open goal** (not proved): the genus-13 family over `L = 0` has no rational point with
`s ≠ 0, −1`. -/
def FamilyT13OpenGoal : Prop :=
  ∀ s : ℚ, s ≠ 0 → s ≠ -1 → ¬ ∃ Z : ℚ, uX s ^ 3 + (vX s / s) ^ 3 - a0 s ^ 3 = Z ^ 3

end OMA.WitnessTwistedCubic

#print axioms OMA.WitnessTwistedCubic.euler_identity
#print axioms OMA.WitnessTwistedCubic.euler_line
#print axioms OMA.WitnessTwistedCubic.pencil_rect
#print axioms OMA.WitnessTwistedCubic.pencil_trivial
#print axioms OMA.WitnessTwistedCubic.pencil_example
#print axioms OMA.WitnessTwistedCubic.third_row_rectangle
#print axioms OMA.WitnessTwistedCubic.third_row_grid
#print axioms OMA.WitnessTwistedCubic.third_row_ninth
#print axioms OMA.WitnessTwistedCubic.line_zero
#print axioms OMA.WitnessTwistedCubic.family_T13
#print axioms OMA.WitnessTwistedCubic.ninth_T13
#print axioms OMA.WitnessTwistedCubic.degenerate_T13
#print axioms OMA.WitnessTwistedCubic.GT_hom
#print axioms OMA.WitnessTwistedCubic.box_T13
