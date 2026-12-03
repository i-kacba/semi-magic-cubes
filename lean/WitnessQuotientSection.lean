import Mathlib

/-!
# The corner family modulo transposition: branch form, section and lift

Statements behind `witness_search_quotient_plane.py`, `witness_search_quotient_sections.py` and
`witness_search_quotient_mw.py` (see `witness_search.md` §8 and §12).  Build from the publication repository with `lake build +WitnessQuotientSection`.

Proved here, for every rational rectangle `a³ + b³ = c³ + d³` with `e = c + d`:

1. `corner_ninth_quotient`: the corner construction has ninth value `M(a, b, e) / ((a + b)³ − e³)³`,
   where `M` is an explicit form of degree 12.  The construction takes the new row `M₀ − M₁` on
   `Y³ − X³ = c³ − a³` and the new column `M₀' − M₁'` on `Y³ − X³ = d³ − a³`, both as chords.  So
   whether the ninth value is a cube depends only on `(a : b : e)`, the rectangle up to transposition.
   The proof is a certificate: an explicit polynomial `q` times the rectangle relation.
2. `lift_square`: `3e(4a³ + 4b³ − e³) = (3e(c − d))²`.  Conversely `c, d` are the roots of
   `X² − eX + (e³ − a³ − b³)/(3e)`, so a point `(a : b : e)` comes from a rational rectangle exactly
   when this form is a rational square.
3. `section_cube`: `M(a, a, e) = −(a(2a − e)(4a² + 2ae + e²))³`.  So on every ellipse fiber
   `a + b = μe`, the quotient cubic `Z³ = M` has the rational point `a = b`.  This is the origin of
   the chord-tangent law used by `witness_search_quotient_mw.py`.
4. `lift_converse`, `lift_pos_iff`, `lift_nine_cubes`: the exact converse of `lift_square`.
   - For `e ≠ 0`, a square `3e(4a³ + 4b³ − e³) = r²` gives rational `c, d` with `c + d = e` and
     `c³ + d³ = a³ + b³`.
   - For `e > 0`, both `c, d` are positive iff `a³ + b³ < e³`.
   - If moreover `M(a, b, e) = Z³` and `(a + b)³ ≠ e³`, the corner grid of `(a, b, c, d)` has nine
     rational cubes.
5. `chord_swap`, `sign_choices_cells`, `sign_choices_ninth`: the four sign choices
   `(±(M₀ − M₁), ±(M₀' − M₁'))` of the corner construction are one family.
   - The mixed choices at `(c, d, a, b)` and `(d, c, b, a)` are the (+, +) grid of `(a, b, c, d)`
     with its first two columns, respectively rows, swapped.  The (−, −) choice at `(b, a, d, c)`
     swaps both.  The ninth value is unchanged.
   - In particular the mixed-sign charts with involution `a ↔ b` and quotient `(c : d : a + b)` are
     the same-sign charts of §8 relabelled (fiber `μ` ↦ `1/μ`).
-/

namespace OMA.WitnessQuotientSection

/-- Chord parameter and third-point ordinate on `Y³ − X³ = D` (as in `WitnessTripleContact.lean`). -/
def chordLam (x1 y1 x2 y2 : ℚ) : ℚ :=
  3 * (y1 ^ 2 * (y2 - y1) - x1 ^ 2 * (x2 - x1)) / ((y2 - y1) ^ 3 - (x2 - x1) ^ 3)

def chordY (x1 y1 x2 y2 : ℚ) : ℚ := y1 + chordLam x1 y1 x2 y2 * (y2 - y1)

/-- The branch form of degree 12. -/
def M (a b e : ℚ) : ℚ :=
  2*a^12 +12*b*a^11 +24*b^2*a^10 +(3*b^3 +21*e^3)*a^9 +(-63*b^4 +81*e^3*b)*a^8 +(-108*b^5 +
  90*e^3*b^2)*a^7 +(-84*b^6 -3*e^3*b^3 +6*e^6)*a^6 +(-54*b^7 -18*e^3*b^4 -9*e^6*b)*a^5 +
  (-72*b^8 +81*e^3*b^5 -36*e^6*b^2)*a^4 +(-88*b^9 +66*e^3*b^6 -3*e^6*b^3 -2*e^9)*a^3 +
  (-60*b^10 -45*e^3*b^7 +27*e^6*b^4 -3*e^9*b)*a^2 +(-21*b^11 -63*e^3*b^8 +3*e^9*b^2)*a +
  (-3*b^12 -18*e^3*b^9 -9*e^6*b^6 +3*e^9*b^3)

theorem section_cube (a e : ℚ) :
    M a a e = -(a * (2 * a - e) * (4 * a ^ 2 + 2 * a * e + e ^ 2)) ^ 3 := by
  simp only [M]
  ring

theorem lift_square {a b c d : ℚ} (h : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    3 * (c + d) * (4 * a ^ 3 + 4 * b ^ 3 - (c + d) ^ 3) = (3 * (c + d) * (c - d)) ^ 2 := by
  linear_combination 12 * (c + d) * h

/-- **The ninth value of the corner construction depends only on `(a : b : c + d)`.** -/
theorem corner_ninth_quotient {a b c d : ℚ} (h : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hK : (a + b) ^ 3 - (c + d) ^ 3 ≠ 0) :
    (-chordY a c (-b) (-d)) ^ 3 + (-chordY a d (-b) (-c)) ^ 3 - a ^ 3 =
      M a b (c + d) / ((a + b) ^ 3 - (c + d) ^ 3) ^ 3 := by
  have hl1 : chordLam a c (-b) (-d) * ((a + b) ^ 3 - (c + d) ^ 3) =
      3 * (c ^ 2 * (-d - c) - a ^ 2 * (-b - a)) := by
    rw [chordLam, show (-d - c) ^ 3 - (-b - a) ^ 3 = (a + b) ^ 3 - (c + d) ^ 3 by ring]
    exact div_mul_cancel₀ _ hK
  have hl2 : chordLam a d (-b) (-c) * ((a + b) ^ 3 - (c + d) ^ 3) =
      3 * (d ^ 2 * (-c - d) - a ^ 2 * (-b - a)) := by
    rw [chordLam, show (-c - d) ^ 3 - (-b - a) ^ 3 = (a + b) ^ 3 - (c + d) ^ 3 by ring]
    exact div_mul_cancel₀ _ hK
  have hu : (-chordY a c (-b) (-d)) * ((a + b) ^ 3 - (c + d) ^ 3) =
      -c * ((a + b) ^ 3 - (c + d) ^ 3) + 3 * (c + d) * (a ^ 2 * (a + b) - c ^ 2 * (c + d)) := by
    simp only [chordY]
    linear_combination (c + d) * hl1
  have hs : (-chordY a d (-b) (-c)) * ((a + b) ^ 3 - (c + d) ^ 3) =
      -d * ((a + b) ^ 3 - (c + d) ^ 3) + 3 * (c + d) * (a ^ 2 * (a + b) - d ^ 2 * (c + d)) := by
    simp only [chordY]
    linear_combination (c + d) * hl2
  rw [eq_div_iff (pow_ne_zero 3 hK)]
  set U := -chordY a c (-b) (-d)
  set S := -chordY a d (-b) (-c)
  set K := (a + b) ^ 3 - (c + d) ^ 3 with hKdef
  set Pc := -c * K + 3 * (c + d) * (a ^ 2 * (a + b) - c ^ 2 * (c + d))
  set Pd := -d * K + 3 * (c + d) * (a ^ 2 * (a + b) - d ^ 2 * (c + d))
  have key : Pc ^ 3 + Pd ^ 3 - a ^ 3 * K ^ 3 - M a b (c + d) =
      (-3*a^9 -21*b*a^8 -60*b^2*a^7 +(-84*b^3 +(14*c^3 +36*d*c^2 +36*d^2*c +14*d^3))*a^6 +(-42*b^4 +
        (-3*c^3 -45*d*c^2 -45*d^2*c -3*d^3)*b)*a^5 +(42*b^5 +(-60*c^3 -270*d*c^2 -270*d^2*c -
        60*d^3)*b^2)*a^4 +(84*b^6 +(-20*c^3 -180*d*c^2 -180*d^2*c -20*d^3)*b^3 +(-19*c^6 -
        99*d*c^5 -225*d^2*c^4 -290*d^3*c^3 -225*d^4*c^2 -99*d^5*c -19*d^6))*a^3 +(60*b^7 +
        (78*c^3 +144*d*c^2 +144*d^2*c +78*d^3)*b^4 +(-3*c^6 -63*d*c^5 -225*d^2*c^4 -
        330*d^3*c^3 -225*d^4*c^2 -63*d^5*c -3*d^6)*b)*a^2 +(21*b^8 +(75*c^3 +189*d*c^2 +
        189*d^2*c +75*d^3)*b^5 +(39*c^6 +135*d*c^5 +189*d^2*c^4 +186*d^3*c^3 +189*d^4*c^2 +
        135*d^5*c +39*d^6)*b^2)*a +(3*b^9 +(20*c^3 +54*d*c^2 +54*d^2*c +20*d^3)*b^6 +(23*c^6 +
        99*d*c^5 +189*d^2*c^4 +226*d^3*c^3 +189*d^4*c^2 +99*d^5*c +23*d^6)*b^3 +(8*c^9 +
        36*d*c^8 +54*d^2*c^7 +6*d^3*c^6 -72*d^4*c^5 -72*d^5*c^4 +6*d^6*c^3 +54*d^7*c^2 +
        36*d^8*c +8*d^9))) * (a ^ 3 + b ^ 3 - (c ^ 3 + d ^ 3)) := by
    simp only [Pc, Pd, K, M]
    ring
  linear_combination ((U * K) ^ 2 + U * K * Pc + Pc ^ 2) * hu + ((S * K) ^ 2 + S * K * Pd + Pd ^ 2) * hs +
    key + (-3*a^9 -21*b*a^8 -60*b^2*a^7 +(-84*b^3 +(14*c^3 +36*d*c^2 +36*d^2*c +14*d^3))*a^6 +(-42*b^4 +
      (-3*c^3 -45*d*c^2 -45*d^2*c -3*d^3)*b)*a^5 +(42*b^5 +(-60*c^3 -270*d*c^2 -270*d^2*c -
      60*d^3)*b^2)*a^4 +(84*b^6 +(-20*c^3 -180*d*c^2 -180*d^2*c -20*d^3)*b^3 +(-19*c^6 -
      99*d*c^5 -225*d^2*c^4 -290*d^3*c^3 -225*d^4*c^2 -99*d^5*c -19*d^6))*a^3 +(60*b^7 +
      (78*c^3 +144*d*c^2 +144*d^2*c +78*d^3)*b^4 +(-3*c^6 -63*d*c^5 -225*d^2*c^4 -330*d^3*c^3 -
      225*d^4*c^2 -63*d^5*c -3*d^6)*b)*a^2 +(21*b^8 +(75*c^3 +189*d*c^2 +189*d^2*c +
      75*d^3)*b^5 +(39*c^6 +135*d*c^5 +189*d^2*c^4 +186*d^3*c^3 +189*d^4*c^2 +135*d^5*c +
      39*d^6)*b^2)*a +(3*b^9 +(20*c^3 +54*d*c^2 +54*d^2*c +20*d^3)*b^6 +(23*c^6 +99*d*c^5 +
      189*d^2*c^4 +226*d^3*c^3 +189*d^4*c^2 +99*d^5*c +23*d^6)*b^3 +(8*c^9 +36*d*c^8 +
      54*d^2*c^7 +6*d^3*c^6 -72*d^4*c^5 -72*d^5*c^4 +6*d^6*c^3 +54*d^7*c^2 +36*d^8*c +8*d^9))) * h

/- ## Lift converse -/

/-- **Exact lift converse.**  If `e ≠ 0` and `3e(4a³ + 4b³ − e³) = r²`, then `c = (e + r/(3e))/2`,
`d = (e − r/(3e))/2` are rational with `c + d = e`, `c³ + d³ = a³ + b³` and `cd = (e³ − a³ − b³)/(3e)`. -/
theorem lift_converse {a b e r : ℚ} (he : e ≠ 0) (hr : 3 * e * (4 * a ^ 3 + 4 * b ^ 3 - e ^ 3) = r ^ 2) :
    (e + r / (3 * e)) / 2 + (e - r / (3 * e)) / 2 = e ∧
      ((e + r / (3 * e)) / 2) ^ 3 + ((e - r / (3 * e)) / 2) ^ 3 = a ^ 3 + b ^ 3 ∧
      (e + r / (3 * e)) / 2 * ((e - r / (3 * e)) / 2) = (e ^ 3 - a ^ 3 - b ^ 3) / (3 * e) := by
  have h3e : 3 * e ≠ 0 := mul_ne_zero (by norm_num) he
  have hk : r / (3 * e) * (3 * e) = r := div_mul_cancel₀ r h3e
  -- `3e k² = 4a³ + 4b³ − e³` for `k = r/(3e)`
  have hsq : 3 * e * (3 * e * (r / (3 * e)) ^ 2 - (4 * a ^ 3 + 4 * b ^ 3 - e ^ 3)) = 0 := by
    linear_combination (r / (3 * e) * (3 * e) + r) * hk - hr
  have h3 : 3 * e * (r / (3 * e)) ^ 2 = 4 * a ^ 3 + 4 * b ^ 3 - e ^ 3 := by
    rcases mul_eq_zero.mp hsq with h | h
    · exact absurd h h3e
    · linarith
  refine ⟨by ring, by linear_combination (1 / 4 : ℚ) * h3, ?_⟩
  rw [eq_div_iff h3e]
  linear_combination (-1 / 4 : ℚ) * h3

/-- Positivity of the lift: for `e > 0` the two new cells are positive exactly when `a³ + b³ < e³`. -/
theorem lift_pos_iff {a b e r : ℚ} (he : 0 < e) (hr : 3 * e * (4 * a ^ 3 + 4 * b ^ 3 - e ^ 3) = r ^ 2) :
    (0 < (e + r / (3 * e)) / 2 ∧ 0 < (e - r / (3 * e)) / 2) ↔ a ^ 3 + b ^ 3 < e ^ 3 := by
  obtain ⟨hsum, -, hprod⟩ := lift_converse he.ne' hr
  set c := (e + r / (3 * e)) / 2
  set d := (e - r / (3 * e)) / 2
  have h3e : 0 < 3 * e := by positivity
  constructor
  · rintro ⟨hc, hd⟩
    have : 0 < c * d := mul_pos hc hd
    rw [hprod, lt_div_iff₀ h3e] at this
    linarith
  · intro h
    have hcd : 0 < c * d := by
      rw [hprod]
      exact div_pos (by linarith) h3e
    rcases lt_or_ge 0 c with hc | hc
    · exact ⟨hc, by nlinarith⟩
    · nlinarith

/-- **Lift to nine cubes.**  A point `(a : b : e)` with `e ≠ 0`, `(a + b)³ ≠ e³`, a square lift form
and `M(a, b, e) = Z³` gives the rational rectangle `(a, b, c, d)` of `lift_converse`, whose corner
grid has the rational ninth root `Z / ((a + b)³ − e³)`. -/
theorem lift_nine_cubes {a b e r Z : ℚ} (he : e ≠ 0) (hK : (a + b) ^ 3 - e ^ 3 ≠ 0)
    (hr : 3 * e * (4 * a ^ 3 + 4 * b ^ 3 - e ^ 3) = r ^ 2) (hZ : M a b e = Z ^ 3) :
    let c := (e + r / (3 * e)) / 2
    let d := (e - r / (3 * e)) / 2
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 ∧
      (-chordY a c (-b) (-d)) ^ 3 + (-chordY a d (-b) (-c)) ^ 3 - a ^ 3 = (Z / ((a + b) ^ 3 - e ^ 3)) ^ 3 := by
  intro c d
  obtain ⟨hsum, hcube, -⟩ := lift_converse he hr
  have hrect : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := hcube.symm
  refine ⟨hrect, ?_⟩
  have hK' : (a + b) ^ 3 - (c + d) ^ 3 ≠ 0 := by rw [hsum]; exact hK
  rw [corner_ninth_quotient hrect hK', hsum, hZ, div_pow]

/- ## The four sign choices are one family -/

/-- Third-point abscissa of the chord on `Y³ − X³ = D` (as in `WitnessTripleContact.lean`). -/
def chordX (x1 y1 x2 y2 : ℚ) : ℚ := x1 + chordLam x1 y1 x2 y2 * (x2 - x1)

lemma chordLam_swap (x1 y1 x2 y2 : ℚ) : chordLam y1 x1 y2 x2 = chordLam x1 y1 x2 y2 := by
  simp only [chordLam]
  rw [show 3 * (x1 ^ 2 * (x2 - x1) - y1 ^ 2 * (y2 - y1)) =
        -(3 * (y1 ^ 2 * (y2 - y1) - x1 ^ 2 * (x2 - x1))) by ring,
    show (x2 - x1) ^ 3 - (y2 - y1) ^ 3 = -((y2 - y1) ^ 3 - (x2 - x1) ^ 3) by ring, neg_div_neg_eq]

/-- The chord construction commutes with the swap `(X, Y) ↦ (Y, X)` (no hypotheses). -/
lemma chord_swap (x1 y1 x2 y2 : ℚ) :
    chordY y1 x1 y2 x2 = chordX x1 y1 x2 y2 ∧ chordX y1 x1 y2 x2 = chordY x1 y1 x2 y2 := by
  constructor <;> simp only [chordY, chordX, chordLam_swap]

/-- New row `±(M₀ − M₁)` and new column `±(M₀' − M₁')` of the corner construction on the rectangle
`[[a, c], [d, b]]`: each is `−` the chord third point through one point and the inverse of the other. -/
def rowPlus (a b c d : ℚ) : ℚ × ℚ := (-chordY a c (-b) (-d), -chordX a c (-b) (-d))
def rowMinus (a b c d : ℚ) : ℚ × ℚ := (-chordY d b (-c) (-a), -chordX d b (-c) (-a))
def colPlus (a b c d : ℚ) : ℚ × ℚ := (-chordY a d (-b) (-c), -chordX a d (-b) (-c))
def colMinus (a b c d : ℚ) : ℚ × ℚ := (-chordY c b (-d) (-a), -chordX c b (-d) (-a))

/-- **Sign choices as grid symmetries (cells).**  On the relabelled rectangles `(c, d, a, b)`,
`(d, c, b, a)` and `(b, a, d, c)` (again rectangles), the sign choices (row +, column −),
(row −, column +) and (row −, column −) give the new row and column of the (+, +) grid of
`(a, b, c, d)` after swapping the first two columns, the first two rows, or both. -/
theorem sign_choices_cells (a b c d : ℚ) :
    (rowPlus c d a b = (rowPlus a b c d).swap ∧ colMinus c d a b = colPlus a b c d) ∧
      (rowMinus d c b a = rowPlus a b c d ∧ colPlus d c b a = (colPlus a b c d).swap) ∧
      (rowMinus b a d c = (rowPlus a b c d).swap ∧ colMinus b a d c = (colPlus a b c d).swap) := by
  obtain ⟨y1, x1⟩ := chord_swap a c (-b) (-d)
  obtain ⟨y2, x2⟩ := chord_swap a d (-b) (-c)
  refine ⟨⟨?_, rfl⟩, ⟨rfl, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [rowPlus, rowMinus, colPlus, colMinus, Prod.swap_prod_mk, y1, x1, y2, x2]

/-- Chord third point on `Y³ − X³ = D` (`WitnessTripleContact.chord_third_point`). -/
theorem chord_third_point {x1 y1 x2 y2 D : ℚ} (h1 : y1 ^ 3 - x1 ^ 3 = D) (h2 : y2 ^ 3 - x2 ^ 3 = D)
    (hΔ : (y2 - y1) ^ 3 - (x2 - x1) ^ 3 ≠ 0) :
    chordY x1 y1 x2 y2 ^ 3 - chordX x1 y1 x2 y2 ^ 3 = D := by
  have hlam : chordLam x1 y1 x2 y2 * ((y2 - y1) ^ 3 - (x2 - x1) ^ 3) =
      3 * (y1 ^ 2 * (y2 - y1) - x1 ^ 2 * (x2 - x1)) := by
    rw [chordLam, div_mul_cancel₀ _ hΔ]
  simp only [chordX, chordY]
  linear_combination (1 - chordLam x1 y1 x2 y2 ^ 2) * h1 + chordLam x1 y1 x2 y2 ^ 2 * h2 -
    chordLam x1 y1 x2 y2 * (1 - chordLam x1 y1 x2 y2) * hlam

/-- **Sign choices as grid symmetries (ninth value).**  The ninth cube `u³ + s³ − x₀₀³` is the same
for the (+, +) grid of `(a, b, c, d)` and the three relabelled sign choices.  So the four sign
choices of the corner construction give the same squares. -/
theorem sign_choices_ninth {a b c d : ℚ} (h : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hK : (a + b) ^ 3 - (c + d) ^ 3 ≠ 0) :
    (rowPlus c d a b).1 ^ 3 + (colMinus c d a b).1 ^ 3 - c ^ 3 =
        (rowPlus a b c d).1 ^ 3 + (colPlus a b c d).1 ^ 3 - a ^ 3 ∧
      (rowMinus d c b a).1 ^ 3 + (colPlus d c b a).1 ^ 3 - d ^ 3 =
        (rowPlus a b c d).1 ^ 3 + (colPlus a b c d).1 ^ 3 - a ^ 3 ∧
      (rowMinus b a d c).1 ^ 3 + (colMinus b a d c).1 ^ 3 - b ^ 3 =
        (rowPlus a b c d).1 ^ 3 + (colPlus a b c d).1 ^ 3 - a ^ 3 := by
  obtain ⟨⟨r1, c1⟩, ⟨r2, c2⟩, ⟨r3, c3⟩⟩ := sign_choices_cells a b c d
  -- the new row lies on `Y³ − X³ = c³ − a³`, the new column on `Y³ − X³ = d³ − a³`
  have hrow := chord_third_point (x1 := a) (y1 := c) (x2 := -b) (y2 := -d) (D := c ^ 3 - a ^ 3) rfl
    (by linear_combination h) (by rw [show (-d - c) ^ 3 - (-b - a) ^ 3 = (a + b) ^ 3 - (c + d) ^ 3 by ring]; exact hK)
  have hcol := chord_third_point (x1 := a) (y1 := d) (x2 := -b) (y2 := -c) (D := d ^ 3 - a ^ 3) rfl
    (by linear_combination h) (by rw [show (-c - d) ^ 3 - (-b - a) ^ 3 = (a + b) ^ 3 - (c + d) ^ 3 by ring]; exact hK)
  rw [r1, c1, r2, c2, r3, c3]
  simp only [rowPlus, colPlus, Prod.swap_prod_mk]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hrow
  · linear_combination hcol
  · linear_combination hrow + hcol - h

end OMA.WitnessQuotientSection

#print axioms OMA.WitnessQuotientSection.section_cube
#print axioms OMA.WitnessQuotientSection.lift_square
#print axioms OMA.WitnessQuotientSection.corner_ninth_quotient
#print axioms OMA.WitnessQuotientSection.lift_converse
#print axioms OMA.WitnessQuotientSection.lift_pos_iff
#print axioms OMA.WitnessQuotientSection.lift_nine_cubes
#print axioms OMA.WitnessQuotientSection.chord_swap
#print axioms OMA.WitnessQuotientSection.sign_choices_cells
#print axioms OMA.WitnessQuotientSection.sign_choices_ninth
