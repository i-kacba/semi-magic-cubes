import Mathlib.Tactic
import Mathlib.NumberTheory.FLT.Three

/-! Pole exchange on the seven marks of an additive cube table.

An additive table `T i j = A i + B j` is seven marks on a projective line: the row marks
`A 0, A 1, A 2`, the column marks `-B 0, -B 1, -B 2`, and the pole `∞`. The nine cells are
the differences of a row mark and a column mark. The six gaps are the differences of two
marks on the same side.

Choosing another mark as the pole, or regrouping the six remaining marks into two triples,
gives another additive table on the same seven marks. There are 70 such structures.

* `exch` is the exchange of the pole with a column mark, written on one row. It is an
  involution, it keeps the table additive, and it swaps the two gaps from that column.
* If both gaps are cubes it sends cube rows to cube rows (`exch_roots`).
* A gap of a table of nonzero cubes is never a rational cube (`diff_cubes_not_cube`, from
  Fermat's theorem for exponent three). Hence the exchanged row is never proportional to
  cubes (`pole_exchange_no_grid`).
* `structures_obstructed` checks that each of the other 69 structures contains two cells of
  one of two shapes, and `fixed_pole_no_grid`, `moved_pole_same_side`,
  `moved_pole_opposite_side` show that such two cells are never both `c` times a cube. -/
namespace OMA.SemiMagicCubes.SevenPointPoleExchange

/-! ### The exchange on one row -/

section Field

variable {K : Type*} [Field K]

/-- A row `(t, t + g, t + k)` has pole-column cell `t` and gaps `g`, `k` from that column.
    Its exchange is `(g k / t, k (t + g) / t, g (t + k) / t)`. -/
def exch (t g k : K) : K × K × K := (g * k / t, k * (t + g) / t, g * (t + k) / t)

/-- The exchanged row has gaps `k` and `g`. They do not depend on `t`, so three rows on
    common gaps are sent to three rows on common gaps. -/
theorem exch_gaps (t g k : K) (ht : t ≠ 0) :
    (exch t g k).2.1 - (exch t g k).1 = k ∧ (exch t g k).2.2 - (exch t g k).1 = g := by
  simp only [exch]
  constructor
  · rw [← sub_div, div_eq_iff ht]; ring
  · rw [← sub_div, div_eq_iff ht]; ring

/-- The exchange is an involution. The two gaps trade places. -/
theorem exch_involutive (t g k : K) (ht : t ≠ 0) (hg : g ≠ 0) (hk : k ≠ 0) :
    exch (g * k / t) k g = (t, t + g, t + k) := by
  have hgk : g * k ≠ 0 := mul_ne_zero hg hk
  have hd : g * k / t ≠ 0 := div_ne_zero hgk ht
  have e : g * k / t * t = g * k := ((div_eq_iff ht).mp rfl).symm
  simp only [exch, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hd]
    linear_combination (-1 : K) * e
  · rw [div_eq_iff hd]
    linear_combination (-(1 : K)) * e
  · rw [div_eq_iff hd]
    linear_combination (-(1 : K)) * e

/-- The exchange is monomial in the cells and the gaps. -/
theorem exch_monomial (t g k : K) (ht : t ≠ 0) :
    (exch t g k).1 * t = g * k ∧ (exch t g k).2.1 * t = k * (t + g)
      ∧ (exch t g k).2.2 * t = g * (t + k) := by
  simp only [exch]
  exact ⟨((div_eq_iff ht).mp rfl).symm, ((div_eq_iff ht).mp rfl).symm,
    ((div_eq_iff ht).mp rfl).symm⟩

/-- If both gaps are cubes, the exchange of a cube row is a cube row. -/
theorem exch_roots (x y z a b : K) (hx : x ≠ 0) (h1 : y ^ 3 = x ^ 3 + a ^ 3)
    (h2 : z ^ 3 = x ^ 3 + b ^ 3) :
    exch (x ^ 3) (a ^ 3) (b ^ 3) = ((a * b / x) ^ 3, (b * y / x) ^ 3, (a * z / x) ^ 3) := by
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  simp only [exch, Prod.mk.injEq, div_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_left_inj' hx3]; ring
  · rw [div_left_inj' hx3, ← h1]; ring
  · rw [div_left_inj' hx3, ← h2]; ring

/-- With the pole at the mark `n`, the coordinate of a mark `a` is `1 / (a - n)`, and a
    cell is a ratio of old differences. -/
theorem moved_pole_cell (a b n : K) (ha : a ≠ n) (hb : b ≠ n) :
    1 / (a - n) - 1 / (b - n) = (b - a) / ((a - n) * (b - n)) := by
  have h1 : a - n ≠ 0 := sub_ne_zero.mpr ha
  have h2 : b - n ≠ 0 := sub_ne_zero.mpr hb
  rw [div_sub_div _ _ h1 h2]
  congr 1
  ring

end Field

/-! ### Gaps are not cubes -/

/-- A difference of two nonzero rational cubes that is itself a rational cube is zero. -/
theorem diff_cubes_not_cube {x y z : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 3 - y ^ 3 = z ^ 3) : z = 0 := by
  by_contra hz
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) y z x hy hz hx (by linarith)

/-- A row with nonzero cube cells `x³` in the pole column and `y³ ≠ x³` in a second
    column. Its exchange is not `c` times a cube in both of these columns. -/
theorem pole_exchange_no_grid {x y k c s w : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : y ^ 3 ≠ x ^ 3) (hk : k ≠ 0)
    (k1 : (exch (x ^ 3) (y ^ 3 - x ^ 3) k).1 = c * s ^ 3)
    (k2 : (exch (x ^ 3) (y ^ 3 - x ^ 3) k).2.1 = c * w ^ 3) : False := by
  simp only [exch] at k1 k2
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have e1 := (div_eq_iff hx3).mp k1
  have e2 := (div_eq_iff hx3).mp k2
  have hw : w ≠ 0 := by
    rintro rfl
    have h0 : k * y ^ 3 = 0 := by linear_combination e2
    exact mul_ne_zero hk (pow_ne_zero 3 hy) h0
  have e3 : (y ^ 3 - x ^ 3) * w ^ 3 = y ^ 3 * s ^ 3 := by
    have h0 : k * ((y ^ 3 - x ^ 3) * w ^ 3 - y ^ 3 * s ^ 3) = 0 := by
      linear_combination (w ^ 3) * e1 - (s ^ 3) * e2
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hk
    · linear_combination h
  have key : y ^ 3 - x ^ 3 = (y * s / w) ^ 3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 hw)]
    linear_combination e3
  have hz := diff_cubes_not_cube hy hx key
  rw [hz] at key
  apply hne
  linear_combination key

/-- Pole fixed, marks regrouped. A same-side difference `x³ - y³` and a cross difference
    `z³` are not both `c` times a cube. -/
theorem fixed_pole_no_grid {x y z c s w : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hne : x ^ 3 ≠ y ^ 3) (h1 : x ^ 3 - y ^ 3 = c * s ^ 3) (h2 : z ^ 3 = c * w ^ 3) :
    False := by
  have hw : w ≠ 0 := by
    rintro rfl
    have h0 : z ^ 3 = 0 := by linear_combination h2
    exact pow_ne_zero 3 hz h0
  have key : x ^ 3 - y ^ 3 = (z * s / w) ^ 3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 hw)]
    linear_combination (w ^ 3) * h1 - (s ^ 3) * h2
  have h0 := diff_cubes_not_cube hx hy key
  rw [h0] at key
  apply hne
  linear_combination key

/-- Pole moved to the mark `n`. The mark `p` is on the other side and the mark `y` is on
    the side of `n`, so `p - n = u³` and `p - y = v³` are cells. The new cells `(p, ∞)` and
    `(p, y)` are not both `c` times a cube. -/
theorem moved_pole_same_side {p y n u v c s w : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hyn : y ≠ n)
    (h1 : p - n = u ^ 3) (h2 : p - y = v ^ 3)
    (k1 : 1 / (p - n) = c * s ^ 3) (k2 : 1 / (p - n) - 1 / (y - n) = c * w ^ 3) : False := by
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hd : y - n = u ^ 3 - v ^ 3 := by linear_combination h1 - h2
  have hD : u ^ 3 - v ^ 3 ≠ 0 := by
    rw [← hd]
    exact sub_ne_zero.mpr hyn
  rw [h1] at k1 k2
  rw [hd] at k2
  have a1 : 1 / u ^ 3 * u ^ 3 = 1 := one_div_mul_cancel hu3
  have a2 : 1 / (u ^ 3 - v ^ 3) * (u ^ 3 - v ^ 3) = 1 := one_div_mul_cancel hD
  have e1 : c * s ^ 3 * u ^ 3 = 1 := by linear_combination a1 - (u ^ 3) * k1
  have e2 : c * w ^ 3 * (u ^ 3 * (u ^ 3 - v ^ 3)) = -v ^ 3 := by
    linear_combination (-(u ^ 3 * (u ^ 3 - v ^ 3))) * k2 + (u ^ 3 - v ^ 3) * a1 - (u ^ 3) * a2
  have hw : w ≠ 0 := by
    rintro rfl
    have h0 : v ^ 3 = 0 := by linear_combination e2
    exact pow_ne_zero 3 hv h0
  have e3 : w ^ 3 * (u ^ 3 - v ^ 3) = -(v ^ 3 * s ^ 3) := by
    linear_combination (s ^ 3) * e2 - (w ^ 3 * (u ^ 3 - v ^ 3)) * e1
  have key : u ^ 3 - v ^ 3 = (-(v * s) / w) ^ 3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 hw)]
    linear_combination e3
  have h0 := diff_cubes_not_cube hu hv key
  rw [h0] at key
  apply hD
  linear_combination key

/-- Pole moved to the mark `n`. The marks `p ≠ y` are both on the other side, so
    `p - n = u³` and `y - n = v³` are cells. The new cells `(p, ∞)` and `(p, y)` are not
    both `c` times a cube. -/
theorem moved_pole_opposite_side {p y n u v c s w : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpy : p ≠ y) (h1 : p - n = u ^ 3) (h2 : y - n = v ^ 3)
    (k1 : 1 / (p - n) = c * s ^ 3) (k2 : 1 / (p - n) - 1 / (y - n) = c * w ^ 3) : False := by
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
  have hne : v ^ 3 ≠ u ^ 3 := by
    intro h
    apply hpy
    linear_combination h1 - h2 - h
  rw [h1] at k1 k2
  rw [h2] at k2
  have a1 : 1 / u ^ 3 * u ^ 3 = 1 := one_div_mul_cancel hu3
  have a2 : 1 / v ^ 3 * v ^ 3 = 1 := one_div_mul_cancel hv3
  have e1 : c * s ^ 3 * u ^ 3 = 1 := by linear_combination a1 - (u ^ 3) * k1
  have e2 : c * w ^ 3 * (u ^ 3 * v ^ 3) = v ^ 3 - u ^ 3 := by
    linear_combination (-(u ^ 3 * v ^ 3)) * k2 + (v ^ 3) * a1 - (u ^ 3) * a2
  have hs : s ≠ 0 := by
    rintro rfl
    have h0 : (1 : ℚ) = 0 := by linear_combination (-1 : ℚ) * e1
    exact one_ne_zero h0
  have e3 : (v ^ 3 - u ^ 3) * s ^ 3 = w ^ 3 * v ^ 3 := by
    linear_combination (-(s ^ 3)) * e2 + (w ^ 3 * v ^ 3) * e1
  have key : v ^ 3 - u ^ 3 = (w * v / s) ^ 3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 hs)]
    linear_combination e3
  have h0 := diff_cubes_not_cube hv hu key
  rw [h0] at key
  apply hne
  linear_combination key

/-! ### The seventy structures

Marks are numbered `0, 1, 2` (rows), `3, 4, 5` (columns) and `6` (the pole). A structure
is a new pole `n` and a set `m` of three of the other six marks, encoded by its bits. The
cells of the structure are the pairs with one mark in `m` and one mark in the complementary
triple. -/

/-- Side of a mark. -/
def side (p : ℕ) : ℕ := if p < 3 then 0 else if p < 6 then 1 else 2

/-- `m` encodes three marks among `0, …, 6`, none of them the new pole `n`. -/
def isTriple (n m : ℕ) : Bool :=
  !m.testBit n && ((List.range 7).filter fun p => m.testBit p).length == 3

/-- The marks `p` and `q` form a cell of the structure `(n, m)`. -/
def cell (n m p q : ℕ) : Bool := p != n && q != n && (m.testBit p != m.testBit q)

/-- The structure contains two cells of an excluded shape.

    Pole fixed: a cell `(p, q)` of two marks on one side and a cell `(p, r)` of marks on
    different sides. These are a gap and a cube, see `fixed_pole_no_grid`.

    Pole moved to `n`: a finite mark `p` on the other side, and the cells `(p, 6)` and
    `(p, y)` with `y` finite. See `moved_pole_same_side` and `moved_pole_opposite_side`. -/
def obstructed (n m : ℕ) : Bool :=
  if n = 6 then
    (List.range 6).any fun p => (List.range 6).any fun q => (List.range 6).any fun r =>
      cell n m p q && cell n m p r && side p == side q && side p != side r
  else
    (List.range 6).any fun p => (List.range 6).any fun y =>
      cell n m p 6 && cell n m p y && side p != side n

/-- There are 140 ordered structures, that is 70 structures. -/
theorem structure_count :
    ((List.range 7).map fun n =>
      ((List.range 128).filter fun m => isTriple n m).length).sum = 140 := by
  decide +kernel

/-- The original structure, in either order of its two triples, is not obstructed. -/
theorem original_unobstructed : obstructed 6 7 = false ∧ obstructed 6 56 = false := by
  decide +kernel

/-- Each of the other 69 structures is obstructed. -/
theorem structures_obstructed :
    ((List.range 7).all fun n => (List.range 128).all fun m =>
      !isTriple n m || (n == 6 && (m == 7 || m == 56)) || obstructed n m) = true := by
  decide +kernel

end OMA.SemiMagicCubes.SevenPointPoleExchange

#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.exch_gaps
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.exch_involutive
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.exch_monomial
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.exch_roots
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.moved_pole_cell
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.diff_cubes_not_cube
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.pole_exchange_no_grid
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.fixed_pole_no_grid
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.moved_pole_same_side
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.moved_pole_opposite_side
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.structure_count
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.original_unobstructed
#print axioms OMA.SemiMagicCubes.SevenPointPoleExchange.structures_obstructed
