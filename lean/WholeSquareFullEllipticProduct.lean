import Mathlib

/-! Coordinate arithmetic for the six-gap cover of the full root fourfold.
Kummer theory, invariant differentials and height theory are written inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareFullEllipticProduct

theorem pair_mark {K : Type*} [Field K] (x y g : K)
    (hg : g ^ 3 = y ^ 3 - x ^ 3) : x ^ 3 + g ^ 3 = y ^ 3 := by
  rw [hg]
  ring

theorem row_mark {K : Type*} [Field K] (x y z a b c : K)
    (ha : a ^ 3 = y ^ 3 - x ^ 3) (hb : b ^ 3 = z ^ 3 - y ^ 3)
    (hc : c ^ 3 = z ^ 3 - x ^ 3) :
    (b * x) ^ 3 + (a * z) ^ 3 = (c * y) ^ 3 := by
  rw [mul_pow, mul_pow, mul_pow, ha, hb, hc]
  ring

theorem gap_mark {K : Type*} [Field K] (a b c : K)
    (h : a ^ 3 + b ^ 3 = c ^ 3) : b ^ 3 + a ^ 3 = c ^ 3 := by
  rwa [add_comm]

/-- The two affine readings of a pair recover its endpoint and gap from its start. -/
theorem recover_pair {K : Type*} [Field K] {x y g X Y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hX : X = x / y) (hY : Y = g / y) :
    y = x / X ∧ g = Y * (x / X) := by
  subst X
  subst Y
  constructor <;> field_simp

/-- Pair readings on a common axis and on the rows determine the whole grid. -/
theorem reconstruct_grid {K : Type*} [Field K] {g G : Fin 3 → Fin 3 → K}
    (g00 : g 0 0 = 1) (G00 : G 0 0 = 1)
    (gn : ∀ i j, g i j ≠ 0) (Gn : ∀ i j, G i j ≠ 0)
    (axis : ∀ i, g 0 0 / g i 0 = G 0 0 / G i 0)
    (rows : ∀ i j, g i 0 / g i j = G i 0 / G i j) : g = G := by
  have endpoint {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : y = x / (x / y) :=
    (recover_pair (g := 0) hx hy rfl rfl).1
  have starts (i : Fin 3) : g i 0 = G i 0 := by
    calc
      g i 0 = g 0 0 / (g 0 0 / g i 0) := endpoint (gn 0 0) (gn i 0)
      _ = G 0 0 / (G 0 0 / G i 0) := congrArg₂ (· / ·) (g00.trans G00.symm) (axis i)
      _ = G i 0 := (endpoint (Gn 0 0) (Gn i 0)).symm
  funext i j
  calc
    g i j = g i 0 / (g i 0 / g i j) := endpoint (gn i 0) (gn i j)
    _ = G i 0 / (G i 0 / G i j) := congrArg₂ (· / ·) (starts i) (rows i j)
    _ = G i j := (endpoint (Gn i 0) (Gn i j)).symm

abbrev Cell := Fin 3 × Fin 3
abbrev Char := Fin 15 → ZMod 3

/-- Index zero is unused since the pivot root is one. -/
def cellCharacter (p : Cell) : Char := fun k =>
  if k.val = 3 * p.1.val + p.2.val ∧ k.val ≠ 0 then 1 else 0

/-- The three pairs are 01, 02, 12, for each of the two axes. -/
def pairs : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

def gapCharacter (vertical : Bool) (p : Fin 3) : Char := fun k =>
  if k.val = (if vertical then 12 else 9) + p.val then 1 else 0

def axisCharacter (vertical : Bool) : Char :=
  gapCharacter vertical 0 + gapCharacter vertical 1 + gapCharacter vertical 2

def pairCharacter (vertical : Bool) (p i : Fin 3) : Char :=
  let (j, k) := pairs p
  gapCharacter vertical p +
    (if vertical then cellCharacter (j, i) + cellCharacter (k, i)
     else cellCharacter (i, j) + cellCharacter (i, k))

def rowCharacter (vertical : Bool) (i : Fin 3) : Char :=
  axisCharacter vertical +
    (if vertical then cellCharacter (0, i) + cellCharacter (1, i) + cellCharacter (2, i)
     else cellCharacter (i, 0) + cellCharacter (i, 1) + cellCharacter (i, 2))

abbrev Mark := Bool × (Fin 3 × Fin 3 ⊕ Fin 3 ⊕ Unit)

def markCharacter : Mark → Char
  | (v, .inl (p, i)) => pairCharacter v p i
  | (v, .inr (.inl i)) => rowCharacter v i
  | (v, .inr (.inr ())) => axisCharacter v

theorem distinct_characters : Function.Injective markCharacter := by
  have h : ∀ a b : Mark, (∀ k : Fin 15, markCharacter a k = markCharacter b k) → a = b := by
    decide +kernel
  intro a b eq
  exact h a b (congrFun eq)

theorem direction_degrees : Fintype.card Mark = 26 ∧
    (3 : ℕ)^14 = 3^8 * 3^6 ∧ 2 * 3^6 = 1458 ∧
    Nat.factorial 4 * 3^4 * 3^6 = 1417176 := by decide +kernel

def rowStart : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 17), (3, 47)]
def colStart : Fin 3 → ℤ × ℤ := ![(0, 0), (5, 137), (12, 383)]

def cellLine (i j : Fin 3) : ℤ × ℤ :=
  (1 + (rowStart i).1 + (colStart j).1, (rowStart i).2 + (colStart j).2)

def gapLine (v : Bool) (p : Fin 3) : ℤ × ℤ :=
  let start := if v then rowStart else colStart
  let (j, k) := pairs p
  ((start k).1 - (start j).1, (start k).2 - (start j).2)

def line : (Cell ⊕ Bool × Fin 3) → ℤ × ℤ
  | .inl (i, j) => cellLine i j
  | .inr (v, p) => gapLine v p

abbrev ControlIndex := Cell ⊕ Bool × Fin 3
def pivot : ControlIndex := .inl (0, 0)

/-- Distinct simple zeros certify the fourteen independent classes on the control line. -/
theorem private_zeros :
    (∀ a : ControlIndex, a ≠ pivot → (line a).2 ≠ 0) ∧
    ∀ a b : ControlIndex, a ≠ pivot → b ≠ pivot → a ≠ b →
      (line a).1 * (line b).2 ≠ (line b).1 * (line a).2 := by
  constructor <;> decide +kernel

theorem control_cells_ordered (n : ℤ) (hn : 0 ≤ n) :
    ∀ a b : Cell, a.1.val + 3 * a.2.val < b.1.val + 3 * b.2.val →
      (cellLine a.1 a.2).1 + n * (cellLine a.1 a.2).2 <
      (cellLine b.1 b.2).1 + n * (cellLine b.1 b.2).2 := by
  have coeff : ∀ a b : Cell, a.1.val + 3 * a.2.val < b.1.val + 3 * b.2.val →
      (cellLine a.1 a.2).1 < (cellLine b.1 b.2).1 ∧
      (cellLine a.1 a.2).2 ≤ (cellLine b.1 b.2).2 := by decide +kernel
  intro a b h
  exact add_lt_add_of_lt_of_le (coeff a b h).1 (mul_le_mul_of_nonneg_left (coeff a b h).2 hn)

theorem control_off_ties :
    (5 : ℚ) / 12 * 13 / 6 ≠ 1 / 3 * 4 / 2 ∧
    (5 : ℚ) / 12 * 13 / 6 ≠ 1 - 1 / 3 * 16 / 14 := by norm_num

theorem height_budgets : 18 + 2 + 2 * 6 = 32 ∧ (4 : ℚ) / 32 = 1 / 8 ∧
    (1 + 1 + 2 + 2 : ℚ) / (2 + 2 * 6) = 3 / 7 := by norm_num

/-- A lower bound on every residual eigenvalue gives a bound for any complement.
The entries here can be the diagonal of an orthogonal projector in any eigenbasis. -/
theorem residual_floor {ι : Type*} [Fintype ι] {a h : ℝ} (e w : ι → ℝ)
    (he : ∀ i, a * h ≤ e i) (hw : ∀ i, 0 ≤ w i) :
    a * h * (∑ i, w i) ≤ ∑ i, w i * e i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (a * h)]
  exact mul_le_mul_of_nonneg_left (he i) (hw i)

#print axioms pair_mark
#print axioms row_mark
#print axioms gap_mark
#print axioms recover_pair
#print axioms reconstruct_grid
#print axioms distinct_characters
#print axioms direction_degrees
#print axioms private_zeros
#print axioms control_cells_ordered
#print axioms control_off_ties
#print axioms height_budgets
#print axioms residual_floor

end OMA.SemiMagicCubes.WholeSquareFullEllipticProduct
