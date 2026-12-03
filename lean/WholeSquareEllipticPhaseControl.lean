import WholeSquareFullEllipticProduct
import WholeSquareSixReadEllipse

/-! Phase incidence and the numerical budget of the six read-and-direction marks.
The curve height comparison and the Mordell–Weil interpretation are written inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareEllipticPhaseControl
open scoped BigOperators

abbrev Phases := Fin 3 → Fin 3 → ZMod 3

theorem three_phases {a b c : ZMod 3}
    (ab : a + b = 0) (ac : a + c = 0) (bc : b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h : ∀ a b c : ZMod 3, a + b = 0 → a + c = 0 → b + c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel
  exact h a b c ab ac bc

/-- The character of each horizontal pair is its gap character if and only
if every cell phase is zero. No vertical pair is needed for this implication. -/
theorem physical_pair_phases (e : Phases) :
    (∀ i j k, j < k → e i j + e i k = 0) ↔ e = 0 := by
  constructor
  · intro h
    funext i j
    obtain ⟨a,b,c⟩ := three_phases (h i 0 1 (by decide))
      (h i 0 2 (by decide)) (h i 1 2 (by decide))
    fin_cases j <;> assumption
  · rintro rfl i j k _
    simp

def oneCorner (t : ZMod 3) : Phases := fun i j => if i = 2 ∧ j = 2 then t else 0

/-- The omitted corner changes only two weighted characters. -/
theorem corner_weighted (t : ZMod 3) :
    (∀ i : Fin 3, (∑ j, oneCorner t i j) = if i = 2 then t else 0) ∧
    (∀ j : Fin 3, (∑ i, oneCorner t i j) = if j = 2 then t else 0) := by
  constructor
  · intro i
    fin_cases i <;> simp [oneCorner]
  · intro j
    fin_cases j <;> simp [oneCorner]

section Read
variable {K : Type*} [Field K]

def read (t x : K) := t * (x + 1) / (x + t)

theorem recover_start {t x : K} (h : x + t ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1) :
    x = t * (1 - read t x) / (read t x - t) := by
  have diff : read t x - t = t * (1 - t) / (x + t) := by
    unfold read
    field_simp
    ring
  have nz : read t x - t ≠ 0 := by
    rw [diff]
    exact div_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr h1.symm)) h
  apply (eq_div_iff nz).2
  unfold read
  field_simp
  ring

/-- Two row readings and both gap ratios recover all vertical starts in the
horizontal outer-gap normalization. -/
theorem recover_starts {t p a b c A B C : K}
    (ht : t ≠ 0) (h1 : t ≠ 1) (hp : p ≠ 0)
    (ha : a + t ≠ 0) (hb : b + t ≠ 0) (hA : A + t ≠ 0) (hB : B + t ≠ 0)
    (h0 : read t a = read t A) (h2 : read t b = read t B)
    (h3 : p * (c - a) = b - a) (h4 : p * (C - A) = B - A) :
    a = A ∧ b = B ∧ c = C := by
  have ea : a = A := by
    rw [recover_start ha ht h1, recover_start hA ht h1, h0]
  have eb : b = B := by
    rw [recover_start hb ht h1, recover_start hB ht h1, h2]
  have hc : p * (c - C) = 0 := by linear_combination h3 - h4 + p * ea + eb - ea
  exact ⟨ea, eb, sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hp)⟩

end Read

theorem degree_budgets :
    2 * 3^3 = 54 ∧ 2 * 3^5 = 486 ∧ (486 : ℕ) ≤ 1458 ∧
    Nat.factorial 4 * 3^4 = 1944 ∧ (1 : ℚ) / 1200 > 1 / 1944 ∧
    (1 : ℚ) / 1680 > 1 / 1944 := by norm_num

/-- A positive principal two-by-two determinant of a half-integral degree
matrix with integral diagonal is at least three quarters. -/
theorem determinant_floor (a b k : ℤ) (h : 0 < 4 * a * b - k^2) :
    3 ≤ 4 * a * b - k^2 := by
  let q := k / 2
  let r := k % 2
  have hk : k = 2*q+r := by dsimp [q, r]; omega
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  rcases hr with hr | hr
  · have eq : k^2 = 4*q^2 := by rw [hk, hr]; ring
    rw [eq] at h ⊢
    have eq' : 4*a*b-4*q^2 = 4*(a*b-q^2) := by ring
    omega
  · have eq : k^2 = 4*(q^2+q)+1 := by rw [hk, hr]; ring
    rw [eq] at h ⊢
    have eq' : 4*a*b-(4*(q^2+q)+1) = 4*(a*b-q^2-q)-1 := by ring
    omega

theorem six_trace_floor {x y h : ℝ}
    (hx : 1 / 40 ≤ x) (hy : 1 / 40 ≤ y) (hh : h ≤ 60) :
    h / 1200 ≤ x + y := by linarith

theorem eight_trace_floor {x y h : ℝ}
    (hx : 1 / 40 ≤ x) (hy : 1 / 40 ≤ y) (hh : h ≤ 84) :
    h / 1680 ≤ x + y := by linarith

open WholeSquareSixReadEllipse in
/-- Jets for the six raw gaps and the missing cube on the eight-rational ellipse. -/
def sevenJets {K : Type*} [CommRing K] (n : K) : Fin 7 → K × K :=
  let f := WholeSquareSixReadEllipse.cell n
  ![sub (f 3) (f 0), sub (f 4) (f 0), sub (f 4) (f 3),
    sub (f 2) (f 0), sub (f 6) (f 0), sub (f 6) (f 2),
    sub ((f 4).1 + (f 6).1, (f 4).2 + (f 6).2) (f 0)]

def productJet (n : ZMod 101) : ZMod 101 × ZMod 101 :=
  (List.ofFn (sevenJets n)).foldl WholeSquareSixReadEllipse.mul (1, 0)

def bezoutProduct : List (ZMod 101) :=
  [15,20,60,73,35,58,33,39,20,24,27,1,8,83,67,64,7,26,42,10,50,
    93,75,26,10,96,3,54,47,68,70,31,16,34,53,25,33,7,17,72,80]
def bezoutDerivative : List (ZMod 101) :=
  [79,41,37,25,25,36,67,19,1,91,52,73,18,26,44,48,91,81,100,9,43,
    13,68,0,14,90,25,62,37,42,12,42,11,74,77,57,51,97,38,46,75,81]

/-- The left side has polynomial degree at most 82. Evaluation on the entire
prime field therefore certifies the Bezout identity for the product and its derivative. -/
theorem ellipse_squarefree_certificate :
    bezoutProduct.length = 41 ∧ bezoutDerivative.length = 42 ∧
    ∀ x : ZMod 101,
      WholeSquareSixReadEllipse.horner bezoutProduct x * (productJet x).1 +
      WholeSquareSixReadEllipse.horner bezoutDerivative x * (productJet x).2 = 1 := by
  decide +kernel

theorem ellipse_leading_units :
    let a : Fin 8 → ZMod 101 := fun i =>
      ((WholeSquareSixReadEllipse.coeff i).1 : ZMod 101)^3
    (![a 3-a 0, a 4-a 0, a 4-a 3, a 2-a 0, a 6-a 0, a 6-a 2, a 4+a 6-a 0] :
      Fin 7 → ZMod 101) = ![25,83,58,90,26,37,18] := by decide +kernel

theorem ellipse_field_degree : 2 * 3^7 = 4374 ∧ (1458 : ℕ) < 4374 ∧
    3^7 - 1 = 2186 := by norm_num

theorem ellipse_genus_floor (r : ℕ) (hr : 0 < r) : 4 ≤ 6 * r - 2 := by omega

#print axioms three_phases
#print axioms physical_pair_phases
#print axioms corner_weighted
#print axioms recover_start
#print axioms recover_starts
#print axioms degree_budgets
#print axioms determinant_floor
#print axioms six_trace_floor
#print axioms eight_trace_floor
#print axioms ellipse_squarefree_certificate
#print axioms ellipse_leading_units
#print axioms ellipse_field_degree
#print axioms ellipse_genus_floor

end OMA.SemiMagicCubes.WholeSquareEllipticPhaseControl
