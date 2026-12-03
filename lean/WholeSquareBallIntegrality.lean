import WholeSquareCanonicalAxialCutoff
import WholeSquareSixBranchModuli
import WholeSquareUnitaryCubes

/-! Arithmetic of the physical marked model and the finite boundary ledger. -/
namespace OMA.SemiMagicCubes.WholeSquareBallIntegrality

open ResearchClaims PrimitiveRoots WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalPrimitive
open WholeSquareCanonicalAxialCutoff (axes)
open WholeSquareSixBranchModuli (P Q cross_difference)

theorem primitive_cube_values {g : Grid ℤ} (pr : Primitive g) :
    Primitive (fun i j => g i j ^ 3) := by
  intro p hp all
  exact pr p hp fun i j => (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (all i j)

theorem unit_cross_pair {g : Grid ℤ} (hg : g ∈ candidates) {p : ℕ} (hp : p.Prime) :
    ∃ i j, ¬ (p : ℤ) ∣ P g i - Q g j := by
  by_contra h
  push Not at h
  apply primitive_cube_values hg.2 p hp
  intro i j
  change (p : ℤ) ∣ g i j ^ 3
  simpa only [cross_difference hg.1] using h i j

/-- The nine mixed-angle conditions exhaust the total Deligne–Mostow weight. -/
theorem mixed_weight_budget (row col : Fin 3 → ℚ) {pole : ℚ}
    (total : (∑ i, row i) + (∑ j, col j) + pole = 2)
    (mixed : ∀ i j, 2/3 ≤ row i + col j) : pole ≤ 0 := by
  simp only [Fin.sum_univ_three] at total
  linarith only [total, mixed 0 0, mixed 0 1, mixed 0 2, mixed 1 0, mixed 1 1,
    mixed 1 2, mixed 2 0, mixed 2 1, mixed 2 2]

open WholeSquareValueDeterminant (square values nodes)

def heron {R : Type*} [CommRing R] (a b c : R) : R := 4*a*b-(a+b-c)^2

def discriminant {R : Type*} [CommRing R] (m : WholeSquareValueDeterminant.Table R) : R :=
  heron (m 0 0*m 1 0) (m 0 1*m 1 1) (m 0 2*m 1 2)

theorem discriminant_rat (m : Grid ℚ) :
    discriminant m = WholeSquareUnitaryCubes.disc m := rfl

theorem zero_cell_discriminant {R : Type*} [CommRing R] (p q r s : R) :
    discriminant (square (values 0 p q r s)) = -(r*(r+s)-p*(p+q))^2 := by
  simp [discriminant, heron, WholeSquareValueDeterminant.square_table, values, nodes]
  ring

theorem root_discriminant_at_nonunit {g : Grid ℤ} (hg : SortedRootGrid g)
    {R : Type*} [CommRing R] (f : ℤ →+* R) (zero : f (g 0 0) = 0) :
    discriminant (square (fun i j => f (g i j)^3)) =
      -((f (g 0 1)*f (g 0 2))^3-(f (g 1 0)*f (g 2 0))^3)^2 := by
  let a := fun i j => f (g i j)^3
  let p := a 1 0
  let q := a 2 0 - a 1 0
  let r := a 0 1
  let s := a 0 2 - a 0 1
  have az : a 0 0 = 0 := by simp only [a, zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  have h (i j : Fin 3) : a i j = a i 0 + a 0 j := by
    have eq := congrArg f (hg.2.2.2.2 i j)
    simpa only [a, map_add, map_pow, zero, zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero] using eq
  have gridEq : values 0 p q r s = a := by
    funext i j
    rw [h i j]
    fin_cases i <;> fin_cases j <;> simp [values,nodes,p,q,r,s,az]
  change discriminant (square a) = _
  rw [←gridEq, zero_cell_discriminant]
  simp only [p,q,r,s,a,mul_pow]
  ring

/-- Clearing four ratios of cube values clears all nine values. -/
theorem clear_cube_axes {g : Grid ℤ} (hg : g ∈ candidates) {D : ℤ}
    (rows : ∀ j, g 0 0^3 ∣ D*g 0 j^3) (cols : ∀ i, g 0 0^3 ∣ D*g i 0^3) :
    g 0 0^3 ∣ D := by
  apply primitive_cancel (primitive_cube_values hg.2) (fun i j => pow_pos (hg.1.2.1 i j) 3)
    (pow_pos (hg.1.2.1 0 0) 3)
  intro i j
  have eq : D*g i j^3 = D*g i 0^3 + D*g 0 j^3 - D*g 0 0^3 := by
    linear_combination D*(hg.1.2.2.2.2 i j)
  rw [eq]
  exact dvd_sub (dvd_add (cols i) (rows j)) (rows 0)

theorem effective_cube_ratio_height {g : Grid ℤ} (hg : g ∈ candidates) {B : ℤ}
    (n d : Fin 4 → ℤ) (num : ∀ k, 0 < n k ∧ n k ≤ B)
    (den : ∀ k, 0 < d k ∧ d k ≤ B)
    (frac : ∀ k, d k*(axes g k)^3 = n k*g 0 0^3) : (g 2 2)^3 < 2*B^4 := by
  let D := ∏ k, d k
  let rem (k : Fin 4) := ∏ i ∈ Finset.univ.erase k, d i
  have parts (k) : rem k*d k = D := Finset.prod_erase_mul _ _ (Finset.mem_univ k)
  have dp : 0 < D := Finset.prod_pos fun k _ => (den k).1
  have bp := (num 0).1.trans_le (num 0).2
  have budget (k) : rem k ≤ B^3 := by
    calc
      rem k ≤ ∏ _i ∈ Finset.univ.erase k, B :=
        Finset.prod_le_prod (fun i _ => (den i).1.le) (fun i _ => (den i).2)
      _ = _ := by simp
  have mult (k) : D*(axes g k)^3 = (rem k*n k)*g 0 0^3 := by
    rw [←parts k,mul_assoc,frac,←mul_assoc]
  have dvd (k) : g 0 0^3 ∣ D*(axes g k)^3 :=
    ⟨rem k*n k,(mult k).trans (mul_comm _ _)⟩
  have aa : g 0 0^3 ∣ D*g 0 0^3 := dvd_mul_left _ _
  have bound : g 0 0^3 ≤ D := Int.le_of_dvd dp (clear_cube_axes hg
    (by intro j; fin_cases j; exact aa; exact dvd 0; exact dvd 1)
    (by intro i; fin_cases i; exact aa; exact dvd 2; exact dvd 3))
  have small (k) (axp : 0 < axes g k) : (axes g k)^3 ≤ B^4 := by
    have ns : rem k*n k ≤ B^3*B :=
      mul_le_mul (budget k) (num k).2 (num k).1.le (pow_nonneg bp.le _)
    have bound' := (mul_le_mul_of_nonneg_right bound (pow_nonneg axp.le 3)).trans (mult k).le
    have mid : (axes g k)^3 ≤ rem k*n k :=
      (mul_le_mul_iff_right₀ (pow_pos (hg.1.2.1 0 0) 3)).mp (by
        simpa only [mul_comm (rem k*n k) (g 0 0^3)] using bound')
    exact mid.trans (by simpa only [pow_succ B 3] using ns)
  have h := small 1 (hg.1.2.1 0 2)
  have v := small 3 (hg.1.2.1 2 0)
  change (g 0 2)^3 ≤ B^4 at h
  change (g 2 0)^3 ≤ B^4 at v
  linarith only [h,v,hg.1.2.2.2.2 2 2,pow_pos (hg.1.2.1 0 0) 3]

/-- Number of surviving mixed forms after contracting a cluster of type
`(a,b)` on the component carrying the physical pole. -/
def outsideForms (a b : ℕ) : ℕ :=
  (3-a)*(3-b) + (if a > 0 then 3-b else 0) + (if b > 0 then 3-a else 0)

def phaseCount (a b : ℕ) : ℕ := 3^(9 - outsideForms a b - a*b)

def boundaryTotal (size : ℕ) (count : ℕ → ℕ → ℕ) : ℕ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    if a.val+b.val = size then Nat.choose 3 a.val * Nat.choose 3 b.val * count a.val b.val else 0

theorem boundary_ledger :
    ((List.range' 2 4).map (fun s => boundaryTotal s (fun _ _ => 1))) = [15,20,15,6] ∧
    ((List.range' 2 4).map (fun s => boundaryTotal s phaseCount)) = [171,1620,567,54] ∧
    ((List.range' 2 4).map (fun s => boundaryTotal s (fun a b => (phaseCount a b+1)/2))) =
      [93,820,291,30] := by
  decide +kernel

#print axioms primitive_cube_values
#print axioms unit_cross_pair
#print axioms mixed_weight_budget
#print axioms discriminant_rat
#print axioms zero_cell_discriminant
#print axioms root_discriminant_at_nonunit
#print axioms clear_cube_axes
#print axioms effective_cube_ratio_height
#print axioms boundary_ledger

end OMA.SemiMagicCubes.WholeSquareBallIntegrality
