import WholeSquareCubicSlopeGrid

/-! The derivative subresultant of an actual root cubic gives simultaneous
square-depth congruences for the three matched pairs in translated rows. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslateSubresultant

open ResearchClaims WholeSquareCubicSlopeDet

def lead (a b c : ℤ) := (a+b+c)^2-3*(a*b+a*c+b*c)
def tail (a b c : ℤ) := (a+b+c)*(a*b+a*c+b*c)-9*a*b*c

theorem derivative_remainder (a b c z : ℤ) :
    9*((z-a)*(z-b)*(z-c)) +
      (a+b+c-3*z)*((z-b)*(z-c)+(z-a)*(z-c)+(z-a)*(z-b)) =
      tail a b c - 2*lead a b c*z := by
  unfold lead tail
  ring

/-- At the doubled midpoint the error is divisible by the square of
the ordinary endpoint gap. -/
theorem midpoint_error (a b c : ℤ) :
    lead a b c*(a+b)-tail a b c=(b-a)^2*(a+b-2*c) := by
  unfold lead tail
  ring

def certificate (a b c d e f L : ℤ) : ℤ :=
  (tail d e f)^3*(lead a b c)^3-(tail a b c)^3*(lead d e f)^3 -
    8*L*(lead a b c)^3*(lead d e f)^3

private theorem cube_sub_dvd {q x y : ℤ} (h : q∣x-y) : q∣x^3-y^3 := by
  rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring]
  exact dvd_mul_of_dvd_left h _

/-- Each gap supplies its full square depth, without a unit assumption
on the leading coefficients or on the matched roots. -/
theorem matched_square_dvd {a b c d e f L : ℤ}
    (first : d^3-a^3=L) (second : e^3-b^3=L) :
    ((Int.gcd (b-a) (e-d) : ℤ)^2) ∣ certificate a b c d e f L := by
  let m : ℤ := Int.gcd (b-a) (e-d)
  let A := lead a b c
  let B := tail a b c
  let U := lead d e f
  let V := tail d e f
  let x := a+b
  let y := d+e
  have bx : m^2∣(b-a)^2 := pow_dvd_pow_of_dvd (Int.gcd_dvd_left _ _) 2
  have by' : m^2∣(e-d)^2 := pow_dvd_pow_of_dvd (Int.gcd_dvd_right _ _) 2
  have mx : m^2 ∣ B-A*x := by
    have e₀ : A*x-B=(b-a)^2*(a+b-2*c) := midpoint_error a b c
    rw [show B-A*x=-((b-a)^2*(a+b-2*c)) by linarith only [e₀]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left bx _)
  have my : m^2 ∣ V-U*y := by
    have e₀ : U*y-V=(e-d)^2*(d+e-2*f) := midpoint_error d e f
    rw [show V-U*y=-((e-d)^2*(d+e-2*f)) by linarith only [e₀]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left by' _)
  have g : m^2 ∣ y^3-x^3-8*L := by
    have eq : y^3-x^3-8*L=3*x*(b-a)^2-3*y*(e-d)^2 := by
      dsimp [x,y]
      linear_combination 4*first+4*second
    rw [eq]
    exact dvd_sub (bx.mul_left _) (by'.mul_left _)
  change m^2 ∣ V^3*A^3-B^3*U^3-8*L*A^3*U^3
  rw [show V^3*A^3-B^3*U^3-8*L*A^3*U^3 =
      (V^3-(U*y)^3)*A^3-(B^3-(A*x)^3)*U^3+(y^3-x^3-8*L)*(A^3*U^3) by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left (cube_sub_dvd my) _)
    (dvd_mul_of_dvd_left (cube_sub_dvd mx) _)) (dvd_mul_of_dvd_left g _)

def rowCert (x y : Fin 3 → ℤ) (L : ℤ) : ℤ :=
  certificate (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) L

def pairGcd (x y : Fin 3 → ℤ) (i : Fin 3) : ℕ :=
  Int.gcd (x (prev i)-x (next i)) (y (prev i)-y (next i))

theorem all_matched {x y : Fin 3 → ℤ} {L : ℤ} (shift : ∀ j,y j^3-x j^3=L) (i : Fin 3) :
    ((pairGcd x y i : ℤ)^2) ∣ rowCert x y L := by
  have A (z : Fin 3 → ℤ) :
      lead (z (next i)) (z (prev i)) (z i)=lead (z 0) (z 1) (z 2) := by
    rcases three_cases i with rfl | rfl | rfl <;>
      simp only [next_zero,next_one,next_two,prev_zero,prev_one,prev_two,lead] <;> ring
  have B (z : Fin 3 → ℤ) :
      tail (z (next i)) (z (prev i)) (z i)=tail (z 0) (z 1) (z 2) := by
    rcases three_cases i with rfl | rfl | rfl <;>
      simp only [next_zero,next_one,next_two,prev_zero,prev_one,prev_two,tail] <;> ring
  have v := matched_square_dvd (c:=x i) (f:=y i) (shift (next i)) (shift (prev i))
  simpa only [pairGcd,rowCert,certificate,A,B] using v

theorem matched_lcm {x y : Fin 3 → ℤ} {L : ℤ} (shift : ∀ j,y j^3-x j^3=L) :
    ((Nat.lcm ((pairGcd x y 0)^2) (Nat.lcm ((pairGcd x y 1)^2) ((pairGcd x y 2)^2)) : ℕ):ℤ)
      ∣ rowCert x y L := by
  have d (i : Fin 3) : (pairGcd x y i)^2 ∣ (rowCert x y L).natAbs :=
    Int.ofNat_dvd_left.mp (by simpa only [Nat.cast_pow] using all_matched shift i)
  exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (d 0) (Nat.lcm_dvd (d 1) (d 2)))

theorem grid_pair {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : Fin 3) :
    ((pairGcd (g i) (g k) j : ℤ)^2) ∣ rowCert (g i) (g k) (g k 0^3-g i 0^3) :=
  all_matched (fun c => by linarith only [AxialSearch.rectangle hg i k c 0]) j

open scoped BigOperators

def offDiagonal (H K L : ℤ) := (L^2-H^2)*(L^2-K^2)*(L^2-(K-H)^2)

/-- The monic cube-value resultant split into the three matched factors
and the six cross factors. The formula only needs the additive values. -/
theorem cube_resultant {x y : Fin 3 → ℤ} {L : ℤ} (shift : ∀ j,y j-x j=L) :
    (∏ j, ∏ k, (y j-x k)) =
      L^3*offDiagonal (x 1-x 0) (x 2-x 0) L := by
  have move (j : Fin 3) : y j=x j+L := by linarith only [shift j]
  simp only [Fin.prod_univ_three, move, offDiagonal]
  ring

/-- After removing the three matched factors, the gcd at depth L squared
is already the gcd with the common cube-value discriminant. -/
theorem offDiagonal_gcd (H K L : ℤ) :
    Int.gcd (L^2) (offDiagonal H K L) = Int.gcd (L^2) ((H*K*(K-H))^2) := by
  let A := L^2
  let B := offDiagonal H K L
  let C := (H*K*(K-H))^2
  have m : A∣B+C := by
    refine ⟨L^4-L^2*(H^2+K^2+(K-H)^2)+
      (H^2*K^2+H^2*(K-H)^2+K^2*(K-H)^2),?_⟩
    unfold A B C offDiagonal
    ring
  change Int.gcd A B = Int.gcd A C
  apply Nat.dvd_antisymm
  · have d : (Int.gcd A B:ℤ) ∣ B+C := (Int.gcd_dvd_left _ _).trans m
    have e : (Int.gcd A B:ℤ) ∣ (Int.gcd A C:ℤ) :=
      Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
        (by simpa only [add_sub_cancel_left] using dvd_sub d (Int.gcd_dvd_right A B))
    exact_mod_cast e
  · have d : (Int.gcd A C:ℤ) ∣ B+C := (Int.gcd_dvd_left _ _).trans m
    have e : (Int.gcd A C:ℤ) ∣ (Int.gcd A B:ℤ) :=
      Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
        (by simpa only [add_sub_cancel_right] using dvd_sub d (Int.gcd_dvd_right A C))
    exact_mod_cast e

#print axioms derivative_remainder
#print axioms midpoint_error
#print axioms matched_square_dvd
#print axioms all_matched
#print axioms matched_lcm
#print axioms grid_pair
#print axioms cube_resultant
#print axioms offDiagonal_gcd

end OMA.SemiMagicCubes.WholeSquareTranslateSubresultant
