import WholeSquareArrangementCross
import WitnessSearch

/-! Whole-family controls for cross-only height bounds and the equal-cell loci. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementCross

open ResearchClaims

def firstLine (n : ℕ) : Fin 3 → ℕ := ![n,2*n+1,3*n]
def secondLine (n : ℕ) : Fin 3 → ℕ := ![n,4*n+1,5*n]

def sampleValues (n : ℕ) : Grid ℤ :=
  complete (fun i => (firstLine n i : ℤ)^3) (fun j => (secondLine n j : ℤ)^3) ((n : ℤ)^3)

private theorem first_pos_mono {n : ℕ} (hn : 2 ≤ n) : StrictMono (firstLine n) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [firstLine,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> omega

private theorem first_bounds (n : ℕ) (hn : 2 ≤ n) (i : Fin 3) : n ≤ firstLine n i ∧ firstLine n i ≤ 3*n := by
  fin_cases i <;> simp [firstLine, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;> omega

private theorem wide_columns (n : ℕ) (hn : 2 ≤ n) {j l : Fin 3} (e : j < l) :
    (secondLine n j : ℤ)^3+(3*(n:ℤ))^3 < (secondLine n l : ℤ)^3+(n:ℤ)^3 := by
  have t : 0 < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
  have t3 : 0 < (n : ℤ)^3 := pow_pos t _
  have v : 2*((4*n+1 : ℕ) : ℤ) ≤ 9*(n:ℤ) := by exact_mod_cast (by omega : 2*(4*n+1)≤9*n)
  have w : 4*(n:ℤ) ≤ (4*n+1 : ℕ) := by exact_mod_cast (Nat.le_succ (4*n))
  have mo : StrictMono (fun z : ℤ => z^3) := Odd.strictMono_pow (by decide : Odd 3)
  have v' := mo.monotone v
  have w' := mo.monotone w
  push_cast at v' w'
  fin_cases j <;> fin_cases l <;> norm_num at e <;>
    norm_num [secondLine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    nlinarith only [t3,v',w']

/-- The five cross cubes admit positive distinct additive completions with both
primitive line heights growing. The completion here imposes only the cross cubes. -/
theorem sample_positive_distinct (n : ℕ) (hn : 2 ≤ n) :
    (∀ i, sampleValues n i 0 = (firstLine n i : ℤ)^3) ∧
    (∀ j, sampleValues n 0 j = (secondLine n j : ℤ)^3) ∧
    (∀ i j, 0 < sampleValues n i j) ∧ Function.Injective2 (sampleValues n) := by
  have n0 : 0 < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
  have mo : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have lo (i : Fin 3) : (n : ℤ)^3 ≤ (firstLine n i : ℤ)^3 :=
    mo.monotone (by exact_mod_cast (first_bounds n hn i).1)
  have hi (i : Fin 3) : (firstLine n i : ℤ)^3 ≤ (3*(n:ℤ))^3 :=
    mo.monotone (by exact_mod_cast (first_bounds n hn i).2)
  have y (i j : Fin 3) : sampleValues n i j =
      (firstLine n i : ℤ)^3+(secondLine n j : ℤ)^3-(n:ℤ)^3 := rfl
  have sep {j l : Fin 3} (e : j < l) (i k : Fin 3) : sampleValues n i j < sampleValues n k l := by
    linarith only [y i j,y k l,hi i,lo k,wide_columns n hn e]
  refine ⟨?_,?_,?_,?_⟩
  · intro i; simp [sampleValues, complete, secondLine]
  · intro j; simp [sampleValues, complete, firstLine]
  · intro i j
    have pos : 0 < (secondLine n j : ℤ) := by fin_cases j <;> simp [secondLine,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> omega
    linarith only [y i j,lo i,pow_pos pos 3]
  · intro i k j l h
    rcases lt_trichotomy j l with a | b | c
    · exact False.elim ((ne_of_lt (sep a i k)) h)
    · subst l
      have eq : (firstLine n i : ℤ)^3=(firstLine n k : ℤ)^3 := by linarith only [h,y i j,y k j]
      have e : firstLine n i=firstLine n k := by exact_mod_cast mo.injective eq
      exact ⟨(first_pos_mono hn).injective e,rfl⟩
    · exact False.elim ((ne_of_lt (sep c k i)) h.symm)

private theorem content_kn1 (n k l : ℕ) : lineContent ![n,k*n+1,l*n]=1 := by
  have h : n.Coprime (k*n+1) := by
    rw [add_comm]
    exact (Nat.coprime_add_mul_right_right n 1 k).mpr (Nat.coprime_one_right n)
  exact (h.coprime_dvd_right (Nat.gcd_dvd_left _ (l*n))).gcd_eq_one

theorem sample_two_heights (M : ℕ) : ∃ n : ℕ, 2≤n ∧ M<lineHeight (firstLine n) ∧
    M<lineHeight (secondLine n) := by
  let n := M+2
  refine ⟨n,by omega,?_,?_⟩
  · calc
      M < 3*n := by dsimp [n]; omega
      _ = firstLine n 2 / lineContent (firstLine n) := by
        rw [show lineContent (firstLine n)=1 from content_kn1 n 2 3, Nat.div_one]
        rfl
      _ ≤ _ := quotient_le_height _ _
  · calc
      M < 5*n := by dsimp [n]; omega
      _ = secondLine n 2 / lineContent (secondLine n) := by
        rw [show lineContent (secondLine n)=1 from content_kn1 n 4 5, Nat.div_one]
        rfl
      _ ≤ _ := quotient_le_height _ _

theorem sample_corner (n : ℕ) : sampleValues n 2 2 = 151*(n : ℤ)^3 := by
  simp [sampleValues, complete, firstLine, secondLine, Matrix.cons_val_two]
  ring

theorem sample_corner_not_cube (n : ℕ) (hn : 0 < n) :
    ¬ ∃ x : ℚ, (sampleValues n 2 2 : ℚ) = x^3 := by
  rintro ⟨x, hx⟩
  have nq : 0 < (n : ℚ) := by exact_mod_cast hn
  rw [sample_corner] at hx
  push_cast at hx
  have z : ((151 : ℤ) : ℚ) = (x/(n : ℚ))^3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero _ nq.ne')]
    exact hx
  obtain ⟨k, hk⟩ := OMA.WitnessSearch.int_cube_of_rat_cube z
  have mo : StrictMono (fun z : ℤ => z^3) := Odd.strictMono_pow (by decide : Odd 3)
  have lo : (5 : ℤ) < k := mo.lt_iff_lt.mp (by rw [← hk]; norm_num)
  have hi : k < (6 : ℤ) := mo.lt_iff_lt.mp (by rw [← hk]; norm_num)
  omega

/-- The complement of the zero-cell divisors still contains the plane with equal columns. -/
theorem row_constant_cubes (a : Fin 3 → ℚ) (pos : ∀ i, 0 < a i) :
    (∀ i _j : Fin 3, 0 < a i) ∧
    ∀ i _j k _l : Fin 3, a i^3+a k^3=a i^3+a k^3 :=
  ⟨fun i _ => pos i,fun _ _ _ _ => rfl⟩

/-- On the line with equal columns and row roots `s,t,s+t`,
two rows can vanish only at the zero vector. -/
theorem line_two_zero {K : Type} [AddGroup K] (s t : K) {i j : Fin 3} (ij : i ≠ j)
    (hi : (![s,t,s+t] : Fin 3 → K) i = 0)
    (hj : (![s,t,s+t] : Fin 3 → K) j = 0) : s = 0 ∧ t = 0 := by
  fin_cases i <;> fin_cases j <;> simp at ij <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hi hj <;>
    first | exact ⟨hi,hj⟩ | exact ⟨hj,hi⟩ |
      exact ⟨hi,by simpa [hi] using hj⟩ | exact ⟨hj,by simpa [hj] using hi⟩ |
      exact ⟨by simpa [hi] using hj,hi⟩ | exact ⟨by simpa [hj] using hi,hj⟩

#print axioms sample_positive_distinct
#print axioms sample_two_heights
#print axioms sample_corner
#print axioms sample_corner_not_cube
#print axioms row_constant_cubes
#print axioms line_two_zero

end OMA.SemiMagicCubes.WholeSquareArrangementCross
