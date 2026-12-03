import WholeSquareTwistCoupling

/-! An eight-cube control with six independent axial Picard classes. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistCouplingControl

open WholeSquareTwistCoupling
open WholeSquareProjectiveUniform (tag)

def root : Fin 3 → Fin 3 → ℤ := ![
  ![143149360782510,1431493607825100,3838501812030310],
  ![1288344247042590,1717792329390120,3886218175714390],
  ![4747772832027417,4790717597274417,0]]

def missing : ℤ := 163575115673822232681040437575006616515312060713
def value (i j : Fin 3) : ℤ := root i 0^3 + root 0 j^3 - root 0 0^3

theorem eight : (∀ i j, 0 < value i j) ∧ value.Injective2 ∧ (value 2 2=missing) ∧
    ∀ i j, (i,j) ≠ (2,2) → root i j > 0 ∧ root i j^3=value i j := by
  unfold Function.Injective2; decide +kernel

theorem noncube : ¬ ∃ z : ℤ, z^3=missing := by
  rintro ⟨z,h⟩
  have e : (z : ZMod 97)^3=(missing : ZMod 97) := by simpa using congrArg (fun x : ℤ => (x : ZMod 97)) h
  have no : ∀ t : ZMod 97, t^3 ≠ (missing : ZMod 97) := by decide +kernel
  exact no _ e

theorem primitive_eight : (Finset.univ : Finset (Fin 3 × Fin 3)).gcd
    (fun ij => (root ij.1 ij.2).natAbs) = 1 := by decide +kernel

theorem noncube_rat : ¬ ∃ z : ℚ, z^3=(missing : ℚ) := by
  rintro ⟨z,h⟩
  obtain ⟨k,hk⟩ := OMA.WitnessSearch.int_cube_of_rat_cube h.symm
  exact noncube ⟨k,hk.symm⟩

def primes : Fin 6 → ℕ := ![7,37,11,43,73,31]
def localRoot : Fin 6 → ℤ := ![3,18,7,1,42,1]

instance primeFact (i : Fin 6) : Fact (primes i).Prime :=
  ⟨(by decide +kernel : ∀ k, Nat.Prime (primes k)) i⟩

theorem local_cubes (i : Fin 6) : ∃ w : ℤ_[primes i], w^3=(missing : ℤ_[primes i]) := by
  have h : ∀ k, ¬ ((primes k : ℤ) ∣ 3*(localRoot k)^2) ∧
      ((primes k : ℤ) ∣ (localRoot k)^3-missing) := by decide +kernel
  exact SixGapSharpness.cube_of_mod_p (h i).1 (h i).2

/-- The first/last rows or columns, indexed by pairs (01,02,12) on each axis. -/
def lo : Fin 6 → ℤ := ![root 0 0,root 0 0,root 1 0,root 0 0,root 0 0,root 0 1]
def hi : Fin 6 → ℤ := ![root 1 0,root 2 0,root 2 0,root 0 1,root 0 2,root 0 2]
def gap (j : Fin 6) := hi j^3-lo j^3
def digits : Fin 6 → Fin 6 → ℕ := ![
  ![1,1,1,0,1,0], ![0,0,1,1,1,1], ![0,1,0,0,0,0],
  ![0,0,1,0,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1]]

theorem gap_vals (i j : Fin 6) : padicValRat (primes i) (gap j : ℚ) = digits i j := by
  have divs : ∀ i j, (primes i : ℤ)^(digits i j) ∣ gap j ∧
      ¬ (primes i : ℤ)^(digits i j+1) ∣ gap j := by decide +kernel
  rw [padicValRat.of_int,SixGapSharpness.padicValInt_eq (divs i j).1 (divs i j).2]

def tags (j : Fin 6) := tag ((lo j : ℚ)/(hi j : ℚ))

theorem tag_vals (i j : Fin 6) : padicValRat (primes i) (tags j) = digits i j := by
  have un : ∀ i j, ¬ (primes i : ℤ) ∣ lo j ∧ ¬ (primes i : ℤ) ∣ hi j := by decide +kernel
  have ne : ∀ j, lo j ≠ 0 ∧ hi j ≠ 0 ∧ gap j ≠ 0 := by decide +kernel
  have lo0 : (lo j : ℚ) ≠ 0 := by exact_mod_cast (ne j).1
  have hi0 : (hi j : ℚ) ≠ 0 := by exact_mod_cast (ne j).2.1
  have hg : (hi j : ℚ)^3-(lo j : ℚ)^3 ≠ 0 := by exact_mod_cast (ne j).2.2
  rw [tags,tag_val lo0 hi0 hg,← Int.cast_pow, ← Int.cast_pow, ← Int.cast_sub]
  change padicValRat (primes i) (gap j : ℚ) + _ - 4*_ = _
  rw [gap_vals,padicValRat.of_int,padicValRat.of_int,
    SixGapSharpness.padicValInt_eq (n:=0) (by simp) (by simpa using (un i j).1),
    SixGapSharpness.padicValInt_eq (n:=0) (by simp) (by simpa using (un i j).2)]; simp

theorem independent (n : Fin 6 → ℕ) {z : ℚ} (eq : ∏ j, tags j ^ n j = z^3) :
    ∀ j, 3 ∣ n j := by
  have ne : ∀ j, tags j ≠ 0 := by decide +kernel
  have prodVal {p : ℕ} [Fact p.Prime] (s : Finset (Fin 6)) :
      padicValRat p (∏ j ∈ s, tags j ^ n j) = ∑ j ∈ s, (n j : ℤ)*padicValRat p (tags j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,padicValRat.mul (pow_ne_zero _ (ne j))
        (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ne k)),padicValRat.pow,ih]
  have sums (i : Fin 6) : 3 ∣ (∑ j, (n j : ℤ)*(digits i j : ℤ)) := by
    simp_rw [← tag_vals]
    rw [← prodVal,eq,padicValRat.pow]; simp
  have a := sums 0; have b := sums 1; have c := sums 2
  have d := sums 3; have e := sums 4; have f := sums 5
  simp [digits, Fin.sum_univ_succ] at a b c d e f
  intro j; fin_cases j <;>
    first | (change 3 ∣ n 0; omega) | (change 3 ∣ n 1; omega) | (change 3 ∣ n 2; omega) |
      (change 3 ∣ n 3; omega) | (change 3 ∣ n 4; omega) | (change 3 ∣ n 5; omega)

#print axioms eight
#print axioms primitive_eight
#print axioms noncube_rat
#print axioms noncube
#print axioms local_cubes
#print axioms gap_vals
#print axioms tag_vals
#print axioms independent

end OMA.SemiMagicCubes.WholeSquareTwistCouplingControl

