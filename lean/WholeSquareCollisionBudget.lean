import WholeSquareCoupledDigit
import WholeSquareDetRatio
import WholeSquareMixedDivisors
import DeterminantCredit
import RootDeterminantDivisibility

/-! The moduli currently supplied by complete unit collisions also divide every
root offset times the mixed minor. This bounds what their product can prove
when it is compared with the real interval for the determinant pencil. -/
namespace OMA.SemiMagicCubes.WholeSquareCollisionBudget

open ResearchClaims WholeSquareMixedMinor WholeSquareCoupledDigit

/-- At five a common unit residue modulo five supplies a second digit. -/
def extra (p k : ℕ) : ℕ := if p = 5 ∧ k = 1 then 1 else 0

def exponent (g : Grid ℤ) (p k : ℕ) : ℕ :=
  (padicValInt p (SixGaps.gapProduct g) + extra p k) + k

def modulus (g : Grid ℤ) (P : Finset ℕ) (k : ℕ → ℕ) : ℤ :=
  ∏ p ∈ P, (p : ℤ) ^ exponent g p (k p)

def pencil (g : Grid ℤ) (r : ℤ) : ℤ :=
  5*(Matrix.of g).det - 9*r*minor g

theorem local_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {p k : ℕ} (prime : p.Prime)
    (away : p ≠ 3) (pos : 0 < k) {r : ℤ} (unit : ¬ (p : ℤ) ∣ r)
    (same : ∀ i j, (p : ℤ)^k ∣ g i j-r) :
    (p : ℤ)^exponent g p k ∣ pencil g r ∧
    ∀ i j, (p : ℤ)^exponent g p k ∣ minor g*(g i j-r) := by
  let _ : Fact p.Prime := ⟨prime⟩
  let n := padicValInt p (SixGaps.gapProduct g)
  have once (i j) : (p : ℤ) ∣ g i j-r := by
    simpa only [pow_one] using (pow_dvd_pow (p:ℤ) (show 1 ≤ k by omega)).trans (same i j)
  have val := minor_exact hg away unit once
  have offset (i j) : (p : ℤ)^exponent g p k ∣ minor g*(g i j-r) := by
    have le : n+extra p k ≤ padicValInt p (minor g) := by
      rw [val]
      by_cases h : p = 5
      · simp [extra,h,n]; split <;> omega
      · simp [extra,h,n]
    rw [exponent,pow_add]
    exact mul_dvd_mul ((pow_dvd_pow (p:ℤ) le).trans (padicValInt_dvd _)) (same i j)
  refine ⟨?_,offset⟩
  by_cases bonus : p=5 ∧ k=1
  · obtain ⟨rfl,rfl⟩ := bonus
    simpa [pencil,exponent,extra,Nat.add_assoc] using
      five_coupled_second_digit hg unit once n (padicValInt_dvd _)
  · simpa only [exponent,extra,if_neg bonus,Nat.add_zero,pencil] using
      (common_residue_powers hg prime away unit pos same n (padicValInt_dvd _)).2.2

/-- All chosen prime powers can be used simultaneously for the same integer r. -/
theorem product_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {P : Finset ℕ} {k : ℕ → ℕ}
    {r : ℤ} (prime : ∀ p ∈ P, p.Prime) (away : ∀ p ∈ P, p ≠ 3)
    (pos : ∀ p ∈ P, 0 < k p) (unit : ∀ p ∈ P, ¬ (p : ℤ) ∣ r)
    (same : ∀ p ∈ P, ∀ i j, (p : ℤ)^(k p) ∣ g i j-r) :
    modulus g P k ∣ pencil g r ∧
    ∀ i j, modulus g P k ∣ minor g*(g i j-r) := by
  have h p (hp : p ∈ P) := local_dvd hg (prime p hp) (away p hp) (pos p hp) (unit p hp) (same p hp)
  exact ⟨DeterminantCredit.combine_primes _ prime fun p hp => (h p hp).1,
    fun i j => DeterminantCredit.combine_primes _ prime fun p hp => (h p hp).2 i j⟩

/-- Nine distinct integer roots in a common congruence class, after scaling by K,
occupy at least eight spacings between their least and greatest entries. -/
theorem nine_spacings {g : Grid ℤ} (hg : SortedRootGrid g) {M K r : ℤ} (kp : 0 < K)
    (divides : ∀ i j, M ∣ K*(g i j-r)) : 8*M ≤ K*(g 2 2-g 0 0) := by
  let v (p : Fin 3 × Fin 3) := K*(g p.1 p.2-g 0 0)
  have above (p : Fin 3 × Fin 3) : g 0 0 ≤ g p.1 p.2 :=
    ((hg.2.2.1 0).monotone (Fin.zero_le p.2)).trans
      ((hg.2.2.2.1 p.2).monotone (Fin.zero_le p.1))
  have below (p : Fin 3 × Fin 3) : g p.1 p.2 ≤ g 2 2 :=
    ((hg.2.2.1 p.1).monotone (show p.2 ≤ 2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show p.1 ≤ 2 by omega))
  have nonneg (p) : 0 ≤ v p := mul_nonneg kp.le (sub_nonneg.mpr (above p))
  have dv (p) : M ∣ v p := by
    change M ∣ K*(g p.1 p.2-g 0 0)
    rw [show K*(g p.1 p.2-g 0 0)=K*(g p.1 p.2-r)-K*(g 0 0-r) by ring]
    exact dvd_sub (divides _ _) (divides _ _)
  by_contra! h
  have mp : 0 < M := by
    have := nonneg (2,2)
    change 0 ≤ K*(g 2 2-g 0 0) at this
    omega
  have exactQ p := Int.mul_ediv_cancel' (dv p)
  have bounds (p) : 0 ≤ v p / M ∧ v p / M < 8 := by
    refine ⟨Int.ediv_nonneg (nonneg p) mp.le, ?_⟩
    apply lt_of_mul_lt_mul_left _ mp.le
    rw [exactQ]
    have upper := mul_le_mul_of_nonneg_left (sub_le_sub_right (below p) (g 0 0)) kp.le
    dsimp [v]
    linarith only [upper,h]
  let encode (p : Fin 3 × Fin 3) : Fin 8 := ⟨(v p/M).toNat, by have := bounds p; omega⟩
  have inj : Function.Injective encode := by
    intro x y he
    have eq := congrArg Fin.val he
    change (v x/M).toNat = (v y/M).toNat at eq
    have same : v x / M = v y / M := by have := bounds x; have := bounds y; omega
    have vv : v x = v y := by rw [← exactQ x, ← exactQ y, same]
    have roots := mul_left_cancel₀ kp.ne' vv
    have pair := hg.1 (sub_left_inj.mp roots)
    exact Prod.ext pair.1 pair.2
  have card := Fintype.card_le_of_injective encode inj
  norm_num at card


/-- All complete-collision digits and the universal factor 36 fit into
one eighth of the scaled root span, for every common representative r. -/
theorem budget {g : Grid ℤ} (hg : SortedRootGrid g) {P : Finset ℕ} {k : ℕ → ℕ}
    {r : ℤ} (prime : ∀ p ∈ P, p.Prime) (away : ∀ p ∈ P, p ≠ 3)
    (pos : ∀ p ∈ P, 0 < k p) (unit : ∀ p ∈ P, ¬ (p : ℤ) ∣ r)
    (same : ∀ p ∈ P, ∀ i j, (p : ℤ)^(k p) ∣ g i j-r) :
    lcm (36 : ℤ) (modulus g P k) ∣ pencil g r ∧
    8*lcm (36 : ℤ) (modulus g P k) ≤ minor g*(g 2 2-g 0 0) := by
  have h := product_dvd hg prime away pos unit same
  have dv := (WholeSquareMixedDivisors.normalized_minor hg).1
  have j : (36:ℤ) ∣ pencil g r := dvd_sub
    (dvd_mul_of_dvd_right (RootDeterminant.sortedRootGrid_det hg) _)
    (dvd_mul_of_dvd_right dv _)
  exact ⟨lcm_dvd j h.1, nine_spacings hg (minor_pos_int hg) (r:=r) fun i j =>
    lcm_dvd (dvd_mul_of_dvd_left dv _) (h.2 i j)⟩

/-- The actual integer tested at the least root is positive and below the real
upper endpoint. The modulus guaranteed by all complete collisions falls short
of that endpoint by a factor of at least 72. -/
theorem endpoint {g : Grid ℤ} (hg : SortedRootGrid g) {P : Finset ℕ} {k : ℕ → ℕ}
    (prime : ∀ p ∈ P, p.Prime) (away : ∀ p ∈ P, p ≠ 3)
    (pos : ∀ p ∈ P, 0 < k p) (unit : ∀ p ∈ P, ¬ (p : ℤ) ∣ g 0 0)
    (same : ∀ p ∈ P, ∀ i j, (p : ℤ)^(k p) ∣ g i j-g 0 0) :
    let M := lcm (36 : ℤ) (modulus g P k)
    let upper := 9*(g 2 2-g 0 0)*minor g
    M ∣ pencil g (g 0 0) ∧ 0 < pencil g (g 0 0) ∧
      pencil g (g 0 0) < upper ∧ 72*M ≤ upper := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k j l e
      apply hg.1
      change (g i j : ℝ) = g k l at e
      exact_mod_cast e
    · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
    · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
    · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
    · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j
  have realBounds := WholeSquareDetRatio.grid_ratio_bounds hf
  have ends : 9*g 0 0*minor g < 5*(Matrix.of g).det ∧
      5*(Matrix.of g).det < 9*g 2 2*minor g := by
    simp only [Matrix.det_fin_three,Matrix.of_apply,f,minor,m] at realBounds ⊢
    exact_mod_cast realBounds
  obtain ⟨divisor,span⟩ := budget hg prime away pos unit same
  refine ⟨divisor,sub_pos.mpr ends.1,?_,?_⟩
  · dsimp [pencil]
    nlinarith only [ends.2]
  · nlinarith only [span]


#print axioms local_dvd
#print axioms product_dvd
#print axioms nine_spacings
#print axioms budget
#print axioms endpoint

end OMA.SemiMagicCubes.WholeSquareCollisionBudget
