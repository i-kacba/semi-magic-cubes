import Mathlib

/-! Denominator bounds for ordinary slopes with fixed integral endpoints.
The arithmetic applies to the complete perimeter of an eight-cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeDenominators

def slope (a x b : ℚ) : ℚ := (x-a)/(b-a)

private theorem divInt_den_dvd (n d : ℤ) :
    ((n:ℚ)/(d:ℚ)).den ∣ d.natAbs := by
  rw [← Rat.divInt_eq_div]
  exact Int.ofNat_dvd_left.mp (Rat.den_dvd n d)

private theorem linear_den (a b : ℤ) (x : ℚ) :
    ((a:ℚ)+(b:ℚ)*x).den ∣ x.den := by
  let d := x.den
  let n := x.num
  have dn : (d:ℚ)≠0 := by exact_mod_cast x.den_nz
  have e : (a:ℚ)+(b:ℚ)*x = ((a*(d:ℤ)+b*n:ℤ):ℚ)/(d:ℚ) := by
    apply (eq_div_iff dn).mpr
    push_cast
    calc
      _ = (a:ℚ)*(d:ℚ)+(b:ℚ)*(x*(d:ℚ)) := by ring
      _ = _ := by rw [show x*(d:ℚ)=(n:ℚ) from Rat.mul_den_eq_num x]
  rw [e]
  simpa using divInt_den_dvd (a*(d:ℤ)+b*n) (d:ℤ)

private theorem one_sub_den_dvd (x : ℚ) : (1-x).den ∣ x.den := by
  simpa [sub_eq_add_neg] using linear_den 1 (-1) x

theorem reverse_den {a x b : ℚ} (h : b≠a) : (slope b x a).den = (slope a x b).den := by
  have e : slope b x a = 1-slope a x b := by
    unfold slope
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
    ring
  rw [e]
  apply Nat.dvd_antisymm (one_sub_den_dvd _)
  have f : 1-(1-slope a x b)=slope a x b := by ring
  simpa only [f] using one_sub_den_dvd (1-slope a x b)

theorem translated_cube_den {x y : ℚ} {k : ℤ} (h : y^3-x^3=(k:ℚ)) :
    x.den=y.den := by
  have eq₁ : (k:ℚ)+((1:ℤ):ℚ)*x^3=y^3 := by push_cast; linear_combination -h
  have eq₂ : ((-k:ℤ):ℚ)+((1:ℤ):ℚ)*y^3=x^3 := by push_cast; linear_combination h
  have yx := linear_den k 1 (x^3)
  have xy := linear_den (-k) 1 (y^3)
  rw [eq₁, Rat.den_pow, Rat.den_pow] at yx
  rw [eq₂, Rat.den_pow, Rat.den_pow] at xy
  have dvd (a b : ℕ) (h : a^3 ∣ b^3) : a ∣ b :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mp h
  exact Nat.dvd_antisymm (dvd _ _ xy) (dvd _ _ yx)

theorem integer_endpoints {a b : ℤ} (h : b≠a) (x : ℚ) :
    x.den ∣ (slope a x b).den ∧
      (slope a x b).den ∣ x.den*(b-a).natAbs := by
  have ne : (b:ℚ)-(a:ℚ)≠0 := by exact_mod_cast sub_ne_zero.mpr h
  have e : (slope a x b)*((b:ℚ)-a)=x-a := div_mul_cancel₀ _ ne
  constructor
  · have eq : (a:ℚ)+((b-a:ℤ):ℚ)*slope a x b=x := by push_cast; linear_combination e
    simpa only [eq] using linear_den a (b-a) (slope a x b)
  · let d := x.den
    let n := x.num
    have dn : (d:ℚ)≠0 := by exact_mod_cast x.den_nz
    have zd : (((d:ℤ)*(b-a):ℤ):ℚ)≠0 := by push_cast; exact mul_ne_zero dn ne
    have eq : slope a x b = ((n-a*(d:ℤ):ℤ):ℚ)/(((d:ℤ)*(b-a):ℤ):ℚ) := by
      apply (eq_div_iff zd).mpr
      push_cast
      calc
        _ = (slope a x b*((b:ℚ)-a))*(d:ℚ) := by ring
        _ = _ := by rw [e,sub_mul,show x*(d:ℚ)=(n:ℚ) from Rat.mul_den_eq_num x]
    rw [eq]
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using divInt_den_dvd (n-a*(d:ℤ)) ((d:ℤ)*(b-a))

/-- The lcm for the interpolating roots divides the lcm for the corresponding
slopes, and they differ by a factor dividing the lcm of the fixed widths. -/
theorem exterior_lcm {n : ℕ} (a b : Fin n → ℤ) (ne : ∀ i, b i≠a i) (x : Fin n → ℚ) :
    let L := Finset.univ.lcm (fun i => (x i).den)
    let Q := Finset.univ.lcm (fun i => (slope (a i) (x i) (b i)).den)
    let W := Finset.univ.lcm (fun i => (b i-a i).natAbs)
    L ∣ Q ∧ Q ∣ L*W := by
  dsimp only
  constructor
  · apply Finset.lcm_dvd
    intro i hi
    exact (integer_endpoints (ne i) (x i)).1.trans (Finset.dvd_lcm hi)
  · apply Finset.lcm_dvd
    intro i hi
    exact (integer_endpoints (ne i) (x i)).2.trans
      (Nat.mul_dvd_mul (Finset.dvd_lcm hi) (Finset.dvd_lcm hi))

/-- The interval control for the four fixed corners \(1,9,10,12\). -/
theorem fixed_corner_exterior_lcm (x : Fin 4 → ℚ) :
    let a : Fin 4 → ℤ := ![1,10,1,9]
    let b : Fin 4 → ℤ := ![9,12,10,12]
    let L := Finset.univ.lcm (fun i => (x i).den)
    let Q := Finset.univ.lcm (fun i => (slope (a i) (x i) (b i)).den)
    L ∣ Q ∧ Q ∣ L*72 := by
  intro a b L Q
  have h : ∀ i, b i≠a i := by decide
  have w : (Finset.univ.lcm (fun i => (b i-a i).natAbs))=72 := by decide
  simpa only [w] using exterior_lcm a b h x

private theorem int_slope_den {x y z : ℤ} (h : z≠x) :
    (slope x y z).den = (z-x).natAbs / Int.gcd (z-x) (y-x) := by
  unfold slope
  rw [← Int.cast_sub, ← Int.cast_sub, ← Rat.divInt_eq_div, Rat.den_divInt]
  simp [sub_ne_zero.mpr h]

/-- Every permutation of a triple with fixed endpoints \(1,10\) and an
intermediate coordinate in \([2,8]\) retains a large denominator. The
entries here are scaled by the denominator \(D\) of the middle root. -/
theorem permutation_height {D : ℕ} {N : ℤ}
    (dp : 0<D) (lo : 2*(D:ℤ)≤N) (hi : N≤8*(D:ℤ))
    (cp : IsCoprime N (D:ℤ)) (e : Fin 3 ≃ Fin 3) :
    let x : Fin 3 → ℤ := ![(D:ℤ),N,10*(D:ℤ)]
    D ≤ 9*(slope (x (e 0)) (x (e 1)) (x (e 2))).den := by
  intro x
  have dist (i j : Fin 3) (ij : i≠j) : D ≤ (x j-x i).natAbs := by
    fin_cases i <;> fin_cases j <;> simp [x] at ij ⊢ <;> omega
  have ej : e 0≠e 2 := e.injective.ne (by decide)
  have size := dist (e 0) (e 2) ej
  have nz : x (e 2) ≠ x (e 0) := by
    intro eq
    rw [eq,sub_self] at size
    omega
  let d := Int.gcd (x (e 2)-x (e 0)) (x (e 1)-x (e 0))
  have marks (k : Fin 3) : (d:ℤ) ∣ x (e k)-x (e 0) := by
    fin_cases k
    · simp
    · exact Int.gcd_dvd_right _ _
    · exact Int.gcd_dvd_left _ _
  have all (i j : Fin 3) : (d:ℤ) ∣ x i-x j := by
    rw [show x i-x j=(x i-x (e 0))-(x j-x (e 0)) by ring]
    exact dvd_sub (by simpa using marks (e.symm i)) (by simpa using marks (e.symm j))
  have dl : (d:ℤ) ∣ N-(D:ℤ) := all 1 0
  have dr : (d:ℤ) ∣ 9*(D:ℤ) := by
    have h := all 2 0
    change (d:ℤ) ∣ 10*(D:ℤ)-(D:ℤ) at h
    convert h using 1
    ring
  obtain ⟨u,v,bz⟩ := cp
  have e9 : (9:ℤ)=(9*u)*(N-(D:ℤ))+(u+v)*(9*(D:ℤ)) := by linear_combination -9*bz
  have dd : (d:ℤ) ∣ 9 := by rw [e9]; exact dvd_add (dl.mul_left _) (dr.mul_left _)
  have ceiling : d≤9 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd_left.mp dd)
  have div : d ∣ (x (e 2)-x (e 0)).natAbs := Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
  have exact_size : (slope (x (e 0)) (x (e 1)) (x (e 2))).den*d = (x (e 2)-x (e 0)).natAbs := by
    rw [int_slope_den nz, Nat.div_mul_cancel div]
  rw [← exact_size] at size
  exact size.trans (by rw [mul_comm 9]; exact Nat.mul_le_mul_left _ ceiling)

#print axioms reverse_den
#print axioms translated_cube_den
#print axioms integer_endpoints
#print axioms exterior_lcm
#print axioms fixed_corner_exterior_lcm
#print axioms permutation_height

end OMA.SemiMagicCubes.WholeSquareOuterSlopeDenominators
