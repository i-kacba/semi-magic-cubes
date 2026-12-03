import WholeSquareTransversalSumIncidence

/-! Distinct integer values with a common cubic level and with content
one on every original line. -/
namespace OMA.SemiMagicCubes.WholeSquareLineSectionControl

open WholeSquareTransversalSum (Cell Common)

def base : Fin 3 → Fin 3 → ℤ :=
  ![![27,64,125],![64,125,27],![125,27,64]]

def shift : Fin 3 → Fin 3 → ℤ :=
  ![![1,2,-3],![4,7,-11],![-5,-9,14]]

def modulus : ℤ := 10*52*990*44*198*1294

def values (D n : ℤ) (v : Cell) :=
  base v.1 v.2*n^3+D*shift v.1 v.2

theorem common (D n : ℤ) : Common (values D n) ((6*n)^3) := by
  constructor
  · intro i
    fin_cases i <;> simp [values,base,shift,Fin.sum_univ_three] <;> ring
  · intro j
    fin_cases j <;> simp [values,base,shift,Fin.sum_univ_three] <;> ring

private theorem base_pos : ∀ i j : Fin 3, 1 ≤ base i j := by decide

private theorem shift_bound : ∀ i j : Fin 3, -14 ≤ shift i j ∧ shift i j ≤ 14 := by decide

private theorem shift_inj : ∀ u v : Cell, shift u.1 u.2=shift v.1 v.2 → u=v := by decide

theorem positive {D n : ℤ} (Dp : 0<D) (large : 28*D<n^3) (v : Cell) :
    0<values D n v := by
  have np : 0≤n^3 := by linarith
  have left := mul_le_mul_of_nonneg_right (base_pos v.1 v.2) np
  have right := mul_le_mul_of_nonneg_left (shift_bound v.1 v.2).1 Dp.le
  dsimp [values]
  linarith only [left,right,large,Dp]

theorem distinct {D n : ℤ} (Dp : 0<D) (large : 28*D<n^3) :
    Function.Injective (values D n) := by
  have ordered {u v : Cell} (lt : base u.1 u.2<base v.1 v.2) :
      values D n u<values D n v := by
    have np : 0≤n^3 := by linarith
    have gap : 1≤base v.1 v.2-base u.1 u.2 := by omega
    have shiftDiff : -28 ≤ shift v.1 v.2-shift u.1 u.2 := by
      linarith only [(shift_bound v.1 v.2).1,(shift_bound u.1 u.2).2]
    have high := mul_le_mul_of_nonneg_right gap np
    have low := mul_le_mul_of_nonneg_left shiftDiff Dp.le
    apply sub_pos.mp
    calc
      0 < n^3-28*D := sub_pos.mpr large
      _ ≤ (base v.1 v.2-base u.1 u.2)*n^3+D*(shift v.1 v.2-shift u.1 u.2) := by
        linarith only [high,low]
      _ = values D n v-values D n u := by unfold values; ring
  intro u v euv
  rcases lt_trichotomy (base u.1 u.2) (base v.1 v.2) with e|e|e
  · exact ((ordered e).ne euv).elim
  · apply shift_inj u v
    unfold values at euv
    rw [e,add_right_inj] at euv
    exact mul_left_cancel₀ Dp.ne' euv
  · exact ((ordered e).ne euv.symm).elim

private theorem det_control {a b x y D n : ℤ} (det : a*y-b*x∣D)
    (cop : Int.gcd a b=1) (one : D∣n-1) {p : ℕ} (hp : p.Prime)
    (h₁ : (p:ℤ)∣a*n^3+D*x) (h₂ : (p:ℤ)∣b*n^3+D*y) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have z₁ : (a:ZMod p)*(n:ZMod p)^3+(D:ZMod p)*(x:ZMod p)=0 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h₁
  have z₂ : (b:ZMod p)*(n:ZMod p)^3+(D:ZMod p)*(y:ZMod p)=0 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h₂
  have eq : (D:ZMod p)*((a:ZMod p)*(y:ZMod p)-(b:ZMod p)*(x:ZMod p))=0 := by
    linear_combination (a:ZMod p)*z₂-(b:ZMod p)*z₁
  have d0 : (D:ZMod p)=0 := (mul_eq_zero.mp eq).elim id (fun e => by
    have h : ((a*y-b*x:ℤ):ZMod p)=0 := by push_cast; exact e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h).trans det))
  have pd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp d0
  have n1 : (n:ZMod p)=1 := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub,Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (pd.trans one)
  have pa : (p:ℤ)∣a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa [n1,d0] using z₁)
  have pb : (p:ℤ)∣b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa [n1,d0] using z₂)
  have pu : p∣1 := by
    rw [←cop]
    exact Int.dvd_gcd pa pb
  exact hp.not_dvd_one pu

private theorem row_det : ∀ i : Fin 3,
    base i 0*shift i 1-base i 1*shift i 0∣modulus := by decide

private theorem col_det : ∀ j : Fin 3,
    base 0 j*shift 1 j-base 1 j*shift 0 j∣modulus := by decide

private theorem row_cop : ∀ i : Fin 3, Int.gcd (base i 0) (base i 1)=1 := by decide

private theorem col_cop : ∀ j : Fin 3, Int.gcd (base 0 j) (base 1 j)=1 := by decide

/-- Every row and column has primitive integer values under the same
congruence, hence has cube-content one as well. -/
theorem no_line_prime {D n : ℤ} (mod : modulus∣D) (one : D∣n-1) {p : ℕ} (hp : p.Prime) :
    (∀ i, ¬∀ j, (p:ℤ)∣values D n (i,j)) ∧
      (∀ j, ¬∀ i, (p:ℤ)∣values D n (i,j)) := by
  constructor
  · intro i h
    exact det_control ((row_det i).trans mod) (row_cop i) one hp (h 0) (h 1)
  · intro j h
    exact det_control ((col_det j).trans mod) (col_cop j) one hp (h 0) (h 1)

private theorem shift_nonzero : ∀ i j : Fin 3, shift i j ≠ 0 := by decide

/-- At a fresh prime of the root scale all nine values can be units. -/
theorem fresh_units {D n : ℤ} {p : ℕ} (hp : p.Prime) (big : 14<p)
    (nD : ¬(p:ℤ)∣D) (dn : (p:ℤ)∣n) (v : Cell) :
    ¬(p:ℤ)∣values D n v := by
  intro h
  have dv : (p:ℤ)∣D*shift v.1 v.2 := by
    have d : (p:ℤ)∣base v.1 v.2*n^3 := dvd_mul_of_dvd_right (dvd_pow dn (by decide)) _
    have e := dvd_sub h d
    have eq : values D n v-base v.1 v.2*n^3=D*shift v.1 v.2 := by unfold values; ring
    rwa [eq] at e
  have s := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp dv).resolve_left nD
  have sa : p∣(shift v.1 v.2).natAbs := Int.ofNat_dvd_left.mp s
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (shift_nonzero v.1 v.2)) sa
  have absle : (shift v.1 v.2).natAbs≤14 := by
    have b := shift_bound v.1 v.2
    omega
  omega

theorem fresh_section_units {D n : ℤ} {p : ℕ} (hp : p.Prime) (big : 14<p)
    (nD : ¬(p:ℤ)∣D) (dn : (p:ℤ)∣n) (v : Cell) :
    ¬(p:ℤ)∣(6*n)^3-values D n v := by
  intro h
  have t : (p:ℤ)∣(6*n)^3 := dvd_pow (dvd_mul_of_dvd_right dn _) (by decide)
  exact fresh_units hp big nD dn v (by simpa using dvd_sub t h)

/-- For large positive parameters the upper left entry is between
consecutive integer cubes. -/
theorem upper_left_noncube {D n : ℤ} (Dp : 0<D) (np : 0≤n) (bound : D<27*n^2) :
    ¬∃ z : ℤ, z^3=values D n (0,0) := by
  rintro ⟨z,hz⟩
  have eq : values D n (0,0)=(3*n)^3+D := by
    norm_num [values,base,shift]
    ring
  rw [eq] at hz
  have lower : (3*n)^3<z^3 := by linarith only [Dp,hz]
  have upper : z^3<(3*n+1)^3 := by nlinarith only [np,bound,hz]
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have a := mono.lt_iff_lt.mp lower
  have b := mono.lt_iff_lt.mp upper
  omega

#print axioms common
#print axioms positive
#print axioms distinct
#print axioms no_line_prime
#print axioms fresh_units
#print axioms fresh_section_units
#print axioms upper_left_noncube

end OMA.SemiMagicCubes.WholeSquareLineSectionControl
