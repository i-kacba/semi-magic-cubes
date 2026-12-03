import WholeSquarePellRectangle

/-! Gap content and primitive scaling for eight marked cube entries. -/
namespace OMA.SemiMagicCubes.WholeSquareEightGapContent

open Finset RationalGapDenominator

/-- The order of the eight roots is a,b,c,d,h,k,l,m in the array
`[[a,b,l],[c,d,m],[h,k,?]]`. -/
def Compatible {R : Type*} [Ring R] (x : Fin 8 → R) : Prop :=
  x 0^3 + x 3^3 = x 1^3 + x 2^3 ∧
  x 5^3 - x 4^3 = x 1^3 - x 0^3 ∧
  x 7^3 - x 6^3 = x 2^3 - x 0^3

def values {R : Type*} [Ring R] (x : Fin 8 → R) : Fin 3 → Fin 3 → R :=
  fun i j => (![x 0^3,x 2^3,x 4^3] : Fin 3 → R) i +
    (![x 0^3,x 1^3,x 6^3] : Fin 3 → R) j - x 0^3

def gaps {R : Type*} [Ring R] (x : Fin 8 → R) : Fin 6 → R :=
  ![x 1^3-x 0^3,x 6^3-x 0^3,x 6^3-x 1^3,x 2^3-x 0^3,x 0^3-x 4^3,x 2^3-x 4^3]

def Primitive (x : Fin 8 → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i, (p : ℤ) ∣ x i

def gapGcd (x : Fin 8 → ℤ) : ℕ :=
  univ.gcd (fun i : Fin 6 => (gaps x i).natAbs)

/-- This additive grid contains the eight prescribed cubes. -/
theorem values_eq {x : Fin 8 → ℤ} (h : Compatible x) :
    values x =
      ![![x 0^3,x 1^3,x 6^3],![x 2^3,x 3^3,x 7^3],
        ![x 4^3,x 5^3,x 4^3+x 6^3-x 0^3]] := by
  obtain ⟨box, row, col⟩ := h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [values] <;> linarith only [box,row,col]

/-- At a prime dividing the common gap content the marked cube roots are
either all divisible by the prime or all units. -/
theorem base_unit {x : Fin 8 → ℤ} (compat : Compatible x) (prim : Primitive x)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, (p : ℤ) ∣ gaps x j) :
    ¬ (p : ℤ) ∣ x 0 := by
  intro pa
  have pa3 : (p : ℤ) ∣ x 0^3 := dvd_pow pa (by decide)
  have pb : (p : ℤ) ∣ x 1^3 := by
    have := dvd_add (hg 0) pa3
    simpa [gaps] using this
  have pc : (p : ℤ) ∣ x 2^3 := by
    have := dvd_add (hg 3) pa3
    simpa [gaps] using this
  have ph : (p : ℤ) ∣ x 4^3 := by
    have := dvd_sub pa3 (hg 4)
    simpa [gaps] using this
  have pl : (p : ℤ) ∣ x 6^3 := by
    have := dvd_add (hg 1) pa3
    simpa [gaps] using this
  obtain ⟨box,row,col⟩ := compat
  have pd : (p : ℤ) ∣ x 3^3 := by
    rw [show x 3^3=x 1^3+x 2^3-x 0^3 by linarith only [box]]
    exact dvd_sub (dvd_add pb pc) pa3
  have pk : (p : ℤ) ∣ x 5^3 := by
    rw [show x 5^3=x 1^3+x 4^3-x 0^3 by linarith only [row]]
    exact dvd_sub (dvd_add pb ph) pa3
  have pm : (p : ℤ) ∣ x 7^3 := by
    rw [show x 7^3=x 2^3+x 6^3-x 0^3 by linarith only [col]]
    exact dvd_sub (dvd_add pc pl) pa3
  apply prim p hp
  intro i
  apply prime_dvd_of_dvd_cube hp
  fin_cases i <;> assumption

theorem fixed_content_one {x : Fin 8 → ℤ} (compat : Compatible x) (prim : Primitive x)
    (L : ℤ) (ha : x 0 = L) (hb : x 1 = 10*L) (hc : x 2 = 9*L) :
    gapGcd x = 1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have divs (i : Fin 6) : (p : ℤ) ∣ gaps x i :=
    Int.ofNat_dvd_left.mpr (pd.trans (Finset.gcd_dvd (f := fun i => (gaps x i).natAbs) (mem_univ i)))
  have hb' : (p : ℤ) ∣ 999*L^3 := by
    have e : gaps x 0=999*L^3 := by simp [gaps,ha,hb]; ring
    exact e ▸ divs 0
  have hc' : (p : ℤ) ∣ 728*L^3 := by
    have e : gaps x 3=728*L^3 := by simp [gaps,ha,hc]; ring
    exact e ▸ divs 3
  have hL : (p : ℤ) ∣ L^3 := by
    rw [show L^3 = 188*(728*L^3)-137*(999*L^3) by ring]
    exact dvd_sub (hc'.mul_left _) (hb'.mul_left _)
  apply base_unit compat prim hp divs
  rw [ha]
  exact prime_dvd_of_dvd_cube hp hL

/-- The fixed-rectangle control is the transpose of the first rational
certificate in WitnessSearch.lean, cleared by its least denominator 798. -/
def control : Fin 8 → ℤ := ![798,7980,7182,9576,10431,11799,4424,7700]

theorem control_verified :
    Compatible control ∧ (∀ i, 0 < control i) ∧
    (∀ i j, 0 < values control i j) ∧ (values control).Injective2 ∧
    gapGcd control = 1 ∧ values control 2 2 = 1221030260423 := by
  unfold Compatible Function.Injective2
  decide +kernel

theorem control_primitive : Primitive control := by
  intro p hp all
  have e : (1 : ℤ) = -13117*(control 0)+1009*(control 4)-13*(control 6) := by
    decide +kernel
  have pd : (p : ℤ) ∣ 1 := by
    rw [e]
    exact dvd_sub (dvd_add ((all 0).mul_left _) ((all 4).mul_left _)) ((all 6).mul_left _)
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one pd)

theorem control_corner_not_cube (r : ℤ) : r^3 ≠ values control 2 2 := by
  intro h
  have nc : ∀ t : ZMod 73, t^3 ≠ (1221030260423 : ZMod 73) := by decide +kernel
  rw [control_verified.2.2.2.2.2] at h
  exact nc (r : ZMod 73) (by
    have e := congrArg (fun z : ℤ => (z : ZMod 73)) h
    push_cast at e
    exact e)

#print axioms values_eq
#print axioms base_unit
#print axioms fixed_content_one
#print axioms control_verified
#print axioms control_primitive
#print axioms control_corner_not_cube

end OMA.SemiMagicCubes.WholeSquareEightGapContent
