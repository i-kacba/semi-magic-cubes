import WholeSquareTieEllipticPair
import WholeSquareBandNumerator

/-! Explicit cubed rectangle readings and the possible common gap content. -/
namespace OMA.SemiMagicCubes.WholeSquareTieReadingProfile

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (ratio ratio_mul ratio_range)
open WholeSquareSixShiftShared (cells transposed ratio_transpose)
open WholeSquareSixShiftGlobal (Plane)
open WholeSquareTieEllipticPair (evenValue oddValue plane_pair)
open WholeSquareSixShiftBands (readValue)
open WholeSquareRectangleDefectShape (gapGcd)
open WholeSquareRectangleDefectLedger (defect)
open WholeSquareBandNumerator (integer_defect)

def band (u v : ℚ) : Fin 3 → ℚ := ![v,u*v,u]

def profile (r b c t : ℚ) (i j : Fin 3) : ℚ :=
  band (band r b j) (band c t j) i

def fromReadings (even : Bool) (U V : ℚ) : Grid ℚ :=
  if even then
    let s := evenValue U V
    profile (U/s) s s (V/s)
  else
    let s := oddValue U V
    profile s (U/s) (V/s) s

theorem physical_profile {g : Grid ℤ} (hg : g∈candidates) :
    (fun i j => (ratio g i j)^3) =
      profile ((ratio g 2 2)^3) ((ratio g 2 0)^3) ((ratio g 0 2)^3) ((ratio g 0 0)^3) := by
  have row (i : Fin 3) : ratio g i 1 ^ 3 = ratio g i 2 ^ 3 * ratio g i 0 ^ 3 := by
    rw [← ratio_mul hg i,mul_pow]
  have col (j : Fin 3) : ratio g 1 j ^ 3 = ratio g 2 j ^ 3 * ratio g 0 j ^ 3 := by
    have e := ratio_mul (transposed hg) j
    simp only [ratio_transpose] at e
    rw [←e,mul_pow]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [profile,band,col,row]

theorem plane_profile {g : Grid ℤ} (hg : g∈candidates) (low : Plane (cells hg)) :
    ∃ n m : ℤ, ∃ e : Bool, n%3=1 ∧ m%3=1 ∧ n≠m ∧
      (fun i j => (ratio g i j)^3) = fromReadings e (readValue n) (readValue m) := by
  obtain ⟨n,m,nn,mm,nm,u,v,h⟩ := plane_pair hg low
  rcases h with ⟨tie,s⟩ | ⟨tie,s⟩
  · refine ⟨n,m,true,nn,mm,nm,?_⟩
    rw [physical_profile hg]
    simp only [fromReadings,if_true]
    rw [←s,u,v]
    simp only [mul_pow,←tie]
    have nz := pow_ne_zero 3 (ratio_range hg 2 0).1.ne'
    simp [nz]
  · refine ⟨n,m,false,nn,mm,nm,?_⟩
    rw [physical_profile hg]
    simp only [fromReadings,Bool.false_eq_true,if_false]
    rw [←s,u,v]
    simp only [mul_pow,←tie]
    have nz := pow_ne_zero 3 (ratio_range hg 2 2).1.ne'
    simp [nz]

def modulus (p : Grid ℚ) : ℕ :=
  Finset.univ.gcd fun k : Fin 3 × Fin 3 => (1-p k.1 k.2).num.natAbs

theorem modulus_dvd_iff (p : Grid ℚ) (d : ℕ) :
    d ∣ modulus p ↔ ∀ i j, d ∣ (1-p i j).num.natAbs := by
  constructor
  · intro h i j
    exact h.trans (Finset.gcd_dvd (Finset.mem_univ (i,j)))
  · intro h
    exact Finset.dvd_gcd fun k _ => h k.1 k.2

theorem common_modulus {g : Grid ℤ} (hg : g∈candidates) :
    (gapGcd g).natAbs ^ 2 ∣ modulus (fun i j => (ratio g i j)^3) := by
  apply (modulus_dvd_iff ..).mpr
  intro i j
  let d := defect g (i,j)
  have e : (d.num : ℚ) = (d.den : ℚ)*d := by rw [mul_comm,Rat.mul_den_eq_num]
  have h := integer_defect hg (i,j) (u:=d.num) (v:=(d.den:ℤ)) (by exact_mod_cast e)
  change (gapGcd g).natAbs ^ 2 ∣ d.num.natAbs
  simpa only [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h

theorem modulus_pos {g : Grid ℤ} (hg : g∈candidates) :
    0 < modulus (fun i j => (ratio g i j)^3) := by
  apply Nat.pos_of_ne_zero
  intro eq
  have d := (modulus_dvd_iff (fun i j => (ratio g i j)^3) _).mp (dvd_refl _) 0 0
  rw [eq,Nat.zero_dvd] at d
  have pos := ratio_range hg 0 0
  have h : 0 < (1-ratio g 0 0 ^ 3).num :=
    Rat.num_pos.mpr (sub_pos.mpr (pow_lt_one₀ pos.1.le pos.2 (by decide)))
  exact (Int.natAbs_ne_zero.mpr h.ne') d

def possibleContents (p : Grid ℚ) : Finset ℕ :=
  (modulus p).divisors.filter fun d => d^2 ∣ modulus p

theorem content_mem {g : Grid ℤ} (hg : g∈candidates) :
    (gapGcd g).natAbs ∈ possibleContents (fun i j => (ratio g i j)^3) := by
  have d := common_modulus hg
  have h : (gapGcd g).natAbs ∣ (gapGcd g).natAbs^2 := by simp [pow_two]
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.trans d,(modulus_pos hg).ne'⟩,d⟩

theorem large_content_bound {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3)
    (large : g 2 2 ^ 2 ≤ gapGcd g) :
    let q := ratio g i j
    g 2 2 ^ 4 ≤ (q.den : ℤ)^3-q.num^3 ∧ (q.den : ℤ)^3-q.num^3 < (q.den : ℤ)^3 := by
  let q := ratio g i j
  have r := ratio_range hg i j
  have np : 0 < q.num := Rat.num_pos.mpr r.1
  have eq : (((q.den:ℤ)^3-q.num^3:ℤ):ℚ) = ((((q.den:ℤ)^3:ℤ):ℚ))*defect g (i,j) := by
    change _ = _*(1-q^3)
    push_cast
    rw [←Rat.mul_den_eq_num q]
    ring
  have h := integer_defect hg (i,j) eq
  have pos : 0 < (q.den:ℤ)^3-q.num^3 := by
    have pos' : 0 < (((q.den:ℤ)^3-q.num^3:ℤ):ℚ) := by
      rw [eq]
      apply mul_pos
      · positivity
      · exact sub_pos.mpr (pow_lt_one₀ r.1.le r.2 (by decide))
    exact_mod_cast pos'
  have hh : (g 2 2 ^ 2)^2 ≤ gapGcd g ^ 2 := pow_le_pow_left₀ (sq_nonneg _) large 2
  rw [←pow_mul] at hh
  exact ⟨hh.trans (Int.le_of_dvd pos h),sub_lt_self _ (pow_pos np 3)⟩

#print axioms content_mem
#print axioms large_content_bound
#print axioms physical_profile
#print axioms plane_profile
#print axioms modulus_dvd_iff
#print axioms common_modulus
#print axioms modulus_pos
end OMA.SemiMagicCubes.WholeSquareTieReadingProfile
