import WholeSquareAxialOrbifold
import SixGapSharpness

/-! Independent axial branch orders on positive distinct local nine-cube grids. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialOrbifold

open ResearchClaims

def arm (x : ℕ) : Fin 3 → ℕ := ![0,x,x+2]
def scale (p e : ℕ) : ℕ := 2+p*(p^e+2)

def localValues (p e f : ℕ) : Grid ℕ :=
  fun i j => 1+arm (p^e) j+scale p e * arm (p^f) i

private theorem arm_pos_mono {x : ℕ} (hx : 0 < x) : StrictMono (arm x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> simp [arm]
  all_goals omega

private theorem arm_le (x : ℕ) (i : Fin 3) : arm x i ≤ x+2 := by
  fin_cases i <;> simp [arm]

theorem local_values_distinct {p : ℕ} (hp : 0 < p) (e f : ℕ) :
    (∀ i j, 0 < localValues p e f i j) ∧ (localValues p e f).Injective2 := by
  have hm := arm_pos_mono (pow_pos hp e)
  have vm := arm_pos_mono (pow_pos hp f)
  have size : p^e+2 < scale p e := by
    unfold scale
    have x : p^e+2 ≤ p*(p^e+2) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (p^e+2) (show 1≤p by omega)
    omega
  have sep {i k : Fin 3} (ik : i < k) (j l : Fin 3) :
      localValues p e f i j < localValues p e f k l := by
    have u := arm_le (p^e) j
    have w : arm (p^f) i+1 ≤ arm (p^f) k := vm ik
    have z := Nat.mul_le_mul_left (scale p e) w
    rw [Nat.mul_add, Nat.mul_one] at z
    unfold localValues
    omega
  refine ⟨fun i j => by unfold localValues; omega,?_⟩
  intro i k j l eq
  rcases lt_trichotomy i k with lt | rfl | gt
  · exact False.elim ((sep lt j l).ne eq)
  · exact ⟨rfl,hm.injective (by unfold localValues at eq; omega)⟩
  · exact False.elim ((sep gt l j).ne eq.symm)

theorem local_additive (p e f : ℕ) (i j k l : Fin 3) :
    localValues p e f i j+localValues p e f k l =
      localValues p e f i l+localValues p e f k j := by
  unfold localValues; ring

variable {p : ℕ} [hp : Fact p.Prime]

private noncomputable abbrev red : ℤ_[p] →+* ZMod p := PadicInt.toZMod

private theorem small_ne (large : 11 ≤ p) {n : ℕ} (lo : 0 < n) (hi : n ≤ 10) :
    (n : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt (show n<p by omega)) (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff n p).mp h))

private def residuePow (e : ℕ) : ℕ := if e=0 then 1 else 0

private theorem residue_pow (e : ℕ) : ((p^e : ℕ) : ZMod p) = (residuePow e : ZMod p) := by
  by_cases h : e=0 <;> simp [residuePow,h]

theorem local_cell_unit (large : 11 ≤ p) (e f : ℕ) (i j : Fin 3) :
    (localValues p e f i j : ZMod p) ≠ 0 := by
  have redArm (k : ℕ) (a : Fin 3) :
      (arm (p^k) a : ZMod p) = (arm (residuePow k) a : ZMod p) := by
    fin_cases a <;> by_cases k0 : k=0 <;> simp [arm,residuePow,k0]
  have redScale : (scale p e : ZMod p) = 2 := by simp [scale]
  have le1 (n : ℕ) : residuePow n ≤ 1 := by unfold residuePow; split <;> omega
  have ii := (arm_le (residuePow f) i).trans (show residuePow f+2≤3 by have := le1 f; omega)
  have jj := (arm_le (residuePow e) j).trans (show residuePow e+2≤3 by have := le1 e; omega)
  dsimp only [localValues]
  push_cast
  rw [redArm e j,redArm f i,redScale]
  exact_mod_cast (small_ne large (n := 1+arm (residuePow e) j+2*arm (residuePow f) i)
    (by omega) (by omega))

private theorem dvd_iff_red_zero {x : ℤ_[p]} : (p : ℤ_[p]) ∣ x ↔ red x = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

private theorem unit_cube (hi : p % 3 = 2) (large : 11≤p) {z : ℤ_[p]} (hz : red z ≠ 0) :
    ∃ x : ℤ_[p], x^3 = z := by
  let y := (red z)^(2 * (p / 3) + 1)
  have he : (2 * (p / 3) + 1) * 3 = (p - 1) * 2 + 1 := by omega
  have hy : y^3 = red z := by
    dsimp [y]
    rw [← pow_mul,he,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one hz,one_pow,one_mul,pow_one]
  let a : ℤ_[p] := (y.val : ℕ)
  have ha : red a = y := by simp [a]
  have ha0 : red a ≠ 0 := by
    intro h
    rw [← ha,h] at hy
    exact hz (by simpa using hy.symm)
  have h3 : (3 : ZMod p) ≠ 0 := small_ne large (n := 3) (by decide) (by decide)
  have hu : IsUnit (3*a^2) := by
    by_contra hn
    exact (mul_ne_zero h3 (pow_ne_zero 2 ha0)) (by
      simpa only [map_mul,map_pow,map_ofNat] using dvd_iff_red_zero.mp
        ((PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)))
  have hder := PadicInt.isUnit_iff.mp hu
  apply SixGapSharpness.hensel_cube (a := a)
  rw [hder,one_pow,PadicInt.norm_lt_one_iff_dvd,dvd_iff_red_zero,map_sub,map_pow,ha,hy,sub_self]

theorem local_realizes (hi : p % 3 = 2) (large : 11 ≤ p) (e f : ℕ) :
    ∃ g : Grid ℤ_[p], ∀ i j, g i j^3=(localValues p e f i j : ℤ_[p]) := by
  have atCell (i j : Fin 3) : ∃ r : ℤ_[p], r^3=(localValues p e f i j : ℤ_[p]) :=
    unit_cube hi large (by simpa using local_cell_unit (p := p) large e f i j)
  choose g hg using atCell
  exact ⟨g,hg⟩

private theorem tag_pow (large : 11≤p) (e : ℕ) :
    padicValRat p (tag (ratio ((p^e : ℕ) : ℚ) 2)) = e := by
  have pn : p^e ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have a : ((p^e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pn
  have s : 0 < ((p^e : ℕ) : ℚ)+2 := by positivity
  have up : ¬ p ∣ p^e+2 := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff (p^e+2) p).mpr d
    rw [Nat.cast_add,residue_pow] at z
    by_cases h : e=0
    · apply small_ne large (n:=3) (by decide) (by decide)
      simpa [residuePow,h, show (1 : ZMod p)+2=3 by ring] using z
    · exact (small_ne large (n:=2) (by decide) (by decide)) (by simpa [residuePow,h] using z)
  have v0 : padicValRat p (((p^e : ℕ):ℚ)+2) = 0 := by
    change padicValRat p (((p^e : ℕ):ℚ)+((2:ℕ):ℚ)) = 0
    rw [← Nat.cast_add, padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd up]
    rfl
  have v2 : padicValRat p (2:ℚ) = 0 := by
    change padicValRat p ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
      (fun h => (show ¬ p≤2 by omega) (Nat.le_of_dvd (by decide : 0 < 2) h))]
    rfl
  rw [tag_formula s.ne',padicValRat.mul (div_ne_zero a s.ne') (div_ne_zero (by norm_num) s.ne'),
    padicValRat.div a s.ne',padicValRat.div (by norm_num) s.ne',v0,v2,
    sub_zero,sub_zero,add_zero,padicValRat.of_nat,padicValNat.prime_pow]

private def mappedValues (p e f : ℕ) : Grid ℚ := fun i j => localValues p e f i j
def axisTag (g : Grid ℚ) : ℚ := tag (ratio (g 0 1-g 0 0) (g 0 2-g 0 1))

/-- Every pair of nonnegative tag orders occurs, independently, over an inert local field. -/
theorem local_tag_orders (large : 11≤p) (e f : ℕ) :
    padicValRat p (axisTag (mappedValues p e f)) = e ∧
    padicValRat p (axisTag (fun i j => mappedValues p e f j i)) = f := by
  have scale_pos : (0 : ℚ)<scale p e := by exact_mod_cast (show 0<scale p e by unfold scale; omega)
  have X : mappedValues p e f 0 1-mappedValues p e f 0 0 = (p^e : ℕ) := by
    simp [mappedValues,localValues,arm]
  have Y : mappedValues p e f 0 2-mappedValues p e f 0 1 = 2 := by
    simp [mappedValues,localValues,arm]
  have U : mappedValues p e f 1 0-mappedValues p e f 0 0 =
      (scale p e : ℚ)*(p^f : ℕ) := by simp [mappedValues,localValues,arm]
  have V : mappedValues p e f 2 0-mappedValues p e f 1 0 = (scale p e : ℚ)*2 := by
    simp [mappedValues,localValues,arm]
    ring
  constructor
  · rw [axisTag,X,Y]; exact tag_pow large e
  · dsimp only [axisTag]
    rw [U,V,ratio_scale scale_pos.ne']
    exact tag_pow large f

#print axioms local_values_distinct
#print axioms local_additive
#print axioms local_cell_unit
#print axioms local_realizes
#print axioms local_tag_orders

end OMA.SemiMagicCubes.WholeSquareAxialOrbifold

