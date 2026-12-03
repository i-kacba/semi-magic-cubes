import WholeSquareTwoBandProportions

/-! A common square modulus in the six pairs of normalized band defects. -/
namespace OMA.SemiMagicCubes.WholeSquareBandNumerator

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareTwoBandProportions
open WholeSquareMixedCubicBand (ratio ratio_mul ratio_range transpose)
open WholeSquareSixShiftShared (transposed)
open WholeSquareRectangleDefectShape (Box gapGcd rowGap colGap)
open WholeSquareRectangleDefectLedger (axisProduct oppositeProduct defect defect_ratio root_credits_coprime proportion)

def residual (x y : ℚ) : ℤ :=
  x.num*y.num-((x.den:ℤ)-x.num)*((y.den:ℤ)-y.num)

theorem integer_defect {g : Grid ℤ} (hg : g∈candidates) (e : Box) {u v : ℤ}
    (eq : (u:ℚ)=(v:ℚ)*defect g e) : gapGcd g^2 ∣ u := by
  let G := gapGcd g
  let B := oppositeProduct g e
  have Bp : 0 < (B:ℚ) := by exact_mod_cast WholeSquareRectangleDefectLedger.oppositeProduct_pos hg.1 e
  have clear : u*(B:ℤ)^3 = v*(axisProduct g e:ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [eq,defect_ratio hg.1, mul_assoc]
    exact congrArg (fun z : ℚ => (v:ℚ)*z) (div_mul_cancel₀ _ (pow_ne_zero 3 Bp.ne'))
  have cr := root_credits_coprime hg e e
  rw [Nat.gcd_self] at cr
  have c : G.natAbs.Coprime (B^3) := cr.coprime_dvd_right (dvd_mul_right _ _)
  have cp : IsCoprime (G^2) ((B:ℤ)^3) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Int.natAbs_pow,Int.natAbs_natCast] using c.pow_left 2)
  have r : G.natAbs ∣ (rowGap g e.1).natAbs := by
    dsimp [G,gapGcd]; exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ _))
  have s : G.natAbs ∣ (colGap g e.2).natAbs := by
    dsimp [G,gapGcd]; exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ _))
  have da : G^2 ∣ (axisProduct g e:ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,axisProduct,Int.natAbs_mul,Int.natAbs_pow,pow_two]
    exact Nat.mul_dvd_mul r s
  apply cp.dvd_of_dvd_mul_right
  rw [clear]
  exact da.mul_left _

theorem band_residual {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3) :
    let x := comparison g i 2
    let y := comparison g i 0
    gapGcd g ^ 2 ∣ residual x y ∧
      gapGcd g ^ 2 ≤ residual x y ∧ residual x y < x.num*y.num := by
  let x := comparison g i 2
  let y := comparison g i 0
  let t := ratio g i 1
  have dp (j : Fin 3) : 0<defect g (i,j) := by
    obtain ⟨p,h⟩ := ratio_range hg i j
    exact sub_pos.mpr (pow_lt_one₀ p.le h (by decide))
  have xp : 0<x := div_pos (dp 2) (dp 1)
  have yp : 0<y := div_pos (dp 0) (dp 1)
  have prod : 0<x.num*y.num := mul_pos (Rat.num_pos.mpr xp) (Rat.num_pos.mpr yp)
  obtain ⟨a,b⟩ := row_cubes hg i
  change _=(1-x)/y at a
  change _=(1-y)/x at b
  have h : (1-x)*(1-y)=t^3*x*y := by
    rw [←(eq_div_iff yp.ne').mp a,←(eq_div_iff xp.ne').mp b]
    dsimp [t]
    rw [←ratio_mul hg i,mul_pow]
    ring
  have eq : (residual x y:ℚ)=((x.num*y.num:ℤ):ℚ)*defect g (i,1) := by
    unfold residual
    push_cast
    rw [←Rat.mul_den_eq_num x,←Rat.mul_den_eq_num y]
    change _ = _*(1-t^3)
    linear_combination -(x.den:ℚ)*(y.den:ℚ)*h
  have gp := integer_defect hg (i,1) eq
  have pos : 0 < residual x y := by
    have hp : 0<(residual x y:ℚ) := by rw [eq]; exact mul_pos (by exact_mod_cast prod) (dp 1)
    exact_mod_cast hp
  have d1 : defect g (i,1)<1 := sub_lt_self _ (pow_pos (ratio_range hg i 1).1 _)
  have small : (residual x y:ℚ)<((x.num*y.num:ℤ):ℚ) := by
    rw [eq]
    exact mul_lt_of_lt_one_right (by exact_mod_cast prod) d1
  exact ⟨gp,Int.le_of_dvd pos gp,by exact_mod_cast small⟩

theorem one_large {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3) :
    gapGcd g < max (comparison g i 2).num (comparison g i 0).num := by
  obtain ⟨_,m,h⟩ := band_residual hg i
  have yn : 0 ≤ (comparison g i 0).num := Rat.num_nonneg.mpr (div_nonneg (by
    obtain ⟨r,s⟩ := ratio_range hg i 0
    exact (sub_pos.mpr (pow_lt_one₀ r.le s (by decide))).le) (by
    obtain ⟨r,s⟩ := ratio_range hg i 1
    exact (sub_pos.mpr (pow_lt_one₀ r.le s (by decide))).le))
  by_contra! rev
  have n := mul_le_mul ((le_max_left _ _).trans rev) ((le_max_right _ _).trans rev) yn (by unfold gapGcd; positivity)
  rw [←pow_two] at n
  exact (not_lt_of_ge n) (m.trans_lt h)

theorem column_one_large {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3) :
    gapGcd g < max (comparison (transpose g) i 2).num (comparison (transpose g) i 0).num := by
  have same : gapGcd (transpose g)=gapGcd g := by
    unfold gapGcd
    congr 1
    exact Nat.gcd_comm _ _
  simpa only [same] using one_large (transposed hg) i

#print axioms integer_defect
#print axioms band_residual
#print axioms one_large
#print axioms column_one_large
end OMA.SemiMagicCubes.WholeSquareBandNumerator
