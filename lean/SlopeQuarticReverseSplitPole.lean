import SlopeQuarticReversePair
import SlopeNonsplitDenominators

/-! Algebra for the unbounded split-prime pole in the inverse ratio. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverse

open ResearchClaims

theorem split_pole_limit {F : Type*} [Field F] {z q : F}
    (hz : z^2+z+1=0) (hn : z-1≠0) (hq : q≠0) (h3 : (3:F)≠0) :
    let u := q/(z-1)
    (u+q)^3-u^3=0 ∧ 3*((u+q)^2-u^2)≠0 ∧
      (u+1)^3-u^3=(1-q)*(1+z^2*q) := by
  let c := (1:F)/(z-1)
  let u := q/(z-1)
  have z3 : z^3=1 := by linear_combination (z-1)*hz
  have z2 : z^2≠1 := by
    intro e
    apply hn
    have t : z^3=z := by rw [pow_succ,e,one_mul]
    rw [z3] at t
    rw [←t,sub_self]
  have uz : u+q=z*u := by
    dsimp [u]; field_simp [hn]; ring
  have t1 : 3*c=z^2-1 := by
    dsimp [c]; field_simp [hn]
    linear_combination -z3+hz
  have t2 : 3*c^2+3*c+1=0 := by
    dsimp [c]; field_simp [hn]
    linear_combination hz
  have uc : u=c*q := by dsimp [u,c]; ring
  have un : u≠0 := div_ne_zero hq hn
  refine ⟨?_,?_,?_⟩
  · change (u+q)^3-u^3=0
    rw [uz,mul_pow,z3,one_mul,sub_self]
  · change 3*((u+q)^2-u^2)≠0
    rw [uz,mul_pow,show z^2*u^2-u^2=(z^2-1)*u^2 by ring]
    exact mul_ne_zero h3 (mul_ne_zero (sub_ne_zero.mpr z2) (pow_ne_zero _ un))
  · change (u+1)^3-u^3=(1-q)*(1+z^2*q)
    rw [uc]
    linear_combination q^2*t2+(q-q^2)*t1

theorem nonsplit_inverse_numerator {g : Grid ℚ} (hg : SortedRootGrid g) (i j : Fin 3) :
    SlopeNonsplitDenominators.nonsplitPart ((ratio g)⁻¹).num.natAbs ∣
      Nat.gcd ((slope g i).num.natAbs^3) ((slope g j).num.natAbs^3) := by
  have gin : gap g 1≠0 := (gap_pos hg (by decide : (0:Fin 3)<1)).ne'
  have kn : ratio g≠0 := div_ne_zero (gap_pos hg (by decide : (0:Fin 3)<2)).ne' gin
  have same : gap g 1/(gap g 1*ratio g)=(ratio g)⁻¹ := by field_simp [gin,kn]
  have row (l : Fin 3) :=
    (SlopeNonsplitDenominators.row_parts (slope_range hg l).1
      (slope_range hg l).2 (positive_row hg l)).2.1.2
  exact Nat.dvd_gcd (by simpa only [same] using row i) (by simpa only [same] using row j)

#print axioms split_pole_limit
#print axioms nonsplit_inverse_numerator

end OMA.SemiMagicCubes.SlopeQuarticReverse

