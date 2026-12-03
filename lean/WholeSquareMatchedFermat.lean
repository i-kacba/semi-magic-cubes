import Mathlib
import WholeSquareMatchedProjection
import SixGapSharpness

/-! Common-sum projection on the Fermat curve and an arbitrary-depth
local obstruction to divisibility of its mixed moments. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedFermat

open WholeSquareMatchedProjection WeierstrassCurve
open scoped BigOperators

theorem fermat_change {R : Type*} [CommRing R] (a b c : R) :
    (36*(a-b))^2*(a+b)-(-12*c)^3+432*(a+b)^3 =
      1728*(a^3+b^3+c^3) := by ring

theorem smooth_partials {K : Type*} [Field K] (h3 : (3:K)≠0) {a b c : K}
    (nz : a≠0 ∨ b≠0 ∨ c≠0) :
    3*a^2≠0 ∨ 3*b^2≠0 ∨ 3*c^2≠0 := by
  rcases nz with h|h|h
  · exact Or.inl (mul_ne_zero h3 (pow_ne_zero _ h))
  · exact Or.inr (Or.inl (mul_ne_zero h3 (pow_ne_zero _ h)))
  · exact Or.inr (Or.inr (mul_ne_zero h3 (pow_ne_zero _ h)))

theorem line_scale {d a b c S : ℤ} (h : (d*a)^3+(d*b)^3+(d*c)^3=S) :
    S=d^3*(a^3+b^3+c^3) := by linear_combination -h

/-- Summing the third points of the chords only records the sum of all
six input points. This includes tangents and coincident marked points. -/
theorem residual_sum {G : Type*} [AddCommGroup G] (P Q : Fin 3 → G) (σ : Equiv.Perm (Fin 3)) :
    (∑ i, -(P i+Q (σ i))) = -((∑ i, P i)+(∑ i, Q i)) := by
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  exact congrArg (fun t => -((∑ i, P i)+t)) (Equiv.sum_comp σ Q)

theorem moment_of_cube_identity {R : Type*} [CommRing R] (cube : ∀ r : R, r^3=r)
    {x y z : Fin 3 → R} {S : R} (h : matched x y z S) :
    area x y=0 := by
  have e01 := h 0 1 2 (by decide) (by decide) (by decide)
  have e10 := h 1 0 2 (by decide) (by decide) (by decide)
  have e02 := h 0 2 1 (by decide) (by decide) (by decide)
  have e20 := h 2 0 1 (by decide) (by decide) (by decide)
  simp only [cube] at e01 e10 e02 e20
  have u : y 1-y 0=x 1-x 0 := by linear_combination e01-e10
  have v : y 2-y 1=x 2-x 1 := by linear_combination e02-e20-e01+e10
  rw [area,u,v]
  ring

theorem moment_two {x y z : Fin 3 → ZMod 2} {S : ZMod 2} (h : matched x y z S) :
    area x y=0 := moment_of_cube_identity (by decide) h

theorem moment_three {x y z : Fin 3 → ZMod 3} {S : ZMod 3} (h : matched x y z S) :
    area x y=0 := moment_of_cube_identity (by decide) h

theorem fermat_three (a b c : ZMod 3) : a^3+b^3+c^3=(a+b+c)^3 := by
  have cube : ∀ r : ZMod 3, r^3=r := by decide
  simp only [cube]

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def res : Fin 3 → Fin 3 → ℤ := ![![1,7,5],![7,9,3],![5,3,6]]
def x : Fin 3 → ZMod 11 := fun i => res 0 i
def y : Fin 3 → ZMod 11 := fun i => res 1 i
def z : Fin 3 → ZMod 11 := fun i => res 2 i

theorem residue_control :
    matched x y z 0 ∧
    (∀ i j, (res i j : ZMod 11) ≠ 0) ∧
    area x y=1 ∧ area y z=5 ∧ area z x=8 := by
  unfold matched
  decide

private theorem div11 (a b : ZMod 11) : a/b=a*b^9 := by
  by_cases h : b=0
  · simp [h]
  · have hb := ZMod.pow_card_sub_one_eq_one h
    change b^10=1 at hb
    apply (div_eq_iff h).mpr
    rw [mul_assoc, ←pow_succ b 9, hb, mul_one]

def chart (a b c : ZMod 11) : ZMod 11 × ZMod 11 :=
  ((-12*c)/(a+b),36*(a-b)/(a+b))

theorem chart_control :
    chart (x 0) (y 1) (z 2)=(6,2) ∧
    chart (x 1) (y 2) (z 0)=(5,10) ∧
    chart (x 2) (y 0) (z 1)=(8,5) ∧
    chart (x 0) (y 2) (z 1)=(2,4) ∧
    chart (x 1) (y 0) (z 2)=(9,0) ∧
    chart (x 2) (y 1) (z 0)=(2,7) := by
  simp [chart,div11,x,y,z,res,Matrix.cons_val_two] <;> decide

private def W : WeierstrassCurve (ZMod 11) := ⟨0,0,0,0,-432⟩
private abbrev Pt := W.toAffine.Point

private def E0 : Pt := Affine.Point.some 6 2 (by rw [Affine.nonsingular_iff',Affine.equation_iff]; simp [W] <;> decide)
private def E1 : Pt := Affine.Point.some 5 10 (by rw [Affine.nonsingular_iff',Affine.equation_iff]; simp [W] <;> decide)
private def E2 : Pt := Affine.Point.some 8 5 (by rw [Affine.nonsingular_iff',Affine.equation_iff]; simp [W] <;> decide)
private def O0 : Pt := Affine.Point.some 2 4 (by rw [Affine.nonsingular_iff',Affine.equation_iff]; simp [W] <;> decide)
private def O1 : Pt := Affine.Point.some 9 0 (by rw [Affine.nonsingular_iff',Affine.equation_iff]; simp [W] <;> decide)
private def O2 : Pt := Affine.Point.some 2 7 (by rw [Affine.nonsingular_iff',Affine.equation_iff]; simp [W] <;> decide)

private theorem even_pair : E0+E1=O1 := by
  unfold E0 E1 O1
  rw [Affine.Point.add_of_X_ne (by decide : (6:ZMod 11)≠5)]
  apply (Affine.Point.some.injEq _ _ _ _ _ _).mpr
  constructor <;> rw [Affine.slope_of_X_ne (by decide : (6:ZMod 11)≠5),div11] <;>
    simp [W,Affine.addX,Affine.addY,Affine.negAddY,Affine.negY] <;> decide

private theorem odd_pair : O2 = -O0 := by
  unfold O2 O0
  rw [Affine.Point.neg_some]
  apply (Affine.Point.some.injEq _ _ _ _ _ _).mpr
  constructor <;> simp [W,Affine.negY] <;> decide

theorem group_diff : ((E0+E1)+E2)-((O0+O1)+O2)=E2 := by
  rw [even_pair,odd_pair]
  abel

theorem group_unequal : (E0+E1)+E2 ≠ (O0+O1)+O2 := by
  intro eq
  have d := group_diff
  rw [eq,sub_self] at d
  exact Affine.Point.some_ne_zero _ d.symm

def total (e : ℕ) : ℤ := 121*11^e
def base : Fin 3 → ℤ := ![1,2,4]
def offset (e : ℕ) : Fin 3 → ℤ := ![0,12,total e-19]
def value (e : ℕ) (i j : Fin 3) : ℤ := base j+offset e i

theorem value_sums (e : ℕ) : ∀ i j k : Fin 3, i≠j → j≠k → k≠i →
    value e 0 i+value e 1 j+value e 2 k=total e := by
  intro i j k ij jk ki
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [value,base,offset] at ij jk ki ⊢ <;> ring

theorem value_positive_distinct (e : ℕ) :
    (∀ i j, 0<value e i j) ∧ (value e).Injective2 ∧ value e 0 0=1 := by
  have ep : (1:ℤ)≤11^e := one_le_pow₀ (by decide)
  have big : 121≤total e := by unfold total; nlinarith
  refine ⟨?_,?_,rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [value,base,offset] <;> omega
  · intro i k j l eq
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [value,base,offset] at eq ⊢ <;> omega

theorem value_red (e : ℕ) (i j : Fin 3) :
    (value e i j : ZMod 11) = (res i j : ZMod 11)^3 := by
  have zero : (total e : ZMod 11)=0 := by
    unfold total
    push_cast
    rw [show (121:ZMod 11)=0 by decide,zero_mul]
  fin_cases i <;> fin_cases j <;> simp [value,base,offset,res,zero] <;> decide

theorem local_lift (e : ℕ) :
    ∃ g : Fin 3 → Fin 3 → ℤ_[11], g 0 0=1 ∧
      (∀ i j, g i j^3=(value e i j:ℤ_[11])) ∧
      (∀ i j, PadicInt.toZMod (g i j)=(res i j:ZMod 11)) := by
  have local_at (i j : Fin 3) : ∃ u : ℤ_[11], u^3=(value e i j:ℤ_[11]) ∧
      PadicInt.toZMod u=(res i j:ZMod 11) ∧ (i=0 → j=0 → u=1) := by
    by_cases h : i=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨1,by simp [value,base,offset],by simp [res],by simp⟩
    · let a := res i j
      have az : (a:ZMod 11)≠0 := residue_control.2.1 i j
      have adj : ¬ (11:ℤ) ∣ 3*a^2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).not.mp
        push_cast
        exact mul_ne_zero (by decide) (pow_ne_zero _ az)
      have modp : (11:ℤ) ∣ a^3-value e i j := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
        push_cast
        rw [value_red,sub_self]
      obtain ⟨u,hu⟩ := SixGapSharpness.cube_of_mod_p adj modp
      have inject : ∀ s t : ZMod 11, s^3=t^3 → s=t := by decide
      have eq := congrArg PadicInt.toZMod hu
      simp only [map_pow,map_intCast,value_red] at eq
      exact ⟨u,hu,inject _ _ eq,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose g h using local_at
  exact ⟨g,(h 0 0).2.2 rfl rfl,fun i j => (h i j).1,fun i j => (h i j).2.1⟩

def moments (a b c : Fin 3 → ZMod 11) : Fin 3 → ZMod 11 :=
  ![area a b,area b c,area c a]

def digit (r s : ZMod 11) : Fin 3 → ZMod 11 :=
  let d : Fin 3 → ZMod 11 := ![0,r,s]
  let dx := fun i => d i*(3*(x i)^2)^9
  let dy := fun i => d i*(3*(y i)^2)^9
  let dz := fun i => (d i-r-s)*(3*(z i)^2)^9
  ![area dx y+area x dy,area dy z+area y dz,area dz x+area z dx]

theorem digit_independent :
    (Matrix.of ![moments x y z,digit 1 0,digit 0 1]).det=7 := by
  have baseV : moments x y z = ![1,5,8] := by
    funext i
    fin_cases i <;> decide
  have d1 : digit 1 0 = ![6,10,6] := by
    funext i
    fin_cases i <;> decide
  have d2 : digit 0 1 = ![0,1,10] := by
    funext i
    fin_cases i <;> decide
  rw [baseV,d1,d2,Matrix.det_fin_three]
  decide

theorem cube_digit (p t u v : ℤ) (h : p∣t) :
    p*t ∣ (u+t*v)^3-u^3-t*(3*u^2*v) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q*v^2*(3*u+t*v),?_⟩
  rw [hq]
  ring

theorem area_digit {R : Type*} [CommRing R] (a b u v : Fin 3 → R) (t : R) :
    area (fun i => a i+t*u i) (fun i => b i+t*v i) =
      area a b+t*(area u b+area a v)+t^2*area u v := by
  unfold area
  ring

/-- Height budget for an arbitrary nonzero integer combination of three
mixed moments, with the coefficient height explicit. -/
theorem combination_budget {a b c u v w Z S m K L : ℤ}
    (zp : 0<Z) (kp : 0<K) (lp : 0<L) (hs : Z^3≤S) (credit : S≤K*m)
    (ab : |a|<Z^2) (bb : |b|<Z^2) (cb : |c|<Z^2)
    (ub : |u|≤L) (vb : |v|≤L) (wb : |w|≤L)
    (nz : u*a+v*b+w*c≠0) (dvd : m∣u*a+v*b+w*c) :
    Z<3*K*L := by
  have step {t d : ℤ} (td : |t|≤L) (dd : |d|<Z^2) : |t*d|<L*Z^2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right td (abs_nonneg d)).trans_lt
      (mul_lt_mul_of_pos_left dd lp)
  have size : |u*a+v*b+w*c| < 3*L*Z^2 := by
    calc
      _ ≤ |u*a+v*b|+|w*c| := abs_add_le _ _
      _ ≤ |u*a|+|v*b|+|w*c| := add_le_add (abs_add_le (u*a) (v*b)) (le_refl |w*c|)
      _ < _ := by linarith only [step ub ab,step vb bb,step wb cb]
  have dvdAbs : m∣|u*a+v*b+w*c| := by
    rcases le_total 0 (u*a+v*b+w*c) with h|h
    · simpa only [abs_of_nonneg h] using dvd
    · simpa only [abs_of_nonpos h] using dvd_neg.mpr dvd
  have mm := (Int.le_of_dvd (abs_pos.mpr nz) dvdAbs).trans_lt size
  have budget := (hs.trans credit).trans_lt (mul_lt_mul_of_pos_left mm kp)
  have strict : Z*(Z^2)<(3*K*L)*(Z^2) := calc
    _ = Z^3 := by ring
    _ < K*(3*L*Z^2) := budget
    _ = _ := by ring
  exact lt_of_mul_lt_mul_right strict (pow_nonneg zp.le 2)

#print axioms fermat_change
#print axioms smooth_partials
#print axioms line_scale
#print axioms residual_sum
#print axioms moment_two
#print axioms moment_three
#print axioms fermat_three
#print axioms residue_control
#print axioms chart_control
#print axioms group_diff
#print axioms group_unequal
#print axioms value_sums
#print axioms value_positive_distinct
#print axioms value_red
#print axioms local_lift
#print axioms digit_independent
#print axioms cube_digit
#print axioms area_digit
#print axioms combination_budget

end OMA.SemiMagicCubes.WholeSquareMatchedFermat
