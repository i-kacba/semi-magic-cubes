import WholeSquareMixedCubicTieContent
import WholeSquareNonunitPair

/-! The square and cube residues on the exact four-arm tie. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicTieSquareClass

open ResearchClaims
open WholeSquareMixedCubicStars (Perm)
open WholeSquareMixedCubicTieGeometry (axisGap product gap_coordinates middle)
open WholeSquareMixedCubicTieContent (crossDifference projective_fraction)
open scoped BigOperators

def axisDiscriminant (v : Fin 3 → ℚ) : ℚ :=
  (v 1-v 0)*(v 2-v 0)*(v 2-v 1)

private theorem axis_det (v : Fin 3 → ℚ) : axisDiscriminant v = (Matrix.vandermonde v).det := by
  simp [axisDiscriminant,Matrix.vandermonde,Matrix.det_fin_three]
  ring

theorem axis_abs_perm (v : Fin 3 → ℚ) (σ : Perm) :
    |axisDiscriminant (v ∘ σ)| = |axisDiscriminant v| := by
  rw [axis_det,axis_det, show Matrix.vandermonde (v ∘ σ) =
    (Matrix.vandermonde v).submatrix σ id from rfl,Matrix.det_permute,abs_mul]
  have h : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
  rw [h,one_mul]

private theorem diff_translate {g : Grid ℤ} (hg : SortedRootGrid g) (i j k l : Fin 3) :
    (g i j : ℚ)^3-(g k j : ℚ)^3 = (g i l : ℚ)^3-(g k l : ℚ)^3 := by
  have h := hg.2.2.2.2
  exact_mod_cast (show g i j^3-g k j^3 = g i l^3-g k l^3 by
    linarith only [h i j,h k j,h i l,h k l])

private theorem diff_translate_col {g : Grid ℤ} (hg : SortedRootGrid g) (i j k l : Fin 3) :
    (g i j : ℚ)^3-(g i k : ℚ)^3 = (g l j : ℚ)^3-(g l k : ℚ)^3 := by
  have h := hg.2.2.2.2
  exact_mod_cast (show g i j^3-g i k^3 = g l j^3-g l k^3 by
    linarith only [h i j,h i k,h l j,h l k])

/-- The gap product at the physical pivot is the absolute product of the
two ordered discriminants after any relabelling of both axes. -/
theorem physical_product {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    (SixGaps.gapProduct g : ℚ) =
    |axisDiscriminant (fun i => (g (ρ i) (κ 0) : ℚ)^3) *
      axisDiscriminant (fun j => (g (ρ 0) (κ j) : ℚ)^3)| := by
  let v : Fin 3 → ℚ := fun i => (g i (κ 0) : ℚ)^3
  let w : Fin 3 → ℚ := fun j => (g (ρ 0) j : ℚ)^3
  change _ = |axisDiscriminant (v ∘ ρ)*axisDiscriminant (w ∘ κ)|
  rw [abs_mul,axis_abs_perm,axis_abs_perm]
  have hpow := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have mv : StrictMono v := fun i j h => hpow (by exact_mod_cast hg.2.2.2.1 (κ 0) h)
  have mw : StrictMono w := fun i j h => hpow (by exact_mod_cast hg.2.2.1 (ρ 0) h)
  have dp {f : Fin 3 → ℚ} (h : StrictMono f) : 0 ≤ axisDiscriminant f := by
    unfold axisDiscriminant
    exact (mul_pos (mul_pos (sub_pos.mpr (h (by decide))) (sub_pos.mpr (h (by decide))))
      (sub_pos.mpr (h (by decide)))).le
  rw [abs_of_nonneg (dp mv),abs_of_nonneg (dp mw)]
  simp only [SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three]
  push_cast
  dsimp [indexPair,v,w,axisDiscriminant]
  rw [diff_translate hg 1 (κ 0) 0 0,diff_translate hg 2 (κ 0) 0 0,
    diff_translate hg 2 (κ 0) 1 0,diff_translate_col hg (ρ 0) 1 0 0,
    diff_translate_col hg (ρ 0) 2 0 0,diff_translate_col hg (ρ 0) 2 1 0]

theorem one_axis {T X : ℚ} (x : 1-X ≠ 0) (tx : 1-T*X ≠ 0) :
    axisGap X*axisGap (T*X)*(axisGap (T*X)-axisGap X) =
      X^3*(T*(T-1)/((1-X)*(1-T*X))^2) := by
  rw [(gap_coordinates x tx).2.2]
  unfold axisGap
  field_simp [x,tx]

def axisFactor (T X Z : ℚ) : ℚ :=
  T*(T-1)/((1-X)*(1-T*X)*(1-Z)*(1-T*Z))

/-- The signed product on the aligned axes. Reversal changes the sign
through XZ. The physical sorted product uses the absolute value. -/
theorem paired_product {T X Z : ℚ}
    (x : 1-X ≠ 0) (tx : 1-T*X ≠ 0) (z : 1-Z ≠ 0) (tz : 1-T*Z ≠ 0) :
    (axisGap X*axisGap (T*X)*(axisGap (T*X)-axisGap X)) *
      (axisGap Z*axisGap (T*Z)*(axisGap (T*Z)-axisGap Z)) =
    (X*Z)^3*(axisFactor T X Z)^2 := by
  rw [one_axis x tx,one_axis z tz]
  unfold axisFactor
  field_simp [x,tx,z,tz]

theorem abs_cube_scale (T X Z P H : ℚ) :
    P^18*|(X*Z)^3*(axisFactor T X Z)^2|/H^6 =
      |X*Z| *(|X*Z| *axisFactor T X Z*P^9/H^3)^2 := by
  rw [abs_mul,abs_pow (X*Z) 3,abs_of_nonneg (sq_nonneg (axisFactor T X Z)),div_pow]
  rw [show H^6=(H^3)^2 by ring]
  ring

/-- On either physical ordering the primitive gap product is in the
positive square class of |XZ|. The four input equations are in units of
the pivot cube. -/
theorem physical_square {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm)
    {T X Z P H : ℚ} (pp : 0 < P) (hh : H ≠ 0) (hp : (g (ρ 0) (κ 0) : ℚ)^3=P^3)
    (x₁ : (g (ρ 1) (κ 0) : ℚ)^3=P^3*(1+axisGap X))
    (x₂ : (g (ρ 2) (κ 0) : ℚ)^3=P^3*(1+axisGap (T*X)))
    (z₁ : (g (ρ 0) (κ 1) : ℚ)^3=P^3*(1+axisGap Z))
    (z₂ : (g (ρ 0) (κ 2) : ℚ)^3=P^3*(1+axisGap (T*Z)))
    (x : 1-X ≠ 0) (tx : 1-T*X ≠ 0) (z : 1-Z ≠ 0) (tz : 1-T*Z ≠ 0)
    (ln : X*Z ≠ 0) (tn : T ≠ 0) (t1 : T ≠ 1) :
    ∃ q : ℚ, q ≠ 0 ∧ (SixGaps.gapProduct g:ℚ)/H^6 = |X*Z| *q^2 := by
  rw [physical_product hg ρ κ]
  simp only [axisDiscriminant,hp,x₁,x₂,z₁,z₂]
  have muls (a b c d : ℚ) :
      (P^3*(1+a)-P^3)*(P^3*(1+b)-P^3)*(P^3*(1+b)-P^3*(1+a))*
      ((P^3*(1+c)-P^3)*(P^3*(1+d)-P^3)*(P^3*(1+d)-P^3*(1+c))) =
      P^18*((a*b*(b-a))*(c*d*(d-c))) := by ring
  rw [muls,paired_product x tx z tz,abs_mul,abs_of_nonneg (pow_nonneg pp.le _)]
  refine ⟨|X*Z| *axisFactor T X Z*P^9/H^3,?_,?_⟩
  · have f : axisFactor T X Z ≠ 0 :=
      div_ne_zero (mul_ne_zero tn (sub_ne_zero.mpr t1)) (mul_ne_zero (mul_ne_zero (mul_ne_zero x tx) z) tz)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr ln) f) (pow_ne_zero _ pp.ne'))
      (pow_ne_zero _ hh)
  · exact abs_cube_scale T X Z P H

theorem ratio_square {R S : ℚ} (rp : 0 < R) (rs : R ≠ S) :
    |product R S| = (R*|R-S|)*((1-R)/(R*(R-S)))^2 := by
  unfold product
  rw [abs_div,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos rp,div_pow]
  rw [mul_pow,←sq_abs (R-S)]
  field_simp [rp.ne',abs_ne_zero.mpr (sub_ne_zero.mpr rs)]

theorem projective_square {A B C D : ℤ} (ha : 0 < A) (hc : 0 < C) (hd : 0 < D)
    (hΔ : crossDifference A B C D ≠ 0) :
    let R : ℚ := ((A:ℚ)/C)^3
    let S : ℚ := ((B:ℚ)/D)^3
    R*|R-S| = |((A*D*crossDifference A B C D : ℤ):ℚ)| *
      ((A:ℚ)/((C:ℚ)^3*(D:ℚ)^2))^2 := by
  dsimp only
  rw [(projective_fraction hc.ne' hd.ne' hΔ).1,abs_div,abs_pow]
  push_cast
  have ap : 0 < (A:ℚ) := by exact_mod_cast ha
  have cp : 0 < (C:ℚ) := by exact_mod_cast hc
  have dp : 0 < (D:ℚ) := by exact_mod_cast hd
  rw [abs_of_pos (mul_pos cp dp),abs_mul,abs_of_pos (mul_pos ap dp)]
  field_simp [ap.ne',cp.ne',dp.ne']

theorem content_square {A D M G q Δ : ℕ} (h : Δ=M^3*G*q^3) :
    A*D*Δ=(A*D*M*G*q)*(M*q)^2 := by
  rw [h]
  ring

/-- Combine the physical class with the reduced middle denominator.
The witness includes the pivot and normalization factors through z. -/
theorem square_carrier {A B C D : ℤ} {I z : ℚ} {M G q : ℕ}
    (ha : 0 < A) (hc : 0 < C) (hd : 0 < D)
    (hΔ : crossDifference A B C D ≠ 0) (hn : ((A:ℚ)/C)^3 ≠ 1)
    (zn : z ≠ 0)
    (hI : I = |product (((A:ℚ)/C)^3) (((B:ℚ)/D)^3)| * z^2)
    (hg : (crossDifference A B C D).natAbs=M^3*G*q^3) :
    ∃ t : ℚ, t ≠ 0 ∧ I = ((A:ℚ)*D*M*G*q)*t^2 := by
  let R : ℚ := ((A:ℚ)/C)^3
  let S : ℚ := ((B:ℚ)/D)^3
  have ap : 0 < (A:ℚ) := by exact_mod_cast ha
  have cp : 0 < (C:ℚ) := by exact_mod_cast hc
  have dp : 0 < (D:ℚ) := by exact_mod_cast hd
  have rp : 0 < R := pow_pos (div_pos ap cp) 3
  have hD : ((crossDifference A B C D : ℤ):ℚ) ≠ 0 := by exact_mod_cast hΔ
  have rs : R ≠ S := by
    apply sub_ne_zero.mp
    have e : R-S = (crossDifference A B C D : ℚ)/((C*D : ℤ):ℚ)^3 :=
      (projective_fraction hc.ne' hd.ne' hΔ).1
    rw [e]
    exact div_ne_zero hD (pow_ne_zero _ (by exact_mod_cast mul_ne_zero hc.ne' hd.ne'))
  have mh : (M:ℚ) ≠ 0 := by
    exact_mod_cast (show M ≠ 0 by rintro rfl; simp [hΔ] at hg)
  have qh : (q:ℚ) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 by rintro rfl; simp [hΔ] at hg)
  let A₀ := (1-R)/(R*(R-S))
  let C₀ := (A:ℚ)/((C:ℚ)^3*(D:ℚ)^2)
  have hI' : I = (R*|R-S|)*(A₀*z)^2 := by
    change I = |product R S| * z^2 at hI
    rw [hI,ratio_square rp rs]
    dsimp [A₀]
    ring
  have e : R*|R-S| = |((A*D*crossDifference A B C D : ℤ):ℚ)| * C₀^2 :=
    projective_square ha hc hd hΔ
  have co : |((A*D*crossDifference A B C D : ℤ):ℚ)| =
      ((A:ℚ)*D*M*G*q)*((M:ℚ)*q)^2 := by
    rw [Int.cast_mul,Int.cast_mul,abs_mul,abs_of_pos (mul_pos ap dp)]
    have en : |(crossDifference A B C D : ℚ)| =
        ((crossDifference A B C D).natAbs:ℚ) := by
      rw [←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    rw [en,hg]
    push_cast
    ring
  refine ⟨((M:ℚ)*q)*C₀*A₀*z,?_,?_⟩
  · have c : C₀ ≠ 0 :=
      div_ne_zero ap.ne' (mul_ne_zero (pow_ne_zero _ cp.ne') (pow_ne_zero _ dp.ne'))
    have a : A₀ ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hn.symm) (mul_ne_zero rp.ne' (sub_ne_zero.mpr rs))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero mh qh) c) a) zn
  · rw [hI',e,co]
    ring

theorem square_parity {p : ℕ} [Fact p.Prime] {I C t : ℚ}
    (cn : C ≠ 0) (tn : t ≠ 0) (h : I=C*t^2) :
    padicValRat p I%2 = padicValRat p C%2 := by
  rw [h,padicValRat.mul cn (pow_ne_zero _ tn),padicValRat.pow]
  omega

/-- At unequal root depths only the order in which the valuations occur
can produce a surviving parity. -/
theorem unequal_parity {p : ℕ} [Fact p.Prime] {R S : ℚ}
    (rn : R ≠ 0) (sn : S ≠ 0) (rs : R ≠ S)
    (ne : padicValRat p R ≠ padicValRat p S) :
    padicValRat p (R*(R-S))%2 =
      if padicValRat p R < padicValRat p S then 0
      else (padicValRat p R-padicValRat p S)%2 := by
  have ha : R+(-S) ≠ 0 := by simpa only [←sub_eq_add_neg] using sub_ne_zero.mpr rs
  have vd := padicValRat.add_eq_min (p := p) ha rn (neg_ne_zero.mpr sn)
    (by simpa only [padicValRat.neg] using ne)
  rw [←sub_eq_add_neg,padicValRat.neg] at vd
  rw [padicValRat.mul rn (sub_ne_zero.mpr rs),vd]
  split <;> rename_i h
  · rw [min_eq_left h.le]
    omega
  · rw [min_eq_right (not_lt.mp h)]
    omega

theorem equal_parity {p : ℕ} [Fact p.Prime] {R S : ℚ} {k : ℤ}
    (rn : R ≠ 0) (rs : R ≠ S)
    (h : padicValRat p (R-S) = padicValRat p R+k) :
    padicValRat p (R*(R-S))%2 = k%2 := by
  rw [padicValRat.mul rn (sub_ne_zero.mpr rs),h]
  omega

theorem paired_weights (m k : ℕ) (h : k ≤ 3*m) :
    let l₁ := min k (2*m-k)
    let l₂ := min (k-m) (3*m-k)
    (3*m+k)%2=(m+k)%2 ∧ k%3=(l₁+2*l₂)%3 := by
  exact ⟨by omega,WholeSquareMixedCubicTieContent.contact_weights m k h⟩

theorem joint_flex_examples :
    ((3*2+1)%2=1 ∧ 1%3=1) ∧ ((3*3+2)%2=1 ∧ 2%3=2) ∧
    ((3*1+1)%2=0 ∧ 1%3=1) := by decide

/-- For an ordinary diagonal pole, one may take R=2, S=2+t.
These formulas are used with t=p³ and a non-flex reduction. -/
theorem ordinary_diagonal {t : ℚ} (ht : t ≠ 0) :
    product 2 (2+t) = -(1/(2*t)) ∧
    WholeSquareMixedCubicTieGeometry.slope 2 (2+t) = 2*(1+t) ∧
    middle 2 (2+t) = 2+1/t := by
  have f : 2+t ≠ (2:ℚ) := fun h => ht (by linarith only [h])
  refine ⟨?_,?_,?_⟩
  · unfold product
    field_simp [ht]
    ring
  · unfold WholeSquareMixedCubicTieGeometry.slope
    ring
  · rw [(WholeSquareMixedCubicTieContent.reduced_relation f).1]
    field_simp [ht]
    ring

#print axioms axis_abs_perm
#print axioms physical_product
#print axioms paired_product
#print axioms physical_square
#print axioms ratio_square
#print axioms projective_square
#print axioms content_square
#print axioms square_carrier
#print axioms square_parity
#print axioms unequal_parity
#print axioms equal_parity
#print axioms paired_weights
#print axioms joint_flex_examples
#print axioms ordinary_diagonal

end OMA.SemiMagicCubes.WholeSquareMixedCubicTieSquareClass
