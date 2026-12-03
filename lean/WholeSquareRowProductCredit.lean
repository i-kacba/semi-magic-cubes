import WholeSquareRowProduct
import WholeSquareSplitPhase
import WholeSquareCubicCofactor

/-! Full three-distinct phase credit in the common row-product secant. -/
namespace OMA.SemiMagicCubes.WholeSquareRowProduct

open ResearchClaims WholeSquareSplitPhase WholeSquareTwoAgreementResidual
open WholeSquareMixedVandermonde WholeSquareMixedMinor
open scoped BigOperators

private theorem distinct_cube_product {F : Type*} [Field F] (u : Fin 3 → F)
    (cube : ∀ j, (u j)^3 = 1) (distinct : Function.Injective u) :
    u 0*u 1*u 2 = 1 := by
  have pair {j k : Fin 3} (h : j ≠ k) : (u j)^2+u j*u k+(u k)^2 = 0 := by
    apply (mul_eq_zero.mp (show (u j-u k)*((u j)^2+u j*u k+(u k)^2) = 0 by
      linear_combination cube j-cube k)).resolve_left (sub_ne_zero.mpr (distinct.ne h))
  have q01 := pair (by decide : (0 : Fin 3) ≠ 1)
  have q02 := pair (by decide : (0 : Fin 3) ≠ 2)
  have sum : u 0+u 1+u 2 = 0 := by
    apply (mul_eq_zero.mp (show (u 1-u 2)*(u 0+u 1+u 2) = 0 by
      linear_combination q01-q02)).resolve_left
        (sub_ne_zero.mpr (distinct.ne (by decide : (1 : Fin 3) ≠ 2)))
  rw [show u 2 = -u 0-u 1 by linear_combination sum]
  linear_combination cube 0 - u 0*q01

private theorem row_gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (s j : Fin 3) :
    SixGaps.gap g s = g (indexPair s).2 j^3-g (indexPair s).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair s).1 (indexPair s).2 0 j]

/-- The product of the three distinct phases is one. The resulting agreement
of row products modulo the prime lifts to the full cube-gap depth. -/
theorem row_product_dvd {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (s : Fin 3) (hit : (p : ℤ) ∣ SixGaps.gap g s)
    (hd : Function.Injective (ratio p g s)) :
    (p : ℤ)^padicValInt p (SixGaps.gap g s) ∣
      r g (indexPair s).2-r g (indexPair s).1 := by
  let i := (indexPair s).1
  let k := (indexPair s).2
  let x := g i
  let y := g k
  let u := ratio p g s
  let n := padicValInt p (SixGaps.gap g s)
  have nz (j : Fin 3) : (x j : ZMod p) ≠ 0 :=
    fun h => hu i j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have orient (j : Fin 3) : u j*(x j : ZMod p)=(y j : ZMod p) := by
    change ((y j : ZMod p)/(x j : ZMod p))*(x j : ZMod p) = (y j : ZMod p)
    exact div_mul_cancel₀ _ (nz j)
  have cube (j : Fin 3) : (u j)^3=1 := by
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((row_gap_at hg s j) ▸ hit)
    push_cast at a
    have eq : (y j : ZMod p)^3=(x j : ZMod p)^3 := sub_eq_zero.mp a
    change ((y j : ZMod p)/(x j : ZMod p))^3 = 1
    rw [div_pow,eq,div_self (pow_ne_zero 3 (nz j))]
  have prod := distinct_cube_product u cube hd
  have same : (r g k : ZMod p) = (r g i : ZMod p) := by
    change ((y 0*y 1*y 2 : ℤ) : ZMod p) = ((x 0*x 1*x 2 : ℤ) : ZMod p)
    push_cast
    rw [← orient 0,← orient 1,← orient 2]
    linear_combination ((x 0 : ZMod p)*x 1*x 2)*prod
  have agree : (p : ℤ) ∣ r g k-r g i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp same.symm
  have unit : ¬ (p : ℤ) ∣ r g i := by
    intro d
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
    change ((x 0*x 1*x 2 : ℤ) : ZMod p)=0 at z
    push_cast at z
    exact mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2) z
  have edge (j : Fin 3) : (p : ℤ)^n ∣ y j^3-x j^3 := by
    change (p : ℤ)^n ∣ g k j^3-g i j^3
    rw [← row_gap_at hg s j]
    exact padicValInt_dvd _
  have factor : (r g k)^3-(r g i)^3 =
      (y 0^3-x 0^3)*y 1^3*y 2^3+x 0^3*(y 1^3-x 1^3)*y 2^3+
        x 0^3*x 1^3*(y 2^3-x 2^3) := by
    change (y 0*y 1*y 2)^3-(x 0*x 1*x 2)^3 = _
    ring
  have powdiff : (p : ℤ)^n ∣ (r g k)^3-(r g i)^3 := by
    rw [factor]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (edge 0) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (edge 1) _) _))
      (dvd_mul_of_dvd_right (edge 2) _)
  rw [← CompatibleGap.sub_mul_q (r g k) (r g i),CompatibleGap.q_comm] at powdiff
  have cop := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
    (CompatibleGap.q_not_dvd_of_congr hp3 unit agree)
  exact cop.pow_left.dvd_of_dvd_mul_right powdiff

/-- The same secant determinant receives the full power regardless of the labels. -/
theorem gap_power_dvd_J {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (s : Fin 3) (hit : (p : ℤ) ∣ SixGaps.gap g s)
    (hd : Function.Injective (ratio p g s)) :
    (p : ℤ)^padicValInt p (SixGaps.gap g s) ∣ J g := by
  let e (s : Fin 3) := (p : ℤ)^padicValInt p (SixGaps.gap g s)
  have dr := row_product_dvd hp3 hg hu s hit hd
  have dt : e s ∣ t g (indexPair s).2-t g (indexPair s).1 := padicValInt_dvd _
  change e s ∣ J g
  fin_cases s
  · change e 0 ∣ _
    exact dvd_sub (dvd_mul_of_dvd_right dr _) (dvd_mul_of_dvd_left dt _)
  · change e 1 ∣ _
    exact dvd_sub (dvd_mul_of_dvd_left dt _) (dvd_mul_of_dvd_right dr _)
  · change e 2 ∣ _
    have id : J g = (t g 2-t g 1)*(r g 1-r g 0)-(t g 1-t g 0)*(r g 2-r g 1) := by
      unfold J
      ring
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_left dt _) (dvd_mul_of_dvd_right dr _)

private theorem single_val {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {s : Fin 3} (h : SingleRowCollision p g s) :
    padicValInt p (SixGaps.gapProduct g) = padicValInt p (SixGaps.gap g s) := by
  rw [ResidualGapProduct.val_gapProduct hg, Finset.sum_eq_single s]
  · simp only [fun j => padicValInt.eq_zero_of_not_dvd (h.2.2 j),Finset.sum_const_zero,add_zero]
  · intro j _ hj
    exact padicValInt.eq_zero_of_not_dvd (h.2.1 j hj)
  · simp

theorem full_power_dvd_J {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (h : ThreeDistinct p g) :
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ J g := by
  obtain ⟨hu,s,hs,hd⟩ := h
  rw [single_val hg hs]
  exact gap_power_dvd_J hp3 hg hu s hs.1 hd

private theorem depth_le {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0)
    {n : ℕ} (dv : (p : ℤ)^n ∣ z) : n ≤ padicValInt p z :=
  ((padicValInt_dvd_iff _ _).mp dv).resolve_left hz

private theorem val_gcd {p : ℕ} [Fact p.Prime] {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt p (Int.gcd x y : ℤ) = min (padicValInt p x) (padicValInt p y) := by
  have hc : (Int.gcd x y : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  have d : (p : ℤ)^padicValInt p (Int.gcd x y : ℤ) ∣ (Int.gcd x y : ℤ) := padicValInt_dvd _
  exact le_antisymm (le_min (depth_le hx (d.trans (Int.gcd_dvd_left _ _)))
      (depth_le hy (d.trans (Int.gcd_dvd_right _ _))))
    (depth_le hc (Int.dvd_coe_gcd ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd x))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd y))))

private theorem val_quotient {p : ℕ} [Fact p.Prime] {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt p (x / (Int.gcd x y : ℤ)) = padicValInt p x - padicValInt p y := by
  let Q := x / (Int.gcd x y : ℤ)
  have e : Q*(Int.gcd x y : ℤ) = x := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have qz : Q ≠ 0 := fun h => hx (by rw [← e,h,zero_mul])
  have gz : (Int.gcd x y : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  have v := congrArg (padicValInt p) e
  rw [padicValInt.mul qz gz,val_gcd hx hy] at v
  change padicValInt p Q = _
  omega

theorem cofactor_val_le {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    (T : Finset ℕ) :
    padicValInt p (cofactor g T) ≤ padicValInt p (SixGaps.gapProduct g) -
      padicValInt p ((Matrix.of g).det * minor g) := by
  let K := minor g
  let D := (Matrix.of g).det
  let R := residual g
  let E := cofactor g T
  let A : ℤ := Int.gcd R (multiplier g T)
  have dp : D ≠ 0 := (RootDeterminant.det_pos_int hg).ne'
  have kp : K ≠ 0 := (minor_pos_int hg).ne'
  have rp : R ≠ 0 := (residual_pos hg).ne'
  have ep : E ≠ 0 := (WholeSquareCubicCofactor.pos hg T).ne'
  have ap : A ≠ 0 := by
    change (Int.gcd R (multiplier g T) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (multiplier g T) rp).ne'
  have ra := val_quotient (p := p) (ResidualGapProduct.gapProduct_pos hg).ne' kp
  change padicValInt p R = _ at ra
  have det_dvd : D ∣ multiplier g T := by unfold multiplier; exact dvd_mul_right _ _
  have ga : (Int.gcd R D : ℤ) ∣ A :=
    Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right _ _).trans det_dvd)
  have a := depth_le ap ((padicValInt_dvd (p := p) (Int.gcd R D : ℤ)).trans ga)
  rw [val_gcd rp dp] at a
  have f : E*A = R := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have v := congrArg (padicValInt p) f
  rw [padicValInt.mul ep ap] at v
  change padicValInt p E ≤ _ - padicValInt p (D*K)
  rw [padicValInt.mul dp kp]
  omega

def cleanedJ (g f : Grid ℤ) : ℤ :=
  J f / (Int.gcd (J f) ((Matrix.of g).det * minor g) : ℤ)

private theorem cleaned_credit {p : ℕ} [Fact p.Prime] {g f : Grid ℤ}
    (hg : SortedRootGrid g) (T : Finset ℕ)
    (d : (p : ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ J f) :
    (p : ℤ)^padicValInt p (cofactor g T) ∣ cleanedJ g f := by
  by_cases z : J f = 0
  · simp [cleanedJ,z]
  have dk := mul_ne_zero (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne'
  have e := val_quotient (p := p) z dk
  change padicValInt p (cleanedJ g f) = _ at e
  have h := cofactor_val_le (p := p) hg T
  have grade := depth_le z d
  have le : padicValInt p (cofactor g T) ≤ padicValInt p (cleanedJ g f) := by omega
  exact (pow_dvd_pow _ le).trans (padicValInt_dvd _)

/-- Actual powers in the cofactor for row collisions divide one secant with
its determinant and mixed-minor content removed. -/
theorem selected_cofactor_dvd_J {g : Grid ℤ} (hg : SortedRootGrid g) (T S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hc : ∀ p (h : p ∈ S), @ThreeDistinct p ⟨hp p h⟩ g) :
    selectedPart (cofactor g T) S ∣ cleanedJ g g := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  have p3 : p ≠ 3 := by have := hs p h; omega
  exact cleaned_credit hg T (full_power_dvd_J p3 hg (hc p h))

/-- The same selected set can mix either orientation. Each prime needs one
of the two cleaned secants. -/
theorem selected_cofactor_dvd_both {g : Grid ℤ} (hg : SortedRootGrid g) (T S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hc : ∀ p (h : p ∈ S), @ThreeDistinct p ⟨hp p h⟩ g ∨
      @ThreeDistinct p ⟨hp p h⟩ (SixGaps.transpose g)) :
    selectedPart (cofactor g T) S ∣ lcm (cleanedJ g g) (cleanedJ g (SixGaps.transpose g)) := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  have p3 : p ≠ 3 := by have := hs p h; omega
  rcases hc p h with a | b
  · exact (cleaned_credit hg T (full_power_dvd_J p3 hg a)).trans (dvd_lcm_left _ _)
  · have d := full_power_dvd_J (g := SixGaps.transpose g) p3 (AxialSearch.transpose_grid hg) b
    have tr : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
    rw [tr] at d
    exact (cleaned_credit hg T d).trans (dvd_lcm_right _ _)

#print axioms row_product_dvd
#print axioms gap_power_dvd_J
#print axioms full_power_dvd_J
#print axioms cofactor_val_le
#print axioms selected_cofactor_dvd_J
#print axioms selected_cofactor_dvd_both

end OMA.SemiMagicCubes.WholeSquareRowProduct
