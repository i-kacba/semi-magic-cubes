import AllGapDeterminant
import WholeSquareMixedVandermondeArithmetic

/-! The mixed minor captures the same polynomial Vandermonde credit at the ramified prime. -/
namespace OMA.SemiMagicCubes.WholeSquareThreeMixed

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde
open Polynomial Matrix CompatibleGap ThreeGapDeterminant
open RootDeterminant (three_dvd_cube_sub)

private noncomputable abbrev Bi := Polynomial (Polynomial ℤ)

private def augment (g : Grid ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => g i j-g i 0-g 0 j+g 0 0+1

private theorem augment_det (g : Grid ℤ) : (augment g).det = minor g := by
  simp only [augment,Matrix.det_fin_three,Matrix.of_apply,minor,m,
    show (0 : Fin 2).castSucc = 0 from rfl,show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl,show (1 : Fin 2).succ = 2 from rfl]
  ring

private noncomputable def specializeY (P : Bi) (b : ℤ) : Bi :=
  P.map ((C : ℤ →+* Polynomial ℤ).comp (evalRingHom b))

private theorem specializeY_eval (P : Bi) (b x y : ℤ) :
    ((specializeY P b).eval (C x)).eval y = (P.eval (C x)).eval b := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [specializeY,Polynomial.map_add,eval_add] at hp hq ⊢
    rw [hp,hq]
  | monomial n c => simp [specializeY,eval_monomial,RingHom.comp_apply]

/-- Both root Vandermondes also divide the mixed minor of any integer
bivariate polynomial table. The augmented table has determinant equal to the minor. -/
theorem polynomial_minor (P : Bi) (a b : Fin 3 → ℤ) :
    vdm a * vdm b ∣ minor (fun i j => (P.eval (C (a i))).eval (b j)) := by
  let G : Grid ℤ := fun i j => (P.eval (C (a i))).eval (b j)
  let Q : Bi := P-specializeY P (b 0)-C (P.eval (C (a 0)))+
    C (C ((P.eval (C (a 0))).eval (b 0)))+1
  have eq : (Matrix.of fun i j => (Q.eval (C (a i))).eval (b j)) = augment G := by
    ext i j
    simp only [Q,Matrix.of_apply,augment,G,eval_add,eval_sub,eval_C,eval_one,specializeY_eval]
  change vdm a * vdm b ∣ minor G
  rw [← augment_det G, ← eq]
  exact polynomial_det Q a b

/-- Entrywise congruence transfers the mixed minor at arbitrary modulus. -/
theorem minor_congr {N : ℕ} {g f : Grid ℤ} (h : ∀ i j, (N : ℤ) ∣ g i j-f i j) :
    (N : ℤ) ∣ minor g-minor f := by
  have eq : (fun i j => (g i j : ZMod N)) = fun i j => (f i j : ZMod N) := by
    funext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mpr (h i j)).symm
  have cast (z : Grid ℤ) : ((minor z : ℤ) : ZMod N) = minor (fun i j => (z i j : ZMod N)) := by
    simp only [minor,m,Int.cast_add,Int.cast_sub,Int.cast_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
  rw [Int.cast_sub,cast,cast,eq,sub_self]

private theorem axis_dvd (a : Fin 3 → ℤ) (hu : ∀ i, ¬3 ∣ a i) :
    (3 : ℤ)^axisExponent a ∣ vdm a := by
  simp only [axisExponent,edge_exponent (hu 1) (hu 0),edge_exponent (hu 2) (hu 0),
    edge_exponent (hu 2) (hu 1),pow_add,vdm]
  exact mul_dvd_mul (mul_dvd_mul (pow_val_dvd _) (pow_val_dvd _)) (pow_val_dvd _)

/-- The exponent `threeCredit` divides the mixed minor without any assumption on its relation to the root determinant. -/
theorem three_credit {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    (3 : ℤ)^AllGapDeterminant.threeCredit g ∣ minor g := by
  classical
  let a (i : Fin 3) := g i 0
  let b (j : Fin 3) := g 0 j
  let n := axisExponent a+axisExponent b
  have cred : AllGapDeterminant.threeCredit g = n := by
    simp [AllGapDeterminant.threeCredit,hu,Fin.sum_univ_three,SixGaps.gap,SixGaps.transpose,
      indexPair,n,axisExponent,a,b]
  rw [cred]
  have base : (3 : ℤ)^n ∣ vdm a*vdm b := by
    rw [show n = axisExponent a+axisExponent b from rfl,pow_add]
    exact mul_dvd_mul (axis_dvd a (fun i => hu i 0)) (axis_dvd b (hu 0))
  obtain ⟨P,close⟩ := root_interpolation (Matrix.of g)
    (RootDeterminant.additiveCubes_of_sortedRootGrid hg) hu n
  let F : Grid ℤ := fun i j => (P.eval (C (a i))).eval (b j)
  have diff : (3 : ℤ)^n ∣ minor g-minor F := by
    have d := minor_congr (N := 3^n) (g := g) (f := F) (fun i j => by
      push_cast
      exact (pow_dvd_pow (3 : ℤ) (Nat.le_succ n)).trans (close i j))
    exact_mod_cast d
  have val : (3 : ℤ)^n ∣ minor F := base.trans (polynomial_minor P a b)
  simpa only [sub_add_cancel] using dvd_add diff val

/-- The extra contribution of one gap beyond the credited exponent. -/
def collisions (a : Fin 3 → ℤ) : ℕ :=
  (if 3 ∣ a 1-a 0 then 1 else 0)+(if 3 ∣ a 2-a 0 then 1 else 0)+(if 3 ∣ a 2-a 1 then 1 else 0)

private theorem edge_account {x y : ℤ} (nz : x^3-y^3 ≠ 0) :
    padicValInt 3 (x^3-y^3) =
      (padicValInt 3 (x^3-y^3)-1)+(if 3 ∣ x-y then 1 else 0) := by
  have cx := three_dvd_cube_sub x
  have cy := three_dvd_cube_sub y
  split_ifs with same
  · have dv : (3 : ℤ)^1 ∣ x^3-y^3 := by rw [pow_one]; omega
    have low := le_val_of_dvd nz dv
    omega
  · have dv : ¬ (3 : ℤ) ∣ x^3-y^3 := by omega
    simp [padicValInt.eq_zero_of_not_dvd dv]

theorem valuation_account {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    padicValInt 3 (SixGaps.gapProduct g) = AllGapDeterminant.threeCredit g+
      collisions (fun i => g i 0)+collisions (g 0) := by
  classical
  have vg := ResidualGapProduct.val_gapProduct hg 3
  have edge {i j : Fin 3} (ij : i < j) : g j 0^3-g i 0^3 ≠ 0 ∧ g 0 j^3-g 0 i^3 ≠ 0 := by
    have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
    exact ⟨sub_ne_zero.mpr (cube (hg.2.2.2.1 0 ij)).ne',
      sub_ne_zero.mpr (cube (hg.2.2.1 0 ij)).ne'⟩
  have e01 := edge (by decide : (0 : Fin 3)<1)
  have e02 := edge (by decide : (0 : Fin 3)<2)
  have e12 := edge (by decide : (1 : Fin 3)<2)
  have h1 := edge_account e01.1
  have h2 := edge_account e02.1
  have h3 := edge_account e12.1
  have h4 := edge_account e01.2
  have h5 := edge_account e02.2
  have h6 := edge_account e12.2
  simp only [AllGapDeterminant.threeCredit,if_pos hu,Fin.sum_univ_three,SixGaps.gap,
    SixGaps.transpose,indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,collisions] at vg ⊢
  omega

private theorem collisions_le_three (a : Fin 3 → ℤ) : collisions a ≤ 3 := by
  unfold collisions
  split_ifs <;> decide

private theorem collisions_le_one {a : Fin 3 → ℤ} (h : ¬ ∀ i, 3 ∣ a i-a 0) :
    collisions a ≤ 1 := by
  have bad : ¬ ((3 : ℤ) ∣ a 1-a 0) ∨ ¬ ((3 : ℤ) ∣ a 2-a 0) := by
    by_contra! p
    apply h
    intro i
    fin_cases i
    · simp
    · exact p.1
    · exact p.2
  unfold collisions
  split_ifs <;> omega

private theorem residual_le {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℕ}
    (h : padicValInt 3 (SixGaps.gapProduct g) ≤ padicValInt 3 (minor g)+d) :
    padicValInt 3 (residual g) ≤ d := by
  let Δ := SixGaps.gapProduct g
  let c := captured g
  have dp := ResidualGapProduct.gapProduct_pos hg
  have cp : 0 < c := by unfold c captured; exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) dp.ne'
  have dd : (3 : ℤ)^min (padicValInt 3 Δ) (padicValInt 3 (minor g)) ∣ c := by
    unfold c captured
    apply Int.dvd_coe_gcd
    · exact (pow_dvd_pow (3 : ℤ) (min_le_left (padicValInt 3 Δ) (padicValInt 3 (minor g)))).trans
        (pow_val_dvd Δ)
    · exact (pow_dvd_pow (3 : ℤ) (min_le_right (padicValInt 3 Δ) (padicValInt 3 (minor g)))).trans
        (pow_val_dvd (minor g))
  have l := le_val_of_dvd cp.ne' dd
  have e := congrArg (padicValInt 3) (residual_factor g)
  change padicValInt 3 Δ = padicValInt 3 (c*residual g) at e
  rw [padicValInt.mul (p := 3) cp.ne' (residual_pos hg).ne'] at e
  change padicValInt 3 Δ ≤ padicValInt 3 (minor g)+d at h
  omega

theorem valuation_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    padicValInt 3 (SixGaps.gapProduct g) ≤ padicValInt 3 (minor g)+6 := by
  have cap := le_val_of_dvd (minor_pos_int hg).ne' (three_credit hg hu)
  have a := collisions_le_three (fun i => g i 0)
  have b := collisions_le_three (g 0)
  have e := valuation_account hg hu
  omega

theorem valuation_bound_partial {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j)
    (mixedResidues : ¬ ∀ i j, 3 ∣ g i j-g 0 0) :
    padicValInt 3 (SixGaps.gapProduct g) ≤ padicValInt 3 (minor g)+4 := by
  have cap := le_val_of_dvd (minor_pos_int hg).ne' (three_credit hg hu)
  have e := valuation_account hg hu
  by_cases a : ∀ i, 3 ∣ g i 0-g 0 0
  · have b : ¬ ∀ j, 3 ∣ g 0 j-g 0 0 := by
      intro b
      apply mixedResidues
      intro i j
      have add := hg.2.2.2.2 i j
      have ra := three_dvd_cube_sub (g i 0)
      have rb := three_dvd_cube_sub (g 0 j)
      have rc := three_dvd_cube_sub (g 0 0)
      have rd := three_dvd_cube_sub (g i j)
      have ha := a i
      have hb := b j
      omega
    have r := collisions_le_three (fun i => g i 0)
    have c := collisions_le_one (a := g 0) b
    omega
  · have r := collisions_le_one (a := fun i => g i 0) a
    have c := collisions_le_three (g 0)
    omega

theorem residual_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    padicValInt 3 (residual g) ≤ 6 := residual_le hg (valuation_bound hg hu)

theorem residual_bound_partial {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j)
    (mixedResidues : ¬ ∀ i j, 3 ∣ g i j-g 0 0) :
    padicValInt 3 (residual g) ≤ 4 := residual_le hg (valuation_bound_partial hg hu mixedResidues)

#print axioms polynomial_minor
#print axioms three_credit
#print axioms valuation_account
#print axioms valuation_bound
#print axioms valuation_bound_partial
#print axioms residual_bound
#print axioms residual_bound_partial

end OMA.SemiMagicCubes.WholeSquareThreeMixed
