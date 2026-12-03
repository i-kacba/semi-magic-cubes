import WholeSquareUnitaryCubes
import WholeSquareUnitaryFiveControl
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Arithmetic descent of the three-by-three unitary lift. -/
namespace OMA.SemiMagicCubes.WholeSquareUnitaryDescent

open WholeSquareUnitaryCubes
open Matrix

abbrev K (J : ℚ) := QuadraticAlgebra ℚ (-J) 0

private instance quadraticField (J : ℚ) [h : Fact (0 < J)] :
    Fact (∀ u : ℚ, u ^ 2 ≠ -J + 0 * u) :=
  ⟨fun u e => by nlinarith only [h.out, sq_nonneg u, e]⟩

def IsNorm (J q : ℚ) : Prop := ∃ z : K J, z.norm = q

theorem isNorm_iff (J q : ℚ) : IsNorm J q ↔ ∃ x y : ℚ, x^2 + J*y^2 = q := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨x,y,by simpa [QuadraticAlgebra.norm_def,pow_two, mul_assoc] using h⟩
  · rintro ⟨x,y,h⟩
    refine ⟨⟨x,y⟩,?_⟩
    simpa [QuadraticAlgebra.norm_def,pow_two, mul_assoc] using h

private abbrev qcast (J : ℚ) := algebraMap ℚ (K J)

def phase (m : Table) (r c : I) (ε : ℚ) : K (disc m) :=
  ⟨-traceTerm m r c / 2, ε / 2⟩

/-- The first row and column are rational. Each other entry records a
rectangle product with the sign given by its position. -/
def canonical (m : Table) : Matrix I I (K (disc m)) :=
  ![![⟨m 0 0 * m 0 0,0⟩, ⟨m 0 0 * m 0 1,0⟩, ⟨m 0 0 * m 0 2,0⟩],
    ![⟨m 1 0 * m 0 0,0⟩, phase m 0 0 1, phase m 0 1 (-1)],
    ![⟨m 2 0 * m 0 0,0⟩, phase m 1 0 (-1), phase m 1 1 1]]

theorem canonical_norm (m : Table) (S : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (i j : I) :
    (canonical m i j).norm = m 0 0 * m i 0 * m 0 j * m i j := by
  have h (r c : I) (e : ℚ) (he : e^2 = 1) :
      (phase m r c e).norm = rectangle m r c := by
    have eq := common_discriminant m S rows cols r c
    simp only [phase, QuadraticAlgebra.norm_def, zero_mul]
    linear_combination eq/4 + disc m * he/4
  fin_cases i <;> fin_cases j <;>
    simp [canonical, h, rectangle, pairProduct, first, second, pow_two,
      QuadraticAlgebra.norm_def] <;> ring

section MatrixGram

variable {F : Type*} [CommRing F] [StarRing F]

def gram (w : I → F) (A : Matrix I I F) : Matrix I I F :=
  fun i k => ∑ j, w j * (A i j * star (A k j))

theorem gram_apply (w : I → F) (A : Matrix I I F) (i k : I) :
    gram w A i k = ∑ j, w j * (A i j * star (A k j)) := rfl

theorem gram_matrix (w : I → F) (A : Matrix I I F) :
    gram w A = A * diagonal w * Aᴴ := by
  apply Matrix.ext
  intro i k
  rw [gram_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_scale (w : I → F) (A : Matrix I I F) (r c : I → F) (i k : I) :
    gram w (fun i j => r i * A i j * c j) i k =
      (r i * star (r k)) * gram (fun j => w j * (c j * star (c j))) A i k := by
  simp only [gram, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_star (w : I → F) (hw : ∀ j, star (w j) = w j)
    (A : Matrix I I F) (i k : I) : star (gram w A k i) = gram w A i k := by
  rw [gram_apply, gram_apply, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul, star_mul, star_star, hw]
  ring

end MatrixGram

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem canonical_gram (m : Table) (S : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (nz : ∀ i j, m i j ≠ 0) :
    gram (fun j => qcast _ ((m 0 j)⁻¹)) (canonical m) =
      diagonal (fun i => qcast _ (S * m 0 0 * m i 0)) := by
  let P := canonical m
  let w (j : I) := qcast (disc m) ((m 0 j)⁻¹)
  have diag (i : I) : gram w P i i = qcast _ (S * m 0 0 * m i 0) := by
    rw [gram_apply]
    simp only [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, P,
      canonical_norm m S rows cols, w, ← map_mul]
    rw [← map_sum]
    have h (j : I) : (m 0 j)⁻¹ * (m 0 0 * m i 0 * m 0 j * m i j) =
        (m 0 0 * m i 0) * m i j := by field_simp [nz]
    simp only [h, ← Finset.mul_sum, rows]
    congr 1
    ring
  have symm (i k : I) := gram_star w (by intro j; ext <;> simp [w]) P i k
  have off : gram w P 0 1 = 0 ∧ gram w P 0 2 = 0 ∧ gram w P 1 2 = 0 := by
    let weights (j : I) : K (disc m) := ⟨(m 0 j)⁻¹,0⟩
    change gram weights (canonical m) 0 1 = 0 ∧ gram weights (canonical m) 0 2 = 0 ∧
      gram weights (canonical m) 1 2 = 0
    have eq := chart_of_sums m S rows cols
    have n0 := nz 0 0
    have n1 := nz 0 1
    have n2 := nz 0 2
    let a := m 0 0
    let b := m 0 1
    let c := m 1 0
    let d := m 1 1
    change m = chart S a b c d at eq
    rw [eq] at n0 n1 n2
    change a ≠ 0 at n0
    change b ≠ 0 at n1
    change S-a-b ≠ 0 at n2
    refine ⟨?_,?_,?_⟩ <;> rw [gram_apply, Fin.sum_univ_three] <;> apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,
        QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] <;>
      dsimp only [weights] <;>
      rw [eq] <;>
      simp [canonical, phase, disc, heron, traceTerm, pairProduct, chart, first, second, third,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;>
      field_simp [n0,n1,n2] <;> ring
  apply Matrix.ext
  intro i k
  by_cases e : i = k
  · subst k
    simpa [P,w] using diag i
  · rw [Matrix.diagonal_apply_ne _ e]
    change gram w P i k = 0
    fin_cases i <;> fin_cases k <;>
      first
      | exact (e rfl).elim
      | exact off.1
      | exact off.2.1
      | exact off.2.2
      | exact (symm 1 0).symm.trans (by rw [off.1,star_zero])
      | exact (symm 2 0).symm.trans (by rw [off.2.1,star_zero])
      | exact (symm 2 1).symm.trans (by rw [off.2.2,star_zero])

theorem norm_mul {J a b : ℚ} (ha : IsNorm J a) (hb : IsNorm J b) : IsNorm J (a*b) := by
  obtain ⟨z,rfl⟩ := ha
  obtain ⟨w,rfl⟩ := hb
  exact ⟨z*w, map_mul QuadraticAlgebra.norm z w⟩

theorem norm_square (J a : ℚ) : IsNorm J (a^2) :=
  ⟨qcast J a, QuadraticAlgebra.norm_algebraMap a⟩

theorem norm_inverse {J a : ℚ} (ha : IsNorm J a) : IsNorm J a⁻¹ := by
  obtain ⟨z,h⟩ := ha
  refine ⟨qcast J a⁻¹ * star z,?_⟩
  simp only [map_mul, QuadraticAlgebra.norm_algebraMap, QuadraticAlgebra.norm_star,h]
  by_cases e : a=0
  · simp [e]
  · field_simp

theorem norm_ratio {J a b : ℚ} (ha : IsNorm J a) (hb : IsNorm J b) : IsNorm J (a/b) := by
  rw [div_eq_mul_inv]
  exact norm_mul ha (norm_inverse hb)

theorem norm_cube_iff {J a : ℚ} (ha : a ≠ 0) : IsNorm J (a^3) ↔ IsNorm J a := by
  constructor
  · intro hn
    convert norm_ratio hn (norm_square J a) using 1
    field_simp
  · intro hn
    simpa [pow_succ] using norm_mul (norm_square J a) hn

section Rescale

variable {F : Type*} [CommRing F] [StarRing F] [Algebra ℚ F]
private abbrev castQ := algebraMap ℚ F

def IsLift (m : Table) (S l : ℚ) (A : Matrix I I F) : Prop :=
  (∀ i j, A i j * star (A i j) = castQ (l*m i j)) ∧
  A*Aᴴ = diagonal (fun _ => castQ (l*S))

theorem lift_from_factors (m : Table) (S l : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (nz : ∀ i j, m i j ≠ 0)
    (φ : K (disc m) →ₐ[ℚ] F) (hφ : ∀ z, φ (star z) = star (φ z))
    (r c : I → F) (hr : ∀ i, r i * star (r i) = castQ (m 0 0 * m i 0)⁻¹)
    (hc : ∀ j, c j * star (c j) = castQ (l*(m 0 j)⁻¹)) :
    IsLift m S l (fun i j => r i * φ (canonical m i j) * c j) := by
  let P : Matrix I I F := fun i j => φ (canonical m i j)
  let w (j : I) := (castQ (F:=F)) ((m 0 j)⁻¹)
  let A : Matrix I I F := fun i j => r i * P i j * c j
  have norms (i j : I) : P i j * star (P i j) =
      castQ (m 0 0 * m i 0 * m 0 j * m i j) := by
    dsimp [P]
    rw [← hφ, ← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      canonical_norm m S rows cols]
    exact φ.commutes _
  have wg (i k : I) : gram w P i k = if i=k then castQ (S*m 0 0*m i 0) else 0 := by
    calc
      gram w P i k = φ (gram (fun j => qcast _ ((m 0 j)⁻¹)) (canonical m) i k) := by
        simp only [gram, map_sum, map_mul, hφ, AlgHom.commutes, P, w]
      _ = _ := by
        rw [canonical_gram m S rows cols nz]
        by_cases e : i=k
        · subst k
          simp
        · simp [e]
  have scale (i k : I) :
      gram (fun j => castQ (l*(m 0 j)⁻¹)) P i k = castQ l * gram w P i k := by
    simp only [gram, w, map_mul, Finset.mul_sum, mul_assoc]
  change IsLift m S l A
  constructor
  · intro i j
    calc
      A i j * star (A i j) =
          (r i * star (r i)) * (P i j * star (P i j)) * (c j * star (c j)) := by
        simp only [A,star_mul]; ring
      _ = castQ (l*m i j) := by
        rw [hr,norms,hc,← map_mul,← map_mul]
        congr 1
        field_simp [nz]
  · have eq : gram (fun _ => (1:F)) A = A*Aᴴ := by rw [gram_matrix]; simp
    rw [← eq]
    apply Matrix.ext
    intro i k
    change gram (fun _ => (1:F)) (fun i j => r i * P i j * c j) i k = _
    simp only [gram_scale, one_mul, hc, scale, wg]
    by_cases e : i=k
    · subst k
      rw [if_pos rfl,Matrix.diagonal_apply_eq,hr,← map_mul,← map_mul]
      congr 1
      field_simp [nz]
    · simp [e]

end Rescale

theorem scaled_lift_iff (m : Table) (S l : ℚ)
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (nz : ∀ i j, m i j ≠ 0) (hn : l ≠ 0) :
    (∃ A : Matrix I I (K (disc m)), IsLift m S l A) ↔
      ∀ i j, IsNorm (disc m) (l*m i j) := by
  constructor
  · rintro ⟨A,h,_⟩ i j
    refine ⟨A i j,?_⟩
    simpa using congrArg QuadraticAlgebra.re
      ((QuadraticAlgebra.algebraMap_norm_eq_mul_star (A i j)).trans (h i j))
  · intro h
    have nr (i : I) : IsNorm (disc m) (m 0 0*m i 0)⁻¹ := by
      apply norm_inverse
      convert norm_ratio (norm_mul (h 0 0) (h i 0)) (norm_square _ l) using 1
      field_simp
    have nc (j : I) : IsNorm (disc m) (l*(m 0 j)⁻¹) := by
      convert norm_ratio (h 0 j) (norm_square _ (m 0 j)) using 1
      field_simp [nz]
    choose r hr using nr
    choose c hc using nc
    refine ⟨_,lift_from_factors m S l rows cols nz (AlgHom.id ℚ _) (fun _ => rfl)
      r c (fun i => ?_) (fun j => ?_)⟩
    · rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hr]
    · rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hc]

theorem exists_multiplier_iff (m : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (pos : ∀ i j, 0 < m i j) :
    (∃ l : ℚ, 0 < l ∧ ∃ A : Matrix I I (K (disc m)), IsLift m S l A) ↔
      ∀ i j, IsNorm (disc m) (m i j / m 0 0) := by
  have nz (i j : I) := (pos i j).ne'
  constructor
  · rintro ⟨l,lpos,h⟩ i j
    have n := (scaled_lift_iff m S l rows cols nz lpos.ne').mp h
    convert norm_ratio (n i j) (n 0 0) using 1
    field_simp [nz,lpos.ne']
  · intro h
    refine ⟨(m 0 0)⁻¹, inv_pos.mpr (pos 0 0),
      (scaled_lift_iff m S _ rows cols nz (inv_ne_zero (nz 0 0))).mpr ?_⟩
    intro i j
    simpa [div_eq_mul_inv,mul_comm] using h i j

theorem determinant_norm (m : Table) (S l : ℚ)
    (A : Matrix I I (K (disc m))) (h : IsLift m S l A) :
    A.det.norm = (l*S)^3 := by
  have e := congrArg Matrix.det h.2
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at e
  simpa [Fin.prod_univ_three,pow_succ,mul_assoc] using congrArg QuadraticAlgebra.re e

theorem multiplier_sum_norm (m : Table) (S l : ℚ)
    (A : Matrix I I (K (disc m))) (h : IsLift m S l A) (hn : l*S ≠ 0) :
    IsNorm (disc m) (l*S) :=
  (norm_cube_iff hn).mp ⟨A.det,determinant_norm m S l A h⟩

theorem normalized_lift_iff (m : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (pos : ∀ i j, 0 < m i j) :
    (∃ A : Matrix I I (K (disc m)), IsLift m S S⁻¹ A) ↔
      ∀ i j, IsNorm (disc m) (m i j / m 0 0) := by
  have Sp : 0 < S := by
    rw [← rows 0, Fin.sum_univ_three]
    exact add_pos (add_pos (pos 0 0) (pos 0 1)) (pos 0 2)
  have nz (i j : I) := (pos i j).ne'
  constructor
  · intro h
    exact (exists_multiplier_iff m S rows cols pos).mp ⟨_,inv_pos.mpr Sp,h⟩
  · intro h
    obtain ⟨l,lp,A,hA⟩ := (exists_multiplier_iff m S rows cols pos).mpr h
    have n := (scaled_lift_iff m S _ rows cols nz lp.ne').mp ⟨A,hA⟩
    have det := multiplier_sum_norm m S l A hA (mul_ne_zero lp.ne' Sp.ne')
    apply (scaled_lift_iff m S _ rows cols nz (inv_ne_zero Sp.ne')).mpr
    intro i j
    convert norm_ratio (n i j) det using 1
    field_simp [Sp.ne',lp.ne']

/-- In the cube case the absolute norm tests are the tests on the roots. -/
theorem cube_lift_iff (x : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, cubes x i j = S) (cols : ∀ j, ∑ i, cubes x i j = S)
    (nz : ∀ i j, x i j ≠ 0) :
    (∃ A : Matrix I I (K (disc (cubes x))), IsLift (cubes x) S 1 A) ↔
      ∀ i j, IsNorm (disc (cubes x)) (x i j) := by
  rw [scaled_lift_iff _ S 1 rows cols (fun i j => pow_ne_zero _ (nz i j)) one_ne_zero]
  simp only [one_mul,cubes,norm_cube_iff (nz _ _)]

theorem cube_multiplier_iff (x : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, cubes x i j = S) (cols : ∀ j, ∑ i, cubes x i j = S)
    (pos : ∀ i j, 0 < x i j) :
    (∃ l : ℚ, 0 < l ∧
      ∃ A : Matrix I I (K (disc (cubes x))), IsLift (cubes x) S l A) ↔
      ∀ i j, IsNorm (disc (cubes x)) (x i j / x 0 0) := by
  rw [exists_multiplier_iff _ S rows cols (fun i j => pow_pos (pos i j) _)]
  simp only [cubes,← div_pow,norm_cube_iff (div_ne_zero (pos _ _).ne' (pos _ _).ne')]

/-- The pivot rectangle supplies the class identity even when the
individual cell norms fail. -/
theorem pivot_class (m : Table) (S : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (nz : ∀ i j, m i j ≠ 0) (i j : I) :
    IsNorm (disc m) (m i j / ((m i 0 / m 0 0) * m 0 j)) := by
  have h : IsNorm (disc m) (m 0 0 * m i 0 * m 0 j * m i j) :=
    ⟨canonical m i j,canonical_norm m S rows cols i j⟩
  convert norm_ratio h (norm_square _ (m i 0 * m 0 j)) using 1
  field_simp [nz]

theorem hermitian_lift (m : Table) (S : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (nz : ∀ i j, m i j ≠ 0) :
    ∃ B : Matrix I I (K (disc m)),
      (∀ i j, (B i j).norm = m i j / ((m i 0 / m 0 0) * m 0 j)) ∧
      B * diagonal (fun j => qcast _ (m 0 j)) * Bᴴ =
        diagonal (fun i => qcast _ (S * m 0 0 / m i 0)) := by
  let r (i : I) := qcast (disc m) ((m i 0)⁻¹)
  let c (j : I) := qcast (disc m) ((m 0 j)⁻¹)
  let B : Matrix I I (K (disc m)) := fun i j => r i * canonical m i j * c j
  refine ⟨B,?_,?_⟩
  · intro i j
    simp only [B,r,c,map_mul,QuadraticAlgebra.norm_algebraMap,canonical_norm m S rows cols]
    field_simp [nz]
  · rw [← gram_matrix]
    apply Matrix.ext
    intro i k
    have nr (i : I) : r i * star (r i) = qcast _ (((m i 0)⁻¹)^2) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      exact congrArg (qcast _) (QuadraticAlgebra.norm_algebraMap _)
    have wc (j : I) : qcast _ (m 0 j) * (c j * star (c j)) = qcast _ ((m 0 j)⁻¹) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      simp only [c, QuadraticAlgebra.norm_algebraMap,← map_mul]
      congr 1
      field_simp [nz]
    change gram (fun j => qcast _ (m 0 j)) (fun i j => r i * canonical m i j * c j) i k = _
    rw [gram_scale]
    simp only [wc,canonical_gram m S rows cols nz]
    by_cases e : i=k
    · subst k
      simp only [Matrix.diagonal_apply_eq,nr,← map_mul]
      congr 1
      field_simp [nz]
    · simp [e]

theorem squareclass_iff (J J₀ : ℚ) :
    (∃ z : K J₀, star z = -z ∧ z*z = qcast J₀ (-J)) ↔
      ∃ q : ℚ, J = q^2 * J₀ := by
  constructor
  · rintro ⟨⟨a,b⟩,hs,hq⟩
    have a0 := congrArg QuadraticAlgebra.re hs
    have e : a = 0 := by simp at a0; linarith
    have x := congrArg QuadraticAlgebra.re hq
    exact ⟨b,by simp [e] at x; linear_combination -x⟩
  · rintro ⟨q,rfl⟩
    refine ⟨⟨0,q⟩,by ext <;> simp,?_⟩
    apply QuadraticAlgebra.ext
    · change (0:ℚ)*0 + (-J₀)*q*q = -(q^2*J₀)
      ring
    · change (0:ℚ)*q + q*0 + 0*q*q = 0
      ring

theorem scale_disc (m : Table) (c : ℚ) :
    disc (fun i j => c*m i j) = c^4 * disc m := by
  unfold disc heron pairProduct
  ring

theorem mordell_scale {J X Y u : ℚ} (h : Y^2 = X^3-16*J) :
    (u^3*Y)^2 = (u^2*X)^3-16*(u^6*J) := by
  linear_combination u^6 * h

section Complex

private noncomputable def toComplex (J : ℚ) (h : 0 ≤ J) : K J →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨⟨0, Real.sqrt (J:ℝ)⟩, by
    apply Complex.ext
    · have eq := Real.sq_sqrt (show (0:ℝ) ≤ J by exact_mod_cast h)
      simp [Algebra.smul_def,Complex.mul_re]
      nlinarith only [eq]
    · simp [Algebra.smul_def,Complex.mul_im]⟩

private theorem toComplex_star (J : ℚ) (h : 0 ≤ J) (z : K J) :
    toComplex J h (star z) = star (toComplex J h z) := by
  apply Complex.ext <;>
    simp [toComplex,QuadraticAlgebra.lift,Algebra.smul_def,Complex.mul_re,Complex.mul_im]

private theorem complex_factor (q : ℚ) (h : 0 ≤ q) :
    ∃ z : ℂ, z * star z = algebraMap ℚ ℂ q := by
  refine ⟨(Real.sqrt (q:ℝ) : ℂ),?_⟩
  apply Complex.ext
  · have eq := Real.sq_sqrt (show (0:ℝ) ≤ q by exact_mod_cast h)
    simp [Complex.mul_re]
    nlinarith only [eq]
  · simp [Complex.mul_im]

theorem complex_lift (m : Table) (S l : ℚ)
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (pos : ∀ i j, 0 < m i j) (lp : 0 < l) (h : 0 ≤ disc m) :
    ∃ A : Matrix I I ℂ, IsLift m S l A := by
  choose r hr using fun i => complex_factor (m 0 0*m i 0)⁻¹
    (inv_nonneg.mpr (mul_pos (pos 0 0) (pos i 0)).le)
  choose c hc using fun j => complex_factor (l*(m 0 j)⁻¹)
    (mul_pos lp (inv_pos.mpr (pos 0 j))).le
  exact ⟨_,lift_from_factors m S l rows cols (fun i j => (pos i j).ne')
    (toComplex _ h) (toComplex_star _ h) r c hr hc⟩

theorem complex_lift_disc_nonneg (m : Table) (S : ℚ)
    (A : Matrix I I ℂ) (h : IsLift m S 1 A) : 0 ≤ disc m := by
  let z (j : I) := A 0 j * star (A 1 j)
  have eq := congrFun (congrFun h.2 0) 1
  have tri : z 2 = -(z 0+z 1) := by
    change (A*Aᴴ) 0 1 = _ at eq
    rw [Matrix.mul_apply, Fin.sum_univ_three] at eq
    simp only [Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ (by decide : (0:I)≠1)] at eq
    exact eq_neg_of_add_eq_zero_right eq
  have n (i j : I) : Complex.normSq (A i j) = (m i j : ℝ) := by
    have e := h.1 i j
    change A i j * (starRingEnd ℂ) (A i j) = _ at e
    rw [Complex.mul_conj] at e
    simpa using congrArg Complex.re e
  have p (j : I) : Complex.normSq (z j) = (pairProduct m 0 j : ℝ) := by
    simp [z,Complex.normSq_mul,Complex.normSq_conj,n,pairProduct,first,second]
  have re : (pairProduct m 0 0 : ℝ) + pairProduct m 0 1 - pairProduct m 0 2 =
      -2 * (z 0 * (starRingEnd ℂ) (z 1)).re := by
    have e := p 2
    rw [tri,Complex.normSq_neg,Complex.normSq_add,p,p] at e
    linarith only [e]
  have im : Complex.normSq (z 0 * (starRingEnd ℂ) (z 1)) =
      (pairProduct m 0 0 : ℝ) * pairProduct m 0 1 := by
    rw [Complex.normSq_mul,Complex.normSq_conj,p,p]
  have nn : (0:ℝ) ≤ (disc m : ℝ) := by
    unfold disc heron
    push_cast
    rw [re]
    rw [Complex.normSq_apply] at im
    nlinarith only [im,sq_nonneg (z 0 * (starRingEnd ℂ) (z 1)).im]
  exact_mod_cast nn

end Complex

theorem complex_lift_iff (m : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (pos : ∀ i j, 0 < m i j) :
    (∃ A : Matrix I I ℂ, IsLift m S 1 A) ↔ 0 ≤ disc m := by
  constructor
  · rintro ⟨A,h⟩
    exact complex_lift_disc_nonneg m S A h
  · exact complex_lift m S 1 rows cols pos zero_lt_one

open WholeSquareUnitaryFiveControl in
/-- The checked local cube model admits no rational standard Hermitian lift,
even after a positive common rational rescaling. -/
theorem local_model_obstructs_standard_lift :
    ¬ ∃ l : ℚ, 0 < l ∧
      ∃ A : Matrix I I (K (disc table)), IsLift table 755 l A := by
  intro h
  obtain ⟨l,hl,A,hA⟩ := h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply no_table_scalar (l:ℚ_[5]) (by exact_mod_cast hl.ne')
  intro i j
  have n : IsNorm (disc table) (l*table i j) := by
    refine ⟨A i j,?_⟩
    exact congrArg QuadraticAlgebra.re
      ((QuadraticAlgebra.algebraMap_norm_eq_mul_star (A i j)).trans (hA.1 i j))
  obtain ⟨u,v,e⟩ := (isNorm_iff _ _).mp n
  rw [disc_certificate.1] at e
  refine ⟨(u:ℚ_[5]),(v:ℚ_[5]),?_⟩
  unfold normForm
  unfold table at e
  exact_mod_cast e

#print axioms canonical_norm
#print axioms canonical_gram
#print axioms norm_cube_iff
#print axioms scaled_lift_iff
#print axioms exists_multiplier_iff
#print axioms determinant_norm
#print axioms multiplier_sum_norm
#print axioms normalized_lift_iff
#print axioms cube_lift_iff
#print axioms cube_multiplier_iff
#print axioms pivot_class
#print axioms hermitian_lift
#print axioms squareclass_iff
#print axioms scale_disc
#print axioms mordell_scale
#print axioms complex_lift_iff
#print axioms local_model_obstructs_standard_lift

end OMA.SemiMagicCubes.WholeSquareUnitaryDescent
