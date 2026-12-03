import WholeSquareTieEllipticPairDirection
import WholeSquarePlaneFiniteSieve

/-! Division by two and the dyadic approximation of the orthogonal projection. -/
namespace OMA.SemiMagicCubes.WholeSquareTieEllipticPairDyadic

noncomputable section

open WeierstrassCurve Polynomial Filter Topology
open WholeSquareTieEllipticPairDirection
open WholeSquareTieEllipticPairEffective (Indices surfaceIndices indexBox)
open WholeSquareTieEllipticPairEffectiveReview
  (naturalHeight natural_base ambient_quadric_cutoff signed_indices)
open WholeSquareSixShiftArithmetic (B)

local notation "K" => AlgebraicClosure ℚ
local instance : DecidableEq K := Classical.decEq _

private theorem a1 : Ebar.a₁ = 0 := by
  change algebraMap ℚ K 0 = 0
  simp

private theorem a2 : Ebar.a₂ = 0 := by
  change algebraMap ℚ K 0 = 0
  simp

private theorem a3 : Ebar.a₃ = 0 := by
  change algebraMap ℚ K 0 = 0
  simp

private theorem a4 : Ebar.a₄ = 0 := by
  change algebraMap ℚ K 0 = 0
  simp

private theorem a6 : Ebar.a₆ = 9 := by
  change algebraMap ℚ K (9:ℚ) = 9
  norm_num

private theorem equation {x y : K} : Ebar.Equation x y ↔ y^2 = x^3+9 := by
  rw [Affine.equation_iff]
  simp

private theorem nonsingular {x y : K} (h : y^2 = x^3+9) : Ebar.Nonsingular x y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp (equation.mpr h)
  norm_num [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,a1,a2,a3,a4,a6]

private theorem opposite (x y : K) : Ebar.negY x y = -y := by
  simp [Affine.negY]

/-- Every finite target abscissa has a preimage under the duplication formula,
and a root of the quartic is never a pole of that formula. -/
theorem doubling_abscissa (u : K) : ∃ x : K, x^3+9 ≠ 0 ∧
    x^4-72*x = u*(4*(x^3+9)) := by
  let f : K[X] := X^4 - C (4*u)*X^3 - C 72*X - C (36*u)
  have coeff : f.coeff 4 = 1 := by
    simp only [f,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_X,Polynomial.coeff_C]
    norm_num
  have deg : f.degree ≠ 0 := by
    have hc : f.coeff 4 ≠ 0 := by rw [coeff]; exact one_ne_zero
    have le : (4 : WithBot ℕ) ≤ f.degree := Polynomial.le_degree_of_ne_zero hc
    intro zero
    rw [zero] at le
    norm_num at le
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f deg
  have root : x^4 - 4*u*x^3 - 72*x - 36*u = 0 := by
    simpa [f,Polynomial.IsRoot,mul_assoc] using hx
  have residual : x^4-72*x = u*(4*(x^3+9)) := by linear_combination root
  refine ⟨x,?_ ,residual⟩
  intro pole
  have zero : 81*x = 0 := by linear_combination -residual + (x-4*u)*pole
  have x0 := (mul_eq_zero.mp zero).resolve_left (by norm_num)
  rw [x0] at pole
  norm_num at pole

/-- Surjectivity of doubling on the concrete curve over the algebraic closure. -/
theorem two_surjective : Function.Surjective (fun t : Ebar.Point => (2:ℤ) • t) := by
  rintro (_|⟨u,b,hb⟩)
  · exact ⟨0,zsmul_zero _⟩
  obtain ⟨x,xd,hx⟩ := doubling_abscissa u
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+9) (by decide : 0 < (2:ℕ))
  have yn : y ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : (2:ℕ) ≠ 0)] at hy
    exact xd hy.symm
  have same : y ≠ Ebar.negY x y := by
    rw [opposite]
    intro e
    exact yn (by linear_combination (1/2:K)*e)
  have valid : ¬ (x=x ∧ y=Ebar.negY x y) := fun h => same h.2
  have slope : Ebar.slope x x y y = 3*x^2/(2*y) := by
    rw [Affine.slope_of_Y_ne rfl same]
    simp only [opposite,a1,a2,a4,zero_mul,mul_zero,add_zero]
    ring
  have xpos : Ebar.addX x x (Ebar.slope x x y y) = u := by
    rw [Affine.addX,slope,a1,a2,zero_mul,add_zero,sub_zero]
    have den : (4:K)*y^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ yn)
    have form : (3*x^2/(2*y))^2-2*x = (x^4-72*x)/(4*y^2) := by
      simp only [div_pow,mul_pow,show (2:K)^2=4 by norm_num]
      apply (eq_div_iff den).mpr
      rw [sub_mul,div_mul_cancel₀ _ den]
      linear_combination -8*x*hy
    rw [show (3*x^2/(2*y))^2-x-x = (3*x^2/(2*y))^2-2*x by ring,form,hy]
    exact (div_eq_iff (mul_ne_zero (by norm_num) xd)).mpr hx
  let P : Ebar.Point := .some x y (nonsingular hy)
  let z := Ebar.addY x x y (Ebar.slope x x y y)
  have hz : Ebar.Nonsingular u z := by
    have h := Affine.nonsingular_add (nonsingular hy) (nonsingular hy) valid
    rwa [xpos] at h
  have twice : (2:ℤ) • P = .some u z hz := by
    change (2:ℕ) • P = _
    rw [two_nsmul]
    unfold P
    rw [Affine.Point.add_some valid, Affine.Point.some.injEq]
    exact ⟨xpos,rfl⟩
  have vz := equation.mp hz.1
  have vb := equation.mp hb.1
  have sign : (z-b)*(z+b) = 0 := by linear_combination vz-vb
  rcases mul_eq_zero.mp sign with pos | neg
  · have eq : z=b := sub_eq_zero.mp pos
    refine ⟨P,twice.trans ?_⟩
    rw [Affine.Point.some.injEq]
    exact ⟨rfl,eq⟩
  · have eq : -z=b := by linear_combination -neg
    refine ⟨-P,?_⟩
    change (2:ℤ) • (-P) = .some u b hb
    rw [zsmul_neg,twice,Affine.Point.neg_some,Affine.Point.some.injEq]
    exact ⟨rfl,by rw [opposite,eq]⟩

theorem two_power_surjective (k : ℕ) :
    Function.Surjective (fun t : Ebar.Point => ((2:ℤ)^k) • t) := by
  induction k with
  | zero =>
    intro T
    exact ⟨T,by simp⟩
  | succ k ih =>
    intro T
    obtain ⟨S,hS⟩ := two_surjective T
    obtain ⟨U,hU⟩ := ih S
    refine ⟨U,?_⟩
    change ((2:ℤ)^(k+1)) • U = T
    change (2:ℤ) • S = T at hS
    change ((2:ℤ)^k) • U = S at hU
    rw [pow_succ',mul_zsmul,hU,hS]

/-- A point realizing any dyadic scalar in the height calculation, using
only a division point of the fixed base. -/
theorem dyadic_translate_height (height : Ebar.Point → ℝ)
    (height_smul : ∀ (k : ℤ) P, height (k • P) = (k:ℝ)^2 * height P)
    (a v : Fin 3 → ℤ) (k : ℕ) (m : ℤ) :
    ∃ P ∈ translatedPoints a v,
      ∑ i, height (P i) =
        normSq (fun i => realVector a i - ((m:ℝ)/(2:ℝ)^k) * realVector v i) *
          height liftedBase := by
  let N := (2:ℤ)^k
  obtain ⟨U,hU⟩ := two_power_surjective k liftedBase
  change N • U = liftedBase at hU
  let t := (-m) • U
  have t_eq : N • t = (-m) • liftedBase := by
    change N • ((-m) • U) = _
    rw [← mul_zsmul, mul_comm N (-m), mul_zsmul, hU]
  have n_real : (N:ℝ) = (2:ℝ)^k := by simp [N]
  have n_ne : (N:ℝ) ≠ 0 := by rw [n_real]; positivity
  have coord (i : Fin 3) :
      height (a i • liftedBase + v i • t) =
        (realVector a i - ((m:ℝ)/(2:ℝ)^k) * realVector v i)^2 *
          height liftedBase := by
    have group :
        N • (a i • liftedBase + v i • t) = (N * a i - v i * m) • liftedBase := by
      calc
        _ = (N * a i) • liftedBase + v i • (N • t) := by
          simp only [zsmul_add, ← mul_zsmul]
          rw [mul_comm N (v i)]
        _ = _ := by rw [t_eq, ← mul_zsmul, ← add_zsmul, mul_neg, sub_eq_add_neg]
    have heights := congrArg height group
    rw [height_smul, height_smul] at heights
    have expr :
        ((N * a i - v i * m : ℤ):ℝ) =
          (N:ℝ) * (realVector a i - ((m:ℝ)/(N:ℝ)) * realVector v i) := by
      dsimp only [realVector]
      push_cast
      field_simp [n_ne]
    rw [expr, mul_pow, mul_assoc] at heights
    rw [← n_real]
    exact mul_left_cancel₀ (pow_ne_zero 2 n_ne) heights
  refine ⟨translatedPoint a v t,⟨t,rfl⟩,?_⟩
  rw [normSq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [translatedPoint,lift_orbit] using coord i

private def roundedScalar (s : ℝ) (k : ℕ) : ℝ := ((⌊(2:ℝ)^k*s⌋ : ℤ):ℝ)/(2:ℝ)^k

theorem roundedScalar_limit (s : ℝ) :
    Tendsto (roundedScalar s) atTop (𝓝 s) := by
  have err (k : ℕ) : |roundedScalar s k - s| ≤ (1/2:ℝ)^k := by
    let N := (2:ℝ)^k
    have n : 0 < N := by dsimp [N]; positivity
    let m : ℤ := ⌊N*s⌋
    have low : (m:ℝ) ≤ N*s := Int.floor_le _
    have high : N*s < (m:ℝ)+1 := Int.lt_floor_add_one _
    have a : (m:ℝ)/N ≤ s := (div_le_iff₀ n).mpr (by simpa only [mul_comm s N] using low)
    have b : s < ((m:ℝ)+1)/N := (lt_div_iff₀ n).mpr (by simpa only [mul_comm s N] using high)
    change |(m:ℝ)/N-s| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr a), div_pow, one_pow]
    change -((m:ℝ)/N-s) ≤ 1/N
    rw [add_div] at b
    linarith only [b]
  have limit := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp limit ε pos
  refine ⟨M,fun k hk => ?_⟩
  have e := hM k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at e
  rw [Real.dist_eq]
  exact (err k).trans_lt e

/-- An upper bound for the essential minimum passes to the exact orthogonal
height even when the orthogonal point itself has not been constructed. -/
theorem projected_minimum (height : Ebar.Point → ℝ)
    (height_smul : ∀ (k : ℤ) P, height (k • P) = (k:ℝ)^2 * height P)
    (a v : Fin 3 → ℤ) {minimum : ℝ}
    (upper : ∀ P ∈ translatedPoints a v, minimum ≤ 3 * (∑ i, height (P i)) + 30) :
    minimum ≤ 3 * (perpendicularSq (realVector a) (realVector v) * height liftedBase) + 30 := by
  let s := dot (realVector a) (realVector v) / normSq (realVector v)
  let f (z : ℝ) := 3 * (normSq (fun i => realVector a i - z * realVector v i) *
    height liftedBase) + 30
  have continuous_f : Continuous f := by unfold f normSq; fun_prop
  have tends : Tendsto (fun k : ℕ => f (roundedScalar s k)) atTop (𝓝 (f s)) :=
    continuous_f.continuousAt.tendsto.comp (roundedScalar_limit s)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds tends
  intro k
  obtain ⟨P,mem,eq⟩ := dyadic_translate_height height height_smul a v k ⌊(2:ℝ)^k*s⌋
  have h := upper P mem
  rw [eq] at h
  exact h

/-- The projective inputs for the distinguished orbit point and its translated
images. The multiplication maps enter through the proven dyadic estimate. -/
structure Geometry (a : Indices) where
  height : Ebar.Point → ℝ
  base : height liftedBase = naturalHeight B
  height_smul : ∀ (k : ℤ) P, height (k • P) = (k:ℝ)^2 * height P
  degree : (Fin 3 → ℤ) → ℝ
  translatedHeight : (Fin 3 → ℤ) → ℝ
  translatedMinimum : (Fin 3 → ℤ) → ℝ
  pointHeight : ℝ
  quadricHeight : ℝ
  image_degree : ∀ v, v ≠ 0 → 0 ≤ degree v ∧ degree v ≤ pullbackDegree v
  torsion_translate_minimum : ∀ v, v ≠ 0 → ∀ P ∈ translatedPoints (indicesVector a) v,
    translatedMinimum v ≤ 3 * (∑ i, height (P i)) + 30
  zhang_curve : ∀ v, v ≠ 0 → translatedHeight v ≤ 2 * degree v * translatedMinimum v
  quadric_budget : quadricHeight ≤ 700
  point_comparison : 3 * (∑ i, naturalHeight (indicesVector a i • B)) ≤ pointHeight + 15
  isolated_quadric_bezout : ∀ v, v ≠ 0 →
    pointHeight ≤ 2 * translatedHeight v + degree v * quadricHeight + 28 * degree v

theorem surface_index_box (a : Indices) (surface : surfaceIndices a) (G : Geometry a) :
    a ∈ indexBox 19100 := by
  have nonzero : indicesVector a ≠ 0 := by
    intro zero
    have first := congrFun zero (0:Fin 3)
    change a.1 = 0 at first
    have mod_three : a.1 % 3 = 1 := surface.1.1
    omega
  obtain ⟨v,hv,cap,residual⟩ := weighted_direction (indicesVector a) nonzero
  obtain ⟨degree_nonneg,degree_bound⟩ := G.image_degree v hv
  let R := perpendicularSq (realVector (indicesVector a)) (realVector v) * naturalHeight B
  have R_nonneg : 0 ≤ R := by
    have S_nonneg : 0 ≤ perpendicularSq (realVector (indicesVector a)) (realVector v) := by
      unfold perpendicularSq normSq
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact mul_nonneg S_nonneg (by linarith only [natural_base])
  have weighted : G.degree v * R ≤ 18 * orbitHeight a / 10^2 := by
    calc
      _ ≤ pullbackDegree v * R := mul_le_mul_of_nonneg_right degree_bound R_nonneg
      _ = (pullbackDegree v * perpendicularSq (realVector (indicesVector a))
          (realVector v)) * naturalHeight B := by rw [mul_assoc]
      _ ≤ (18 * normSq (realVector (indicesVector a)) / 10^2) * naturalHeight B :=
        mul_le_mul_of_nonneg_right residual (by linarith only [natural_base])
      _ = _ := by unfold orbitHeight; ring
  have line : G.translatedHeight v ≤ 6 * G.degree v * R + 60 * G.degree v := by
    have min := projected_minimum G.height G.height_smul (indicesVector a) v
      (G.torsion_translate_minimum v hv)
    rw [G.base] at min
    calc
      _ ≤ 2 * G.degree v * G.translatedMinimum v := G.zhang_curve v hv
      _ ≤ 2 * G.degree v * (3 * R + 30) := mul_le_mul_of_nonneg_left min (by positivity)
      _ = _ := by ring
  have point := G.point_comparison
  rw [rational_orbit_height] at point
  have absorption := ambient_quadric_cutoff degree_nonneg (degree_bound.trans cap)
    weighted line G.quadric_budget point (G.isolated_quadric_bezout v hv)
  have expansion : orbitHeight a =
      ((a.1:ℝ)^2+(a.2.1:ℝ)^2+(a.2.2:ℝ)^2)*naturalHeight B := by
    simp [orbitHeight, normSq, realVector, indicesVector, Fin.sum_univ_three]
  obtain ⟨x,y,z⟩ := signed_indices expansion absorption
  exact ⟨abs_le.mp x,abs_le.mp y,abs_le.mp z⟩

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSixShiftGlobal (Plane)
open WholeSquareSixShiftShared (cells)

theorem no_plane_of_geometry
    (geometry : ∀ a : Indices, surfaceIndices a → WholeSquarePlaneSieveBridge.eligible a →
      Geometry a)
    {g : Grid ℤ} (hg : g ∈ candidates) : ¬ Plane (cells hg) := by
  apply WholeSquarePlaneFiniteSieve.no_plane_of_arm_bound _ hg
  intro a hs eligible
  have box := surface_index_box a hs (geometry a hs eligible)
  exact ⟨abs_le.mpr box.1,abs_le.mpr box.2.1⟩

#print axioms doubling_abscissa
#print axioms two_surjective
#print axioms two_power_surjective
#print axioms dyadic_translate_height
#print axioms roundedScalar_limit
#print axioms projected_minimum
#print axioms surface_index_box
#print axioms no_plane_of_geometry

end

end OMA.SemiMagicCubes.WholeSquareTieEllipticPairDyadic
