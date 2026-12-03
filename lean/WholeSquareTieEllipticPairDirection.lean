import WholeSquareTieEllipticPairEffectiveReview

/-! The integer direction and its weighted orthogonal residual for the
ambient-quadric proof. -/
namespace OMA.SemiMagicCubes.WholeSquareTieEllipticPairDirection

open WholeSquareTieEllipticPairEffective (Indices classThreeIndices surfaceIndices indexBox)
open WholeSquareTieEllipticPairEffectiveReview (naturalHeight natural_base natural_scale
  ambient_quadric_cutoff signed_indices)
open WholeSquareSixShiftArithmetic (E B)

private theorem bucket_nonneg {A : ℤ} (hA : 0 < A) (z : ℤ) :
    0 ≤ 10 * (z % A) / A :=
  Int.ediv_nonneg (by have := Int.emod_nonneg z hA.ne'; omega) hA.le

private def bucket (A : ℤ) (hA : 0 < A) (z : ℤ) : Fin 10 :=
  ⟨(10 * (z % A) / A).toNat, by
    have h := (Int.ediv_lt_iff_lt_mul hA).mpr
      (show 10 * (z % A) < 10 * A by have := Int.emod_lt_of_pos z hA; omega)
    omega⟩

private theorem bucket_val {A : ℤ} (hA : 0 < A) (z : ℤ) :
    ((bucket A hA z).val : ℤ) = 10 * (z % A) / A :=
  Int.toNat_of_nonneg (bucket_nonneg hA z)

private theorem same_bucket {A i j x : ℤ} (hA : 0 < A)
    (h : bucket A hA (j * x) = bucket A hA (i * x)) :
    10 * |(j - i) * x - A * ((j * x) / A - (i * x) / A)| < A := by
  have quotient : 10 * ((j*x) % A) / A = 10 * ((i*x) % A) / A := by
    simpa only [bucket_val hA] using congrArg (fun b : Fin 10 => (b.val : ℤ)) h
  have ej := Int.emod_def (j*x) A
  have ei := Int.emod_def (i*x) A
  have diff : (j-i)*x-A*((j*x)/A-(i*x)/A) = (j*x)%A-(i*x)%A := by
    linear_combination ei - ej
  have bj := Int.emod_def (10 * ((j*x)%A)) A
  have bi := Int.emod_def (10 * ((i*x)%A)) A
  rw [quotient] at bj
  have scaled :
      10 * ((j*x)%A-(i*x)%A) = (10*((j*x)%A))%A-(10*((i*x)%A))%A := by
    linear_combination bi - bj
  rw [diff, ← show |(10:ℤ)|=10 by decide, ← abs_mul, scaled, abs_lt]
  have aj := Int.emod_nonneg (10*((j*x)%A)) hA.ne'
  have ai := Int.emod_nonneg (10*((i*x)%A)) hA.ne'
  have hj := Int.emod_lt_of_pos (10*((j*x)%A)) hA
  have hi := Int.emod_lt_of_pos (10*((i*x)%A)) hA
  omega

/-- Two ratios with a positive common denominator. The residues are Euclidean
even when the numerators are negative or share a factor with the denominator. -/
theorem dirichlet_two {A : ℤ} (hA : 0 < A) (x y : ℤ) :
    ∃ q s t : ℤ, 0 < q ∧ q ≤ 100 ∧
      10 * |q*x - A*s| < A ∧ 10 * |q*y - A*t| < A := by
  let box (i : Fin 101) : Fin 10 × Fin 10 :=
    (bucket A hA ((i.val : ℤ)*x), bucket A hA ((i.val : ℤ)*y))
  have noinj : ¬ Function.Injective box := by
    intro inj
    have c := Fintype.card_le_of_injective box inj
    norm_num [Fintype.card_prod] at c
  obtain ⟨i,j,e,ne⟩ : ∃ i j, ∃ _ : box i = box j, i ≠ j := by
    simpa only [Function.Injective, not_forall, Classical.not_imp] using noinj
  have of_order {i j : Fin 101} (lt : i < j) (same : box j = box i) :
      ∃ q s t : ℤ, 0 < q ∧ q ≤ 100 ∧
        10 * |q*x-A*s| < A ∧ 10 * |q*y-A*t| < A := by
    change i.val < j.val at lt
    refine ⟨(j.val : ℤ)-(i.val : ℤ), ((j.val : ℤ)*x)/A-((i.val : ℤ)*x)/A,
      ((j.val : ℤ)*y)/A-((i.val : ℤ)*y)/A, by omega, by omega, ?_, ?_⟩
    · exact same_bucket hA (congrArg Prod.fst same)
    · exact same_bucket hA (congrArg Prod.snd same)
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact of_order lt e.symm
  · exact of_order lt e

private theorem dirichlet_signed {A : ℤ} (hA : A ≠ 0) (x y : ℤ) :
    ∃ q s t : ℤ, 0 < q ∧ q ≤ 100 ∧
      10 * |q*x-A*s| < |A| ∧ 10 * |q*y-A*t| < |A| := by
  rcases lt_or_gt_of_ne hA with neg | pos
  · obtain ⟨q,s,t,hq,hqu,hx,hy⟩ := dirichlet_two (neg_pos.mpr neg) x y
    refine ⟨q,-s,-t,hq,hqu,?_,?_⟩
    · simpa only [abs_of_neg neg, mul_neg, neg_mul] using hx
    · simpa only [abs_of_neg neg, mul_neg, neg_mul] using hy
  · simpa only [abs_of_pos pos] using dirichlet_two pos x y

private theorem component_le {A x q v : ℤ} (hq : 0 < q)
    (hx : |x| ≤ |A|) (h : 10 * |q*x - A*v| < |A|) : |v| ≤ q := by
  have err : |q*x-A*v| < |A| := by
    have := abs_nonneg (q*x-A*v)
    omega
  have tri := abs_add_le (q*x) (-(q*x-A*v))
  rw [show q*x + -(q*x-A*v) = A*v by ring, abs_neg, abs_mul, abs_mul,
    abs_of_pos hq] at tri
  have bound : |A| * |v| < |A| * (q+1) := by
    have m := mul_le_mul_of_nonneg_left hx hq.le
    linarith only [tri,err,m]
  by_contra! hbad
  have t := mul_nonneg (abs_nonneg A) (show 0 ≤ |v|-(q+1) by omega)
  linarith only [bound,t]

/-- A nonzero integer direction with a positive pivot, and an error bound
that retains the sign of the original pivot. -/
theorem integer_direction (a : Fin 3 → ℤ) (ha : a ≠ 0) :
    ∃ (k : Fin 3) (q : ℤ) (v : Fin 3 → ℤ), 0 < q ∧ q ≤ 100 ∧
      a k ≠ 0 ∧ v k = q ∧ (∀ i, |v i| ≤ q) ∧
        (∀ i, 10 * |q*a i - a k*v i| < |a k|) := by
  obtain ⟨k, _, maxk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => |a i|) Finset.univ_nonempty
  have maxa (i : Fin 3) : |a i| ≤ |a k| := maxk i (Finset.mem_univ _)
  have hk : a k ≠ 0 := by
    intro e
    apply ha
    funext i
    have m := maxa i
    rw [e, abs_zero, abs_nonpos_iff] at m
    exact m
  obtain ⟨q,s,t,hq,hqu,hs,ht⟩ :=
    dirichlet_signed hk (a (k.succAbove 0)) (a (k.succAbove 1))
  let v : Fin 3 → ℤ := k.insertNth q ![s,t]
  have vk : v k = q := by simp [v]
  have v0 : v (k.succAbove 0) = s := by simp [v]
  have v1 : v (k.succAbove 1) = t := by simp [v]
  have errors (i : Fin 3) : 10 * |q*a i-a k*v i| < |a k| := by
    refine Fin.succAboveCases k ?_ (fun j => ?_) i
    · rw [vk, mul_comm q, sub_self, abs_zero, mul_zero]
      exact abs_pos.mpr hk
    · fin_cases j
      · change 10 * |q*a (k.succAbove 0)-a k*v (k.succAbove 0)| < _
        rwa [v0]
      · change 10 * |q*a (k.succAbove 1)-a k*v (k.succAbove 1)| < _
        rwa [v1]
  exact ⟨k,q,v,hq,hqu,hk,vk,
    fun i => component_le hq (maxa i) (errors i), errors⟩

def realVector (v : Fin 3 → ℤ) (i : Fin 3) : ℝ := v i

def normSq (a : Fin 3 → ℝ) : ℝ := ∑ i, (a i)^2

def dot (a v : Fin 3 → ℝ) : ℝ := ∑ i, a i * v i

noncomputable def perpendicularSq (a v : Fin 3 → ℝ) : ℝ :=
  normSq (fun i => a i - (dot a v / normSq v) * v i)

private theorem perpendicular_nonneg (a v : Fin 3 → ℝ) : 0 ≤ perpendicularSq a v := by
  unfold perpendicularSq normSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem component_sq_le (a : Fin 3 → ℝ) (i : Fin 3) :
    (a i)^2 ≤ normSq a :=
  Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)

private theorem norm_pos {v : Fin 3 → ℤ} (h : v ≠ 0) : 0 < normSq (realVector v) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hzero
    exact h (funext hzero)
  exact (sq_pos_of_ne_zero (show realVector v i ≠ 0 by
    change (v i:ℝ) ≠ 0
    exact_mod_cast hi)).trans_le
    (component_sq_le (realVector v) i)

theorem projection_minimal (a v : Fin 3 → ℝ) (hv : 0 < normSq v) (s : ℝ) :
    perpendicularSq a v ≤ normSq (fun i => a i - s * v i) := by
  let t := dot a v / normSq v
  have ht : t * normSq v = dot a v := div_mul_cancel₀ _ hv.ne'
  change normSq (fun i => a i - t * v i) ≤ _
  have identity :
      normSq (fun i => a i - s * v i) -
        normSq (fun i => a i - t * v i) = (s-t)^2 * normSq v := by
    simp only [normSq, dot, Fin.sum_univ_three] at ht ⊢
    linear_combination 2*(s-t)*ht
  linarith only [identity, mul_nonneg (sq_nonneg (s-t)) hv.le]

/-- Pullback degree along a direction, before dividing by its isogeny degree. -/
def pullbackDegree (v : Fin 3 → ℤ) : ℝ := 3 * normSq (realVector v)

/-- One integral direction works for any nonnegative image degree below its
pullback degree. The weighted estimate keeps the factor 18/100. -/
theorem weighted_direction (a : Fin 3 → ℤ) (ha : a ≠ 0) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ pullbackDegree v ≤ 9 * 10^4 ∧
      pullbackDegree v * perpendicularSq (realVector a) (realVector v) ≤
        18 * normSq (realVector a) / 10^2 := by
  obtain ⟨k,q,v,hq,hqu,_,vk,component,errors⟩ := integer_direction a ha
  have vne : v ≠ 0 := by
    intro e
    have := congrFun e k
    change v k = 0 at this
    omega
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hqur : (q:ℝ) ≤ 100 := by exact_mod_cast hqu
  have deg : pullbackDegree v ≤ 9*(q:ℝ)^2 := by
    have c (i : Fin 3) : (realVector v i)^2 ≤ (q:ℝ)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_pos hqr]
      change |(v i : ℝ)| ≤ _
      exact_mod_cast component i
    have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => c i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at sum
    unfold pullbackDegree normSq
    linarith only [sum]
  let e (i : Fin 3) := realVector a i - ((a k:ℝ)/(q:ℝ)) * realVector v i
  have pivot : e k = 0 := by
    simp only [e, realVector, vk, div_mul_cancel₀ _ hqr.ne', sub_self]
  have coordinate (i : Fin 3) : (q:ℝ)^2*(e i)^2 ≤ (a k:ℝ)^2/100 := by
    have err : 10 * |(q:ℝ)*(a i:ℝ) - (a k:ℝ)*(v i:ℝ)| < |(a k:ℝ)| := by
      exact_mod_cast errors i
    have absle : |(q:ℝ)*(a i:ℝ) - (a k:ℝ)*(v i:ℝ)| ≤ |(a k:ℝ)|/10 := by
      linarith only [err]
    have absnonneg : (0:ℝ) ≤ |(a k:ℝ)|/10 := by positivity
    have sq := sq_le_sq.mpr (show |(q:ℝ)*(a i:ℝ) - (a k:ℝ)*(v i:ℝ)| ≤
        |(|(a k:ℝ)|/10)| by rwa [abs_of_nonneg absnonneg])
    rw [div_pow, sq_abs] at sq
    rw [← mul_pow, show (q:ℝ)*e i = (q:ℝ)*(a i:ℝ) - (a k:ℝ)*(v i:ℝ) by
      dsimp [e, realVector]
      field_simp [hqr.ne']]
    norm_num at sq
    exact sq
  have total : (q:ℝ)^2 * normSq e ≤ 2*(a k:ℝ)^2/100 := by
    rw [normSq, Fin.sum_univ_succAbove _ k, Fin.sum_univ_two, pivot]
    nlinarith only [coordinate (k.succAbove 0), coordinate (k.succAbove 1)]
  have least := projection_minimal (realVector a) (realVector v) (norm_pos vne)
    ((a k:ℝ)/(q:ℝ))
  have hc : (a k:ℝ)^2 ≤ normSq (realVector a) := component_sq_le (realVector a) k
  have qsq := pow_le_pow_left₀ hqr.le hqur 2
  refine ⟨v,vne,by linarith only [deg,qsq],?_⟩
  calc
    _ ≤ (9*(q:ℝ)^2) * perpendicularSq (realVector a) (realVector v) :=
      mul_le_mul_of_nonneg_right deg (perpendicular_nonneg _ _)
    _ ≤ (9*(q:ℝ)^2) * normSq e := mul_le_mul_of_nonneg_left least (by positivity)
    _ ≤ _ := by linarith only [total,hc]

noncomputable section AlgebraicCurve

open WeierstrassCurve

local instance : DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _

/-- The same plane cubic over the algebraic closure, with its point group. -/
abbrev Ebar := E.baseChange (AlgebraicClosure ℚ)

noncomputable def liftPoint : E.Point →+ Ebar.Point := by
  have self : E.baseChange ℚ = E := by ext <;> rfl
  exact Eq.mp (congrArg (fun W : Affine ℚ => W.Point →+ Ebar.Point) self)
    (Affine.Point.map (W' := E) (Algebra.ofId ℚ (AlgebraicClosure ℚ)))

noncomputable def liftedBase : Ebar.Point := liftPoint B

theorem lift_orbit (k : ℤ) : liftPoint (k • B) = k • liftedBase := by
  simp only [liftedBase, map_zsmul]

/-- Points on the translate of the image of the integer multiplication maps. -/
noncomputable def translatedPoint (a v : Fin 3 → ℤ) (t : Ebar.Point)
    (i : Fin 3) : Ebar.Point := liftPoint (a i • B) + v i • t

def translatedPoints (a v : Fin 3 → ℤ) : Set (Fin 3 → Ebar.Point) :=
  Set.range (translatedPoint a v)

def directionNorm (v : Fin 3 → ℤ) : ℤ := ∑ i, (v i)^2

def directionDot (a v : Fin 3 → ℤ) : ℤ := ∑ i, a i * v i

/-- The projection is a point on the desired translate. The sole group
existence input is divisibility by the positive squared norm of the
integral direction. -/
theorem projected_translate (height : Ebar.Point → ℝ)
    (height_smul : ∀ (k : ℤ) P, height (k • P) = (k:ℝ)^2 * height P)
    (a v : Fin 3 → ℤ) (hv : v ≠ 0)
    (multiplication_isogeny : ∀ k : ℤ, 0 < k →
      Function.Surjective (fun t : Ebar.Point => k • t)) :
    ∃ P ∈ translatedPoints a v,
      ∑ i, height (P i) =
        perpendicularSq (realVector a) (realVector v) * height liftedBase := by
  let N := directionNorm v
  let D := directionDot a v
  have n_real : (N:ℝ) = normSq (realVector v) := by
    simp [N, directionNorm, normSq, realVector]
  have d_real : (D:ℝ) = dot (realVector a) (realVector v) := by
    simp [D, directionDot, dot, realVector]
  have n_pos : 0 < N := by
    have h : (0:ℝ) < (N:ℝ) := by rw [n_real]; exact norm_pos hv
    exact_mod_cast h
  have n_ne : (N:ℝ) ≠ 0 := by exact_mod_cast n_pos.ne'
  obtain ⟨t,t_eq⟩ := multiplication_isogeny N n_pos ((-D) • liftedBase)
  change N • t = (-D) • liftedBase at t_eq
  have coord (i : Fin 3) :
      height (a i • liftedBase + v i • t) =
        (realVector a i - (dot (realVector a) (realVector v) /
          normSq (realVector v)) * realVector v i)^2 * height liftedBase := by
    have group :
        N • (a i • liftedBase + v i • t) = (N * a i - v i * D) • liftedBase := by
      calc
        _ = (N * a i) • liftedBase + v i • (N • t) := by
          simp only [zsmul_add, ← mul_zsmul]
          rw [mul_comm N (v i)]
        _ = _ := by rw [t_eq, ← mul_zsmul, ← add_zsmul, mul_neg, sub_eq_add_neg]
    have heights := congrArg height group
    rw [height_smul, height_smul] at heights
    have expr :
        ((N * a i - v i * D : ℤ):ℝ) =
          (N:ℝ) * (realVector a i - ((D:ℝ)/(N:ℝ)) * realVector v i) := by
      dsimp only [realVector]
      push_cast
      field_simp [n_ne] <;> ring
    rw [expr, mul_pow, mul_assoc] at heights
    rw [← d_real, ← n_real]
    exact mul_left_cancel₀ (pow_ne_zero 2 n_ne) heights
  refine ⟨translatedPoint a v t, ⟨t,rfl⟩, ?_⟩
  rw [perpendicularSq, normSq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [translatedPoint, lift_orbit] using coord i

def indicesVector (a : Indices) : Fin 3 → ℤ := ![a.1,a.2.1,a.2.2]

noncomputable def orbitHeight (a : Indices) : ℝ :=
  normSq (realVector (indicesVector a)) * naturalHeight B

theorem rational_orbit_height (a : Indices) :
    ∑ i, naturalHeight (indicesVector a i • B) = orbitHeight a := by
  simp only [natural_scale, orbitHeight, normSq, realVector, Finset.sum_mul]

/-- A class-three surface triple is bounded using the geometric inputs for
its translated elliptic curves and its ambient quadric. The degree and
residual estimates for the chosen curve are supplied by weighted_direction. -/
theorem surface_index_box (a : Indices) (surface : surfaceIndices a)
    (height : Ebar.Point → ℝ) (base : height liftedBase = naturalHeight B)
    (height_smul : ∀ (k : ℤ) P, height (k • P) = (k:ℝ)^2 * height P)
    (multiplication_isogeny : ∀ k : ℤ, 0 < k →
      Function.Surjective (fun t : Ebar.Point => k • t))
    (degree translatedHeight translatedMinimum : (Fin 3 → ℤ) → ℝ)
    (pointHeight quadricHeight : ℝ)
    (image_degree : ∀ v, v ≠ 0 → 0 ≤ degree v ∧ degree v ≤ pullbackDegree v)
    (torsion_translate_minimum : ∀ v, v ≠ 0 → ∀ P ∈ translatedPoints (indicesVector a) v,
      translatedMinimum v ≤ 3 * (∑ i, height (P i)) + 30)
    (zhang_curve : ∀ v, v ≠ 0 →
      translatedHeight v ≤ 2 * degree v * translatedMinimum v)
    (quadric_budget : quadricHeight ≤ 700)
    (point_comparison : 3 * (∑ i, naturalHeight (indicesVector a i • B)) ≤ pointHeight + 15)
    (isolated_quadric_bezout : ∀ v, v ≠ 0 →
      pointHeight ≤ 2 * translatedHeight v + degree v * quadricHeight + 28 * degree v) :
    a ∈ indexBox 19100 := by
  have nonzero : indicesVector a ≠ 0 := by
    intro zero
    have first := congrFun zero (0:Fin 3)
    change a.1 = 0 at first
    have mod_three : a.1 % 3 = 1 := surface.1.1
    omega
  obtain ⟨v,hv,cap,residual⟩ := weighted_direction (indicesVector a) nonzero
  obtain ⟨degree_nonneg,degree_bound⟩ := image_degree v hv
  obtain ⟨P,belongs,projection⟩ :=
    projected_translate height height_smul (indicesVector a) v hv multiplication_isogeny
  let R := perpendicularSq (realVector (indicesVector a)) (realVector v) * naturalHeight B
  have R_nonneg : 0 ≤ R :=
    mul_nonneg (perpendicular_nonneg _ _) (by linarith only [natural_base])
  have weighted : degree v * R ≤ 18 * orbitHeight a / 10^2 := by
    calc
      _ ≤ pullbackDegree v * R := mul_le_mul_of_nonneg_right degree_bound R_nonneg
      _ = (pullbackDegree v * perpendicularSq (realVector (indicesVector a))
          (realVector v)) * naturalHeight B := by rw [mul_assoc]
      _ ≤ (18 * normSq (realVector (indicesVector a)) / 10^2) * naturalHeight B :=
        mul_le_mul_of_nonneg_right residual (by linarith only [natural_base])
      _ = _ := by unfold orbitHeight; ring
  have line : translatedHeight v ≤ 6 * degree v * R + 60 * degree v := by
    have min := torsion_translate_minimum v hv P belongs
    rw [projection, base] at min
    calc
      _ ≤ 2 * degree v * translatedMinimum v := zhang_curve v hv
      _ ≤ 2 * degree v * (3 * R + 30) :=
        mul_le_mul_of_nonneg_left min (by positivity)
      _ = _ := by ring
  rw [rational_orbit_height] at point_comparison
  have absorption := ambient_quadric_cutoff degree_nonneg (degree_bound.trans cap)
    weighted line quadric_budget point_comparison (isolated_quadric_bezout v hv)
  have expansion : orbitHeight a =
      ((a.1:ℝ)^2+(a.2.1:ℝ)^2+(a.2.2:ℝ)^2)*naturalHeight B := by
    simp [orbitHeight, normSq, realVector, indicesVector, Fin.sum_univ_three]
  obtain ⟨x,y,z⟩ := signed_indices expansion absorption
  exact ⟨abs_le.mp x,abs_le.mp y,abs_le.mp z⟩

end AlgebraicCurve

#print axioms dirichlet_two
#print axioms integer_direction
#print axioms projection_minimal
#print axioms weighted_direction
#print axioms lift_orbit
#print axioms projected_translate
#print axioms rational_orbit_height
#print axioms surface_index_box

end OMA.SemiMagicCubes.WholeSquareTieEllipticPairDirection
