import WholeSquareUnitaryCubes

/-! Reconstruction and pole arithmetic for the original common Heron boundary. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronBoundary

open WholeSquareUnitaryCubes (Table chart disc heron cubes)

theorem heron_tangent_chart (S a b c d : ℚ) :
    disc (chart S a b c d) = -(a*d-b*c)^2 +
      S*(2*(a*d+b*c)*(a+b+c+d-S)-S*(a+b+c+d-S)^2) := by
  simp [disc,heron,WholeSquareUnitaryCubes.pairProduct,
    WholeSquareUnitaryCubes.first,WholeSquareUnitaryCubes.second,chart]
  ring

theorem at_sum_zero (a b c d : ℚ) :
    disc (chart 0 a b c d) = -(a*d-b*c)^2 := by
  rw [heron_tangent_chart]
  ring

theorem sum_zero_rank_one (a b c d : ℚ) (hj : disc (chart 0 a b c d)=0) :
    ∀ i j, a * chart 0 a b c d i j = chart 0 a b c d i 0 * chart 0 a b c d 0 j := by
  rw [at_sum_zero] at hj
  have e : a*d-b*c=0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hj)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chart] <;> nlinarith only [e]

theorem tangent_unit_identity {a b c d : ℚ} (h : a*d=b*c) :
    a*(a+b+c+d) = (a+b)*(a+c) := by
  linear_combination h

theorem quartic_quadratic_discriminant (S a b c : ℚ) :
    let L := S-a
    let M := a*c-(S-a-b)*(S-c)
    (4*a*b*c-2*L*M)^2-4*L^2*M^2 =
      16*S*a*b*c*(S-a-b)*(S-a-c) := by
  dsimp only
  ring

/-- Orthogonal completion in one coordinate, by the two-variable Lagrange identity. -/
theorem complete_square {K : Type*} [CommRing K] (x u v y p q : K)
    (r₁ : x^2+u^2+v^2=1) (r₂ : y^2+p^2+q^2=1) (dot : x*y+u*p+v*q=0) :
    x^2+y^2+(u*q-v*p)^2=1 := by
  have e₁ : u^2+v^2=1-x^2 := by linear_combination r₁
  have e₂ : p^2+q^2=1-y^2 := by linear_combination r₂
  have e₃ : u*p+v*q= -x*y := by linear_combination dot
  calc
    _ = x^2+y^2+(u^2+v^2)*(p^2+q^2)-(u*p+v*q)^2 := by ring
    _ = _ := by rw [e₁,e₂,e₃]; ring

theorem product_ratio_without_sign {K : Type*} [Field K] {x y : K}
    (hy : y ≠ 0) (sq : x^2=y^2) (cu : x^3=y^3) : x=y := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  calc
    y^2*x = x^3 := by rw [← sq]; ring
    _ = y^3 := cu
    _ = y^2*y := by ring

def rowLevel {K : Type*} [Field K] (P Q R : K) : K :=
  1+P*Q/R-(P+1)*(Q+1)/(R+1)

theorem level_factor {K : Type*} [Field K] (P Q R : K)
    (r : R≠0) (rp : R+1≠0) :
    rowLevel P Q R = (R-P)*(R-Q)/(R*(R+1)) := by
  unfold rowLevel
  field_simp
  ring

theorem two_scale_ratios {K : Type*} [Field K] (P Q R : K)
    (p : P≠0) (q : Q≠0) (r : R≠0)
    (p₁ : P+1≠0) (q₁ : Q+1≠0) (r₁ : R+1≠0)
    (pq : P≠Q) (pr : P≠R) (qr : Q≠R) :
    rowLevel P Q R / rowLevel P R Q =
      -((R-P)/(Q-P)) * (Q*(Q+1)/(R*(R+1))) ∧
    rowLevel P Q R / rowLevel Q R P =
      ((R-Q)/(Q-P)) * (P*(P+1)/(R*(R+1))) := by
  rw [level_factor P Q R r r₁, level_factor P R Q q q₁, level_factor Q R P p p₁]
  have nPQ := sub_ne_zero.mpr pq
  have nPR := sub_ne_zero.mpr pr
  have nQR := sub_ne_zero.mpr qr
  have nQP := sub_ne_zero.mpr pq.symm
  have nRP := sub_ne_zero.mpr pr.symm
  have nRQ := sub_ne_zero.mpr qr.symm
  constructor <;> field_simp <;> ring

theorem fourth_fermat {K : Type*} [Field K] {P Q R U V : K} (pq : Q-P≠0)
    (u : U^3=(R-P)/(Q-P)) (v : V^3=(R-Q)/(Q-P)) :
    U^3-V^3=1 := by
  rw [u,v,← sub_div]
  apply (div_eq_iff pq).mpr
  ring

def zeroCellChart (S U T : ℚ) : Table :=
  ![![0,S*U,S*(1-U)],![S*(1-T),S*(1-U)*T,S*U*T],
    ![S*T,S*(1-U)*(1-T),S*U*(1-T)]]

theorem zero_cell_normal_form (b c d : ℚ) (hj : disc (chart 1 0 b c d)=0) :
    chart 1 0 b c d = zeroCellChart 1 b (1-c) := by
  have h : b*d-(1-b)*(1-c-d)=0 := by
    simpa [disc,heron,WholeSquareUnitaryCubes.pairProduct,
      WholeSquareUnitaryCubes.first,WholeSquareUnitaryCubes.second,chart] using hj
  have hd : d=(1-b)*(1-c) := by linear_combination h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [chart,zeroCellChart,hd] <;> ring

theorem scaled_fermat_endpoints {x y z s u : ℚ} (hs : s≠0)
    (hx : x^3=s) (hy : y^3=s*u) (hz : z^3=s*(1-u)) :
    u=0 ∨ u=1 := by
  by_contra! h
  apply WholeSquareValueDeterminant.no_nonzero_rational_zero_sum
    (a := y) (b := z) (c := -x)
  · intro hn
    exact (mul_ne_zero hs h.1) (by simpa [hn] using hy.symm)
  · intro hn
    exact (mul_ne_zero hs (sub_ne_zero.mpr h.2.symm)) (by simpa [hn] using hz.symm)
  · apply neg_ne_zero.mpr
    intro hn
    exact hs (by simpa [hn] using hx.symm)
  · rw [hy,hz,neg_pow,hx]
    ring

/-- In the single zero-cell chart a rational root lift has both parameters at endpoints. -/
theorem rational_zero_chart_endpoints (x : Table) {S U T : ℚ} (hn : S≠0)
    (h : cubes x = zeroCellChart S U T) : (U=0 ∨ U=1) ∧ (T=0 ∨ T=1) := by
  have entry (i j : Fin 3) : x i j^3 = zeroCellChart S U T i j := congrFun (congrFun h i) j
  constructor
  · by_cases ht : T=0
    · exact scaled_fermat_endpoints hn
        (by simpa [zeroCellChart,ht] using entry 1 0)
        (by simpa [zeroCellChart,ht] using entry 2 2)
        (by simpa [zeroCellChart,ht] using entry 2 1)
    · apply scaled_fermat_endpoints (x := x 2 0) (y := x 1 2) (z := x 1 1)
        (mul_ne_zero hn ht) (by simpa [zeroCellChart] using entry 2 0)
      · simpa [zeroCellChart,mul_right_comm] using entry 1 2
      · simpa [zeroCellChart,mul_right_comm] using entry 1 1
  · by_cases hu : U=0
    · exact scaled_fermat_endpoints hn
        (by simpa [zeroCellChart,hu] using entry 0 2)
        (by simpa [zeroCellChart,hu] using entry 1 1)
        (by simpa [zeroCellChart,hu] using entry 2 1)
    · exact scaled_fermat_endpoints (mul_ne_zero hn hu)
        (by simpa [zeroCellChart] using entry 0 1)
        (by simpa [zeroCellChart] using entry 1 2)
        (by simpa [zeroCellChart] using entry 2 2)

/-- The exact homogeneous residual of the Fermat projection away from J = 0. -/
theorem fermat_residual {K : Type*} [CommRing K] (A B C : K) :
    let X := A^3+C^3-B^3
    let Y := B^3+C^3-A^3
    let J := 4*A^3*B^3-(A^3+B^3-C^3)^2
    (B*X)^3+(A*Y)^3-(2*A*B*C^2)^3 = -J*(B^3*X+A^3*Y) := by
  dsimp only
  ring

theorem fermat_residual_coefficient_nonzero {A B C : ℚ}
    (ha : A≠0) (hb : B≠0) (hc : C≠0) :
    B^3*(A^3+C^3-B^3)+A^3*(B^3+C^3-A^3) ≠ 0 := by
  let X := A^3+C^3-B^3
  let Y := B^3+C^3-A^3
  change B^3*X+A^3*Y ≠ 0
  intro hn
  have xy : X+Y=2*C^3 := by dsimp [X,Y]; ring
  have hX : X≠0 := by
    intro e
    have hY : Y=2*C^3 := by simpa [e] using xy
    rw [e,mul_zero,zero_add,hY] at hn
    exact (mul_ne_zero (pow_ne_zero _ ha)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))) hn
  have hY : Y≠0 := by
    intro e
    have hX' : X=2*C^3 := by simpa [e] using xy
    rw [e,mul_zero,add_zero,hX'] at hn
    exact (mul_ne_zero (pow_ne_zero _ hb)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))) hn
  have e : (B*X)^3+(A*Y)^3-(2*A*B*C^2)^3 =
      -(4*A^3*B^3-(A^3+B^3-C^3)^2)*(B^3*X+A^3*Y) := fermat_residual A B C
  rw [hn,mul_zero] at e
  have hnC : (2:ℚ)*A*B*C^2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) (pow_ne_zero _ hc)
  apply WholeSquareValueDeterminant.no_nonzero_rational_zero_sum
    (a := B*X) (b := A*Y) (c := -(2*A*B*C^2))
    (mul_ne_zero hb hX) (mul_ne_zero ha hY) (neg_ne_zero.mpr hnC)
  rw [neg_pow]
  linear_combination e

theorem normalized_repulsion {J S Z : ℝ} (hJ : 1≤|J|) (hS : 0<S)
    (upper : S≤3*Z^3) :
    1/(81*Z^12) ≤ |J|/S^4 := by
  have p := pow_le_pow_left₀ hS.le upper 4
  have h : S^4 ≤ 81*Z^12 := by
    calc
      _ ≤ (3*Z^3)^4 := p
      _ = _ := by ring
  calc
    _ ≤ 1/S^4 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h
    _ ≤ _ := div_le_div_of_nonneg_right hJ (by positivity)

theorem height_saving_from_both_bounds {J S Z L ε C : ℝ} (hz : 0<Z)
    (hS : Z^3≤S) (hL : 0≤L) (hε : 0<ε)
    (repulsion : ε ≤ |J| / S^4) (saving : |J| * L ≤ C * Z^12) : L ≤ C / ε := by
  have Spos : 0<S := (pow_pos hz 3).trans_le hS
  have order : Z^12≤S^4 := by
    calc
      _ = (Z^3)^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hS 4
  have lower := (le_div_iff₀ (pow_pos Spos 4)).mp repulsion
  have z : ε*Z^12*L ≤ C*Z^12 :=
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left order hε.le).trans lower) hL).trans saving
  apply (le_div_iff₀ hε).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hz 12)).mp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using z

theorem generic_pole_cost {vJ vS vδ : ℕ} (h : vJ=min vS (2*vδ)) :
    vJ≤vS ∧ 3*vS≤4*vS-vJ := by omega

theorem tangent_local_control (S z : ℚ) :
    disc (chart S 1 1 1 (1+z)) =
      -z^2+S*(2*(2+z)*(4+z-S)-S*(4+z-S)^2) := by
  rw [heron_tangent_chart]
  ring

def realBoundary : Table := ![![12321,16,2304],![1296,7569,5776],![1024,7056,6561]]

theorem positive_boundary_control :
    (∀ i j, 0<realBoundary i j) ∧ realBoundary.Injective2 ∧
      (∀ i, ∑ j, realBoundary i j=14641) ∧
      (∀ j, ∑ i, realBoundary i j=14641) ∧ disc realBoundary=0 := by
  simp only [Fin.sum_univ_three]
  unfold Function.Injective2 realBoundary disc heron WholeSquareUnitaryCubes.pairProduct
    WholeSquareUnitaryCubes.first WholeSquareUnitaryCubes.second
  decide +kernel

#print axioms heron_tangent_chart
#print axioms at_sum_zero
#print axioms sum_zero_rank_one
#print axioms tangent_unit_identity
#print axioms quartic_quadratic_discriminant
#print axioms complete_square
#print axioms product_ratio_without_sign
#print axioms level_factor
#print axioms two_scale_ratios
#print axioms fourth_fermat
#print axioms zero_cell_normal_form
#print axioms scaled_fermat_endpoints
#print axioms rational_zero_chart_endpoints
#print axioms fermat_residual
#print axioms fermat_residual_coefficient_nonzero
#print axioms normalized_repulsion
#print axioms height_saving_from_both_bounds
#print axioms generic_pole_cost
#print axioms tangent_local_control
#print axioms positive_boundary_control

end OMA.SemiMagicCubes.WholeSquareHeronBoundary
