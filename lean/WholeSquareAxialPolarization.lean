import WholeSquareMordellAddSubHeight
import WholeSquareAxialRelationBudget
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Bounded comparison to the abscissa height and exact polarization on the
rational cube-gap group. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialPolarization

open WeierstrassCurve MvPolynomial Height Filter Topology
open WholeSquareAxialHeightBridge
open WholeSquareAxialSecantHeight (height)
open WholeSquareMordellAddSubHeight (hX hX_parallelogram_bound)
open ExclusiveDiagonalReduction (eqn_c)

private theorem logHeight_one_zero : logHeight ![(1:ℚ),0] = 0 := by
  rw [logHeight_swap,←logHeight₁_eq_logHeight,logHeight₁_zero]

private theorem primitive_logHeight (a b : ℤ) (ab : IsCoprime a b) :
    logHeight ![(a:ℚ),b] = Real.log (height a b) := by
  let w : Fin 2 → ℤ := ![a,b]
  have g0 : gcd a b = (1:ℤ) := by rw [←Int.coe_gcd,Int.isCoprime_iff_gcd_eq_one.mp ab,Nat.cast_one]
  have g : Finset.univ.gcd w = 1 := by
    simpa [w,Finset.univ_fin2,(normalize_associated b).gcd_eq_right a] using g0
  have maximum : (⨆ i : Fin 2, |w i|) = max |a| |b| := by
    refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
    · fin_cases i
      · exact le_max_left ..
      · exact le_max_right ..
    · exact Finite.le_ciSup_of_le 0 (by rfl)
    · exact Finite.le_ciSup_of_le 1 (by rfl)
  have eq := Rat.logHeight_eq_max_abs_of_gcd_eq_one g
  rw [maximum,Int.cast_max,Int.cast_abs,Int.cast_abs] at eq
  have vec : ((Int.cast : ℤ → ℚ) ∘ w) = ![(a:ℚ),b] := by
    ext i; fin_cases i <;> rfl
  rw [vec] at eq
  exact eq

/-- The projective logarithmic height of the actual raw ratio is exactly the
logarithmic height of its primitive integral representative. -/
theorem logH_eq_projective {D : ℚ} (dn : D≠0) (P : Point D) :
    logH P = logHeight ![(raw P).1,(raw P).2] := by
  obtain ⟨t,tn,r⟩ := primitive_rep dn P
  have e : ![(raw P).1,(raw P).2] = t • ![((primitive P).1:ℚ),(primitive P).2] := by
    ext i
    fin_cases i
    · exact congrArg Prod.fst r
    · exact congrArg Prod.snd r
  rw [e,logHeight_smul_eq_logHeight _ tn,primitive_logHeight _ _ (primitive_coprime P)]
  rfl

private noncomputable def forwardMap (c : ℚ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![X 0-C c*X 1,X 0+C c*X 1]

private noncomputable def inverseMap (c : ℚ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C c*(X 0+X 1),X 1-X 0]

private theorem forward_hom (c : ℚ) (i : Fin 2) : (forwardMap c i).IsHomogeneous 1 := by
  fin_cases i
  · exact (isHomogeneous_X ℚ (0:Fin 2)).sub (isHomogeneous_C_mul_X ..)
  · exact (isHomogeneous_X ℚ (0:Fin 2)).add (isHomogeneous_C_mul_X ..)

private theorem inverse_hom (c : ℚ) (i : Fin 2) : (inverseMap c i).IsHomogeneous 1 := by
  fin_cases i
  · change (C c*(X (0:Fin 2)+X 1)).IsHomogeneous 1
    rw [mul_add]
    exact (isHomogeneous_C_mul_X ..).add (isHomogeneous_C_mul_X ..)
  · exact (isHomogeneous_X ℚ (1:Fin 2)).sub (isHomogeneous_X ℚ (0:Fin 2))

/-- An invertible Möbius map costs a bounded amount in either direction. -/
theorem mobius_height {c : ℚ} (cn : c≠0) :
    ∃ B ≥ 0, ∀ y : ℚ, |logHeight ![y-c,y+c]-logHeight₁ y| ≤ B := by
  obtain ⟨F,f⟩ := logHeight_eval_le' (forward_hom c)
  obtain ⟨G,g⟩ := logHeight_eval_le' (inverse_hom c)
  let B := max 0 (max F G)
  have nonneg : 0 ≤ B := le_max_left _ _
  refine ⟨B,nonneg,fun y => ?_⟩
  have fw : (fun i => (forwardMap c i).eval ![y,1]) = ![y-c,y+c] := by
    ext i; fin_cases i <;> simp [forwardMap]
  have inv : (fun i => (inverseMap c i).eval ![y-c,y+c]) = (2*c) • ![y,1] := by
    ext i; fin_cases i <;> simp [inverseMap,Pi.smul_apply] <;> ring
  have upper := f ![y,1]
  have lower := g ![y-c,y+c]
  rw [fw,Nat.cast_one,one_mul,←logHeight₁_eq_logHeight] at upper
  rw [inv,logHeight_smul_eq_logHeight _ (mul_ne_zero (by norm_num) cn),Nat.cast_one,one_mul,
    ←logHeight₁_eq_logHeight] at lower
  have small : max F G ≤ B := le_max_right _ _
  exact abs_le.mpr ⟨by linarith only [lower,(le_max_right F G).trans small],
    by linarith only [upper,(le_max_left F G).trans small]⟩

private theorem affine_height_compare {b x y : ℚ} (e : y^2=x^3+b) :
    |logHeight₁ y-(3/2)*logHeight₁ x| ≤
      max 0 ((totalWeight ℚ:ℝ)*Real.log 2+logHeight₁ b)/2 := by
  have upper := logHeight₁_add_le (x^3) b
  rw [←e,logHeight₁_pow,logHeight₁_pow] at upper
  have lower := logHeight₁_sub_le (y^2) b
  rw [show y^2-b=x^3 by linarith only [e],logHeight₁_pow,logHeight₁_pow] at lower
  have maxb : (totalWeight ℚ:ℝ)*Real.log 2+logHeight₁ b ≤
      max 0 ((totalWeight ℚ:ℝ)*Real.log 2+logHeight₁ b) := le_max_right _ _
  push_cast at upper lower
  exact abs_le.mpr ⟨by linarith only [lower,maxb],by linarith only [upper,maxb]⟩

/-- The ratio height is a degree-three height and the abscissa height a
degree-two height, uniformly up to a constant on the fixed rational twist. -/
theorem ratio_abscissa_bound {D : ℚ} (dn : D≠0) :
    ∃ C ≥ 0, ∀ P : Point D, |logH P-(3/2)*hX P| ≤ C := by
  obtain ⟨B,B0,Bh⟩ := mobius_height (mul_ne_zero (by norm_num : (36:ℚ)≠0) dn)
  let M := max 0 ((totalWeight ℚ:ℝ)*Real.log 2+logHeight₁ (-(432*D^2)))/2
  have M0 : 0≤M := div_nonneg (le_max_left _ _) (by norm_num)
  refine ⟨B+M,add_nonneg B0 M0,fun P => ?_⟩
  rw [logH_eq_projective dn P]
  cases P with
  | zero =>
    change |logHeight ![(1:ℚ),1]-(3/2)*logHeight ![(1:ℚ),0]| ≤ B+M
    rw [logHeight_one_zero,←logHeight₁_eq_logHeight,logHeight₁_one]
    simpa using add_nonneg B0 M0
  | some x y h =>
    have e : y^2=x^3+ -(432*D^2) := eqn_c h.1
    have Y := affine_height_compare e
    change |logHeight₁ y-(3/2)*logHeight₁ x| ≤ M at Y
    have r := Bh y
    change |logHeight ![y-36*D,y+36*D]-(3/2)*logHeight ![x,1]| ≤ B+M
    rw [←logHeight₁_eq_logHeight]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp Y).1,(abs_le.mp r).1],
      by linarith only [(abs_le.mp Y).2,(abs_le.mp r).2]⟩


/-- The standard abscissa limit, with the factor one half, is exactly one
third of the project's normalized ratio height. -/
theorem abscissa_limit {D : ℚ} (dn : D≠0) (P : Point D) :
    Tendsto (fun n : ℕ => hX (orbit P n)/(4:ℝ)^n/2) atTop (𝓝 (ratioCanonical dn P/3)) := by
  obtain ⟨A,_,hA⟩ := ratio_abscissa_bound dn
  have F := (ratioCanonical_limit dn P).div_const 3
  have Z : Tendsto (fun n : ℕ => A/(4:ℝ)^n) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (1/4:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_pow,div_eq_mul_inv] using t.const_mul A
  have z := Z.div_const 3
  rw [zero_div] at z
  have L := F.sub z
  have U := F.add z
  rw [sub_zero] at L
  rw [add_zero] at U
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le L U
  · intro n
    have d := div_le_div_of_nonneg_right (abs_le.mp (hA (orbit P n))).2
      (show (0:ℝ)≤4^n by positivity)
    rw [sub_div,mul_div_assoc] at d
    linarith only [d]
  · intro n
    have d := div_le_div_of_nonneg_right (abs_le.mp (hA (orbit P n))).1
      (show (0:ℝ)≤4^n by positivity)
    rw [neg_div,sub_div,mul_div_assoc] at d
    linarith only [d]

/-- A fixed two-sided defect for the actual rational ratio height, including
opposite, equal and infinite points. -/
theorem logH_parallelogram_bound {D : ℚ} (dn : D≠0) :
    ∃ C, ∀ P Q : Point D, |logH (P+Q)+logH (P-Q)-2*(logH P+logH Q)| ≤ C := by
  have b : -(432*D^2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ dn))
  obtain ⟨K,hK⟩ := hX_parallelogram_bound b
  obtain ⟨A,_,hA⟩ := ratio_abscissa_bound dn
  refine ⟨(3/2)*K+6*A,fun P Q => ?_⟩
  obtain ⟨low,high⟩ := abs_le.mp (hK P Q)
  have plus := abs_le.mp (hA (P+Q))
  have minus := abs_le.mp (hA (P-Q))
  have p := abs_le.mp (hA P)
  have q := abs_le.mp (hA Q)
  exact abs_le.mpr ⟨by linarith only [low,plus.1,minus.1,p.2,q.2],
    by linarith only [high,plus.2,minus.2,p.1,q.1]⟩

/-- The doubling limit obeys the exact parallelogram law unconditionally. -/
theorem parallelogram {D : ℚ} (dn : D≠0) (P Q : Point D) :
    ratioCanonical dn (P+Q)+ratioCanonical dn (P-Q) =
      2*(ratioCanonical dn P+ratioCanonical dn Q) := by
  obtain ⟨C,hC⟩ := logH_parallelogram_bound dn
  exact ratioCanonical_parallelogram_of_bound dn (C:=C)
    (fun p q => by have h := (abs_le.mp (hC p q)).2; linarith only [h]) P Q

@[simp] theorem ratio_zero {D : ℚ} (dn : D≠0) : ratioCanonical dn 0 = 0 := by
  have x := ratioCanonical_double dn (0:Point D)
  rw [zero_add] at x
  linarith only [x]

@[simp] theorem ratio_neg {D : ℚ} (dn : D≠0) (P : Point D) :
    ratioCanonical dn (-P) = ratioCanonical dn P := by
  have eq := parallelogram dn 0 P
  rw [zero_add,zero_sub,ratio_zero] at eq
  linarith only [eq]

noncomputable def pair {D : ℚ} (dn : D≠0) (P Q : Point D) : ℝ :=
  (ratioCanonical dn (P+Q)-ratioCanonical dn (P-Q))/4

theorem pair_symm {D : ℚ} (dn : D≠0) (P Q : Point D) : pair dn P Q = pair dn Q P := by
  unfold pair
  rw [add_comm,show P-Q= -(Q-P) by abel,ratio_neg]

@[simp] theorem pair_neg_left {D : ℚ} (dn : D≠0) (P Q : Point D) :
    pair dn (-P) Q = -pair dn P Q := by
  unfold pair
  rw [show -P+Q= -(P-Q) by abel,show -P-Q= -(P+Q) by abel,ratio_neg,ratio_neg]
  ring

@[simp] theorem pair_zero_left {D : ℚ} (dn : D≠0) (P : Point D) : pair dn 0 P = 0 := by
  simp [pair]

theorem pair_add_left {D : ℚ} (dn : D≠0) (P Q R : Point D) :
    pair dn (P+Q) R = pair dn P R + pair dn Q R := by
  have mid (X Y : Point D) : pair dn (X+Y) R+pair dn (X-Y) R=2*pair dn X R := by
    have pl := parallelogram dn (X+R) Y
    have mi := parallelogram dn (X-R) Y
    rw [show X+R+Y=X+Y+R by abel,show X+R-Y=X-Y+R by abel] at pl
    rw [show X-R+Y=X+Y-R by abel,show X-R-Y=X-Y-R by abel] at mi
    unfold pair
    linarith only [pl,mi]
  have p := mid P Q
  have q := mid Q P
  rw [add_comm Q P,show Q-P= -(P-Q) by abel,pair_neg_left] at q
  linarith only [p,q]

/-- The positive height has a genuine integral bilinear polarization. -/
noncomputable def pairing {D : ℚ} (dn : D≠0) :
    LinearMap.BilinMap ℤ (Point D) ℝ := by
  let left (Q : Point D) : Point D →+ ℝ :=
    { toFun := fun P => pair dn P Q
      map_zero' := pair_zero_left dn Q
      map_add' := fun P R => pair_add_left dn P R Q }
  exact LinearMap.mk₂ ℤ (pair dn) (pair_add_left dn)
    (fun n P Q => map_zsmul (left Q) n P)
    (fun P Q R => by rw [pair_symm dn P (Q+R),pair_add_left,pair_symm dn Q P,pair_symm dn R P])
    (fun n P Q => by rw [pair_symm dn P (n • Q),pair_symm dn P Q]; exact map_zsmul (left P) n Q)

@[simp] theorem pairing_apply {D : ℚ} (dn : D≠0) (P Q : Point D) :
    pairing dn P Q = pair dn P Q := rfl

@[simp] theorem pairing_self {D : ℚ} (dn : D≠0) (P : Point D) :
    pairing dn P P = ratioCanonical dn P := by
  rw [pairing_apply,pair,sub_self,ratio_zero,ratioCanonical_double]
  ring

/-- Scaling by any integer squares the canonical height. -/
theorem ratio_zsmul {D : ℚ} (dn : D≠0) (n : ℤ) (P : Point D) :
    ratioCanonical dn (n • P) = (n:ℝ)^2*ratioCanonical dn P := by
  rw [←pairing_self dn (n • P)]
  simp only [map_smul,LinearMap.smul_apply,pairing_self,zsmul_eq_mul]
  ring

/-- The bundled quadratic map on the original Mordell--Weil group. -/
noncomputable def quadratic {D : ℚ} (dn : D≠0) : QuadraticMap ℤ (Point D) ℝ := by
  have polar (P Q : Point D) :
      QuadraticMap.polar (ratioCanonical dn) P Q = 2*pairing dn P Q := by
    have law := parallelogram dn P Q
    rw [pairing_apply]
    unfold pair QuadraticMap.polar
    linarith only [law]
  exact QuadraticMap.ofPolar (ratioCanonical dn)
    (fun n P => by rw [ratio_zsmul]; simp [zsmul_eq_mul,pow_two])
    (fun P Q R => by rw [polar,polar,polar,map_add,LinearMap.add_apply]; ring)
    (fun n P Q => by rw [polar,polar,map_smul,LinearMap.smul_apply]; simp [zsmul_eq_mul]; ring)

/-- The Gram form used by the rank-two budget is now the actual height of
every marked combination in any supplied integral basis. -/
theorem integral_gram {D : ℚ} (dn : D≠0) (R S : Point D) (u : ℤ × ℤ) :
    ratioCanonical dn (u.1 • R+u.2 • S) = WholeSquareAxialSecantLattice.form
      (ratioCanonical dn R) (ratioCanonical dn S) (pairing dn R S) u := by
  rw [←pairing_self dn (u.1 • R+u.2 • S)]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,pairing_self,zsmul_eq_mul]
  unfold WholeSquareAxialSecantLattice.form
  rw [show pairing dn S R=pairing dn R S by simp only [pairing_apply,pair_symm dn S R]]
  ring


/-- On physical cube-free twists the bundled quadratic map is positive on
every nonidentity rational point, including nonintegral points. -/
theorem quadratic_posDef {d : ℕ} (d3 : 3≤d) (df : ThreeRationalTranslates.CubeFree d)
    (dn : (d:ℚ)≠0) : (quadratic dn).PosDef := by
  intro P n
  change 0 < ratioCanonical dn P
  exact (WholeSquareAxialRelationBudget.lower_pos _).trans_le
    (WholeSquareAxialRelationBudget.canonical_ge_lower d3 (by decide : 0 < (1:ℕ)) df
      (by simp) dn n)

/-- Transfer the existing reduced-basis determinant estimate to the actual
Mordell--Weil heights. The reduced-basis inequalities are explicit inputs. -/
theorem actual_det_bound {D : ℚ} (dn : D≠0) (R S : Point D) {ell M : ℝ}
    (e : 0 < ell) (r : ell≤ratioCanonical dn R)
    (reduced : ratioCanonical dn R ≤ ratioCanonical dn S)
    (off : -ratioCanonical dn R ≤ 2*pairing dn R S ∧ 2*pairing dn R S ≤ ratioCanonical dn R)
    (M0 : 0≤M) {u v : ℤ × ℤ}
    (hu : ratioCanonical dn (u.1 • R+u.2 • S) ≤ M)
    (hv : ratioCanonical dn (v.1 • R+v.2 • S) ≤ M) :
    3*ell^2*(WholeSquareAxialSecantLattice.det u v:ℝ)^2 ≤ 4*M^2 := by
  rw [integral_gram] at hu hv
  exact WholeSquareAxialRelationBudget.squared_det_bound e r reduced off M0 hu hv

#print axioms logH_eq_projective
#print axioms mobius_height
#print axioms ratio_abscissa_bound
#print axioms abscissa_limit
#print axioms logH_parallelogram_bound
#print axioms parallelogram
#print axioms ratio_zero
#print axioms ratio_neg
#print axioms pair_add_left
#print axioms pairing
#print axioms pairing_self
#print axioms ratio_zsmul
#print axioms quadratic
#print axioms integral_gram
#print axioms quadratic_posDef
#print axioms actual_det_bound

end OMA.SemiMagicCubes.WholeSquareAxialPolarization
