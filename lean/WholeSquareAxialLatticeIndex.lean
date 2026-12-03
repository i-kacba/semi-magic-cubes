import WholeSquareAxialLatticeReduction
import WholeSquareAxialHermite
import WholeSquareAxialLatticeFloor
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! Hermite and Hadamard on the actual saturation of marked gap points. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLatticeIndex

open Set Matrix
open scoped Matrix
open WholeSquareAxialHeightBridge (Point ratioCanonical)
open WholeSquareAxialPolarization (ratio_zero ratio_zsmul ratio_neg pairing pairing_self pairing_apply pair_symm)
open WholeSquareAxialSaturation (markedSpan saturation le_saturation saturationIndex)
open WholeSquareAxialLatticeReduction (saturation_basis reduced_basis saturation_rank)
open WholeSquareAxialHermite (determinant reduced_three hadamard_three)

noncomputable section

private theorem comm {D : ℚ} (dn : D ≠ 0) (X Y : Point D) :
    pairing dn X Y = pairing dn Y X := by simp only [pairing_apply,pair_symm dn X Y]

private theorem qadd {D : ℚ} (dn : D ≠ 0) (X Y : Point D) :
    ratioCanonical dn (X+Y) = ratioCanonical dn X + ratioCanonical dn Y + 2*pairing dn X Y := by
  rw [← pairing_self dn (X+Y)]
  simp only [map_add,LinearMap.add_apply,pairing_self]
  rw [comm dn Y X]
  ring

private theorem qint {D : ℚ} (dn : D ≠ 0) (X Y : Point D) (a b : ℤ) :
    ratioCanonical dn (a • X+b • Y) =
      (a:ℝ)^2*ratioCanonical dn X+(b:ℝ)^2*ratioCanonical dn Y+
        2*(a:ℝ)*(b:ℝ)*pairing dn X Y := by
  rw [qadd,ratio_zsmul,ratio_zsmul]
  simp only [map_smul,LinearMap.smul_apply,zsmul_eq_mul]
  ring

private theorem q_nonneg_of_floor {D : ℚ} (dn : D ≠ 0) {ell : ℝ} (pos : 0 < ell)
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X) (X : Point D) :
    0 ≤ ratioCanonical dn X := by
  by_cases h : X=0
  · rw [h,ratio_zero]
  · exact pos.le.trans (floor X h)

private theorem pair_minor_nonneg {D : ℚ} (dn : D ≠ 0)
    (nonneg : ∀ X : Point D, 0 ≤ ratioCanonical dn X) (X Y : Point D)
    (A0 : 0 < ratioCanonical dn X) :
    0 ≤ ratioCanonical dn X*ratioCanonical dn Y-(pairing dn X Y)^2 := by
  let A := ratioCanonical dn X
  let B := ratioCanonical dn Y
  let u := pairing dn X Y
  have H (t : ℝ) : 0 ≤ A*t^2+B+2*t*u := by
    refine Rat.denseRange_cast.induction_on t
      (isClosed_le continuous_const (by fun_prop)) ?_
    intro z
    have d0 : 0 < (z.den:ℝ) := by exact_mod_cast z.den_pos
    have Z : (z.num:ℝ) = (z:ℝ)*(z.den:ℝ) := by
      have h : (z.num:ℚ)/(z.den:ℚ)=z := z.num_div_den
      exact_mod_cast (div_eq_iff (by exact_mod_cast z.den_ne_zero : (z.den:ℚ)≠0)).mp h
    have e := nonneg (z.num • X+(z.den:ℤ) • Y)
    rw [qint,Int.cast_natCast,Z] at e
    change 0 ≤ ((z:ℝ)*(z.den:ℝ))^2*A+(z.den:ℝ)^2*B+
      2*((z:ℝ)*(z.den:ℝ))*(z.den:ℝ)*u at e
    apply (mul_nonneg_iff_of_pos_left (sq_pos_of_pos d0)).mp
    have E : (z.den:ℝ)^2 * (A*(z:ℝ)^2+B+2*(z:ℝ)*u) =
        ((z:ℝ)*(z.den:ℝ))^2*A+(z.den:ℝ)^2*B+
          2*((z:ℝ)*(z.den:ℝ))*(z.den:ℝ)*u := by ring
    rw [E]
    exact e
  have F : A*(A*(-u/A)^2+B+2*(-u/A)*u) = A*B-u^2 := by
    field_simp [show A ≠ 0 from A0.ne']
    ring
  change 0 ≤ A*B-u^2
  rw [← F]
  exact mul_nonneg A0.le (H (-u/A))

private def gram {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} (v : Fin r → S) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => pairing dn (v i) (v j)

private theorem gram_det_change {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} (b : Module.Basis (Fin r) ℤ S) (v : Fin r → S) :
    (gram dn v).det = ((b.det v:ℤ):ℝ)^2*(gram dn b).det := by
  let B : S →ₗ[ℤ] S →ₗ[ℤ] ℝ := ((pairing dn).compl₁₂ S.toIntSubmodule.subtype S.toIntSubmodule.subtype)
  let A := (Int.castRingHom ℝ).mapMatrix (b.toMatrix v)
  have eq : gram dn v = Aᵀ * gram dn b * A := by
    ext i j
    have H : B (v i) (v j) = ∑ l, ∑ k,
        (b.repr (v i) l) • ((b.repr (v j) k) • B (b l) (b k)) := by
      rw [← LinearMap.sum_repr_mul_repr_mul b b (B := B), Finsupp.sum_fintype]
      · apply Finset.sum_congr rfl
        intro l _
        rw [Finsupp.sum_fintype]
        intro k
        simp
      · intro l
        simp
    change B (v i) (v j) = _
    rw [H,Matrix.mul_apply,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.transpose_apply, A, RingHom.mapMatrix_apply,
      gram, B,zsmul_eq_mul]
    change (↑(b.repr (v i) l):ℝ) * ((↑(b.repr (v j) k):ℝ) * pairing dn (b l) (b k)) =
      (↑(b.repr (v i) l):ℝ) * pairing dn (b l) (b k) * (↑(b.repr (v j) k):ℝ)
    ring
  rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Module.Basis.det_apply]
  unfold A
  rw [← RingHom.map_det]
  change ((b.toMatrix v).det:ℝ) * (gram dn b).det * ((b.toMatrix v).det:ℝ) = _
  ring

private theorem basis_det_nonzero {D : ℚ} {S : AddSubgroup (Point D)}
    {r : ℕ} (b : Module.Basis (Fin r) ℤ S) (v : Fin r → S) (ind : LinearIndependent ℤ v) :
    b.det v ≠ 0 := by
  rw [Module.Basis.det_apply]
  intro z
  obtain ⟨w,wn,zw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  have zs : ∑ j, w j • v j = 0 := by
    apply b.repr.injective
    ext i
    have h := congrFun zw i
    simp only [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.zero_apply] at h
    simpa [map_sum,map_smul,zsmul_eq_mul,mul_comm] using h
  exact wn (funext (Fintype.linearIndependent_iff.mp ind w zs))

private theorem index_transfer {D : ℚ} (dn : D ≠ 0) (L : AddSubgroup (Point D))
    {r : ℕ} (b : Module.Basis (Fin r) ℤ (saturation L)) (v : Fin r → saturation L)
    (inL : ∀ i, (v i : Point D) ∈ L) (ind : LinearIndependent ℤ v)
    (pos : 0 < (gram dn b).det) :
    0 < saturationIndex L ∧ 0 < (gram dn v).det ∧
      (saturationIndex L:ℝ)^2*(gram dn b).det ≤ (gram dn v).det := by
  let K := Submodule.span ℤ (range v)
  let J := L.addSubgroupOf (saturation L)
  have sub : K.toAddSubgroup ≤ J := by
    change K ≤ J.toIntSubmodule
    exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact inL j)
  have ki : K.toAddSubgroup.index = (b.det v).natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det b _ (Module.Basis.span ind)]
    congr 2
    funext j
    exact Module.Basis.coe_span_apply ind j
  have kn : K.toAddSubgroup.index ≠ 0 := by
    rw [ki,Int.natAbs_ne_zero]
    exact basis_det_nonzero b v ind
  have d : J.index ∣ K.toAddSubgroup.index := AddSubgroup.index_dvd_of_le sub
  have jn : 0 < saturationIndex L := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero kn d)
  have cap : (saturationIndex L:ℝ) ≤ |((b.det v:ℤ):ℝ)| := by
    have e := Nat.le_of_dvd (Nat.pos_of_ne_zero kn) d
    rw [ki] at e
    have E : (J.index:ℝ) ≤ ((b.det v).natAbs:ℝ) := by exact_mod_cast e
    change (J.index:ℝ) ≤ _
    have eq : ((b.det v).natAbs:ℝ) = |((b.det v:ℤ):ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun n : ℤ => (n:ℝ)) (Int.natCast_natAbs (b.det v))
    rwa [eq] at E
  have e := gram_det_change dn b v
  have dn' : ((b.det v:ℤ):ℝ) ≠ 0 := by exact_mod_cast basis_det_nonzero b v ind
  refine ⟨jn,e.symm ▸ mul_pos (sq_pos_of_ne_zero dn') pos,?_⟩
  rw [e,← sq_abs ((b.det v:ℤ):ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cap 2) pos.le

private theorem offdiag {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} {b : Module.Basis (Fin r) ℤ S}
    (red : ∀ i (V : S), b.coord i V=0 → ratioCanonical dn (b i) ≤ ratioCanonical dn (b i+V : S))
    {i j : Fin r} (ij : i ≠ j) : 2*|pairing dn (b i) (b j)| ≤ ratioCanonical dn (b i) := by
  have E : b.coord j (b i) = 0 := by
    simp [Module.Basis.coord_apply,Module.Basis.repr_self,ij.symm]
  have p := red j (b i) E
  have m := red j (-b i) (by rw [map_neg,E,neg_zero])
  change ratioCanonical dn (b j) ≤ ratioCanonical dn ((b j:Point D)+(b i:Point D)) at p
  change ratioCanonical dn (b j) ≤ ratioCanonical dn ((b j:Point D)-(b i:Point D)) at m
  rw [qadd,comm dn (b j) (b i)] at p
  rw [sub_eq_add_neg, qadd, ratio_neg, map_neg,comm dn (b j) (b i)] at m
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [p],by linarith only [m]⟩

private theorem triple_cut {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {b : Module.Basis (Fin 3) ℤ S}
    (red : ∀ i (V : S), b.coord i V=0 → ratioCanonical dn (b i) ≤ ratioCanonical dn (b i+V : S))
    (neg : pairing dn (b 0) (b 1)*pairing dn (b 0) (b 2)*pairing dn (b 1) (b 2) < 0) :
    2*(|pairing dn (b 0) (b 1)|+|pairing dn (b 0) (b 2)|+|pairing dn (b 1) (b 2)|) ≤
      ratioCanonical dn (b 0)+ratioCanonical dn (b 1) := by
  let u := pairing dn (b 0) (b 1)
  let v := pairing dn (b 0) (b 2)
  let w := pairing dn (b 1) (b 2)
  have h (a c : ℤ) : 0 ≤ (a:ℝ)^2*ratioCanonical dn (b 0)+(c:ℝ)^2*ratioCanonical dn (b 1)+
      2*((a:ℝ)*(c:ℝ)*u+(a:ℝ)*v+(c:ℝ)*w) := by
    have H := red 2 (a • b 0+c • b 1) (by
      simp [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne])
    change ratioCanonical dn (b 2) ≤
      ratioCanonical dn ((b 2:Point D)+(a • (b 0:Point D)+c • (b 1:Point D))) at H
    rw [qadd,qint,LinearMap.map_add,map_smul,map_smul,comm dn (b 2) (b 0),
      comm dn (b 2) (b 1)] at H
    simp only [zsmul_eq_mul] at H
    linarith only [H]
  change u*v*w < 0 at neg
  change 2*(|u|+|v|+|w|) ≤ _
  rcases le_or_gt 0 v with V|V <;> rcases le_or_gt 0 w with W|W
  · have U : u ≤ 0 := by
      by_contra! p
      exact neg.not_ge (mul_nonneg (mul_nonneg p.le V) W)
    rw [abs_of_nonpos U,abs_of_nonneg V,abs_of_nonneg W]
    have K := h (-1) (-1)
    norm_num at K
    linarith only [K]
  · have U : 0 ≤ u := by
      by_contra! p
      exact neg.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg p.le V) W.le)
    rw [abs_of_nonneg U,abs_of_nonneg V,abs_of_neg W]
    have K := h (-1) 1
    norm_num at K
    linarith only [K]
  · have U : 0 ≤ u := by
      by_contra! p
      exact neg.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos p.le V.le) W)
    rw [abs_of_nonneg U,abs_of_neg V,abs_of_nonneg W]
    have K := h 1 (-1)
    norm_num at K
    linarith only [K]
  · have U : u ≤ 0 := by
      by_contra! p
      exact neg.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos p.le V.le) W.le)
    rw [abs_of_nonpos U,abs_of_neg V,abs_of_neg W]
    have K := h 1 1
    norm_num at K
    linarith only [K]

private theorem gram_three {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)} (v : Fin 3 → S) :
    (gram dn v).det = determinant (ratioCanonical dn (v 0)) (ratioCanonical dn (v 1))
      (ratioCanonical dn (v 2)) (pairing dn (v 0) (v 1)) (pairing dn (v 0) (v 2))
      (pairing dn (v 1) (v 2)) := by
  rw [Matrix.det_fin_three]
  unfold gram determinant
  simp only [pairing_self,comm dn (v 1) (v 0),comm dn (v 2) (v 0),comm dn (v 2) (v 1)]
  ring

private theorem gram_two {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)} (v : Fin 2 → S) :
    (gram dn v).det = ratioCanonical dn (v 0)*ratioCanonical dn (v 1)-(pairing dn (v 0) (v 1))^2 := by
  rw [Matrix.det_fin_two]
  unfold gram
  rw [pairing_self,pairing_self,comm dn (v 1) (v 0),pow_two]

private theorem finite_basis_reduced {D : ℚ} (dn : D ≠ 0) (P Q R : Point D)
    {r : ℕ} (rk : Module.finrank ℤ (saturation (markedSpan P Q R))=r)
    {ell : ℝ} (pos : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X) :
    ∃ b : Module.Basis (Fin r) ℤ (saturation (markedSpan P Q R)),
      Monotone (fun i => ratioCanonical dn (b i)) ∧
      ∀ i (V : saturation (markedSpan P Q R)), b.coord i V = 0 →
        ratioCanonical dn (b i) ≤ ratioCanonical dn (b i+V : saturation (markedSpan P Q R)) := by
  obtain ⟨b⟩ := saturation_basis dn P Q R pos floor
  exact reduced_basis dn (b.reindex (finCongr rk)) (q_nonneg_of_floor dn pos floor)

theorem index_two_product {D : ℚ} (dn : D ≠ 0) (P Q R : Point D)
    (rk : Module.finrank ℤ (saturation (markedSpan P Q R))=2)
    {ell : ℝ} (pos : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (v : Fin 2 → saturation (markedSpan P Q R)) (inL : ∀ i, (v i:Point D) ∈ markedSpan P Q R)
    (ind : LinearIndependent ℤ v) :
    0 < saturationIndex (markedSpan P Q R) ∧
      3*ell^2*(saturationIndex (markedSpan P Q R):ℝ)^2 ≤
        4*ratioCanonical dn (v 0)*ratioCanonical dn (v 1) := by
  obtain ⟨b,mono,red⟩ := finite_basis_reduced dn P Q R rk pos floor
  have h0 : ell ≤ ratioCanonical dn (b 0) := floor _ (fun h => b.linearIndependent.ne_zero 0 (Subtype.ext h))
  have h1 := mono (show (0:Fin 2) ≤ 1 by decide)
  have hc := offdiag dn red (show (0:Fin 2) ≠ 1 by decide)
  have a : |pairing dn (b 0) (b 1)| ≤ ratioCanonical dn (b 0)/2 := by linarith only [hc]
  have H := WholeSquareAxialSecantLattice.reduced_area_floor pos h0 h1
    (show -ratioCanonical dn (b 0) ≤ 2*pairing dn (b 0) (b 1) ∧
        2*pairing dn (b 0) (b 1) ≤ ratioCanonical dn (b 0) from
      ⟨by linarith only [(abs_le.mp a).1], by linarith only [(abs_le.mp a).2]⟩)
  have G : 3*ell^2 ≤ 4*(gram dn b).det := by rw [gram_two]; nlinarith only [H]
  have Gp : 0 < (gram dn b).det := by nlinarith only [G,sq_pos_of_pos pos]
  obtain ⟨ip,_,T⟩ := index_transfer dn _ b v inL ind Gp
  rw [gram_two dn v] at T
  refine ⟨ip, ?_⟩
  have X := mul_le_mul_of_nonneg_right G (sq_nonneg (saturationIndex (markedSpan P Q R):ℝ))
  nlinarith only [X,T,sq_nonneg (pairing dn (v 0) (v 1))]

theorem index_three_product {D : ℚ} (dn : D ≠ 0) (P Q R : Point D)
    (rk : Module.finrank ℤ (saturation (markedSpan P Q R))=3)
    {ell : ℝ} (pos : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (v : Fin 3 → saturation (markedSpan P Q R)) (inL : ∀ i, (v i:Point D) ∈ markedSpan P Q R)
    (ind : LinearIndependent ℤ v) :
    0 < saturationIndex (markedSpan P Q R) ∧
      ell^3*(saturationIndex (markedSpan P Q R):ℝ)^2 ≤
        2*ratioCanonical dn (v 0)*ratioCanonical dn (v 1)*ratioCanonical dn (v 2) := by
  obtain ⟨b,mono,red⟩ := finite_basis_reduced dn P Q R rk pos floor
  have b0 : ell ≤ ratioCanonical dn (b 0) := floor _ (fun h => b.linearIndependent.ne_zero 0 (Subtype.ext h))
  have G := reduced_three (pos.trans_le b0) (mono (show (0:Fin 3) ≤ 1 by decide))
    (mono (show (1:Fin 3) ≤ 2 by decide)) (offdiag dn red (show (0:Fin 3) ≠ 1 by decide))
    (offdiag dn red (show (0:Fin 3) ≠ 2 by decide)) (offdiag dn red (show (1:Fin 3) ≠ 2 by decide))
    (triple_cut dn red)
  rw [← gram_three] at G
  have low : ell^3 ≤ 2*(gram dn b).det := by
    have b1 := b0.trans (mono (show (0:Fin 3) ≤ 1 by decide))
    have b2 := b1.trans (mono (show (1:Fin 3) ≤ 2 by decide))
    calc
      ell^3 = ell*ell*ell := by ring
      _ ≤ ratioCanonical dn (b 0)*ratioCanonical dn (b 1)*ratioCanonical dn (b 2) :=
        mul_le_mul (mul_le_mul b0 b1 pos.le (pos.le.trans b0)) b2 pos.le
          (mul_nonneg (pos.le.trans b0) (pos.le.trans b1))
      _ ≤ _ := G
  have Gp : 0 < (gram dn b).det := by linarith only [low,pow_pos pos 3]
  obtain ⟨ip,Vp,T⟩ := index_transfer dn _ b v inL ind Gp
  rw [gram_three dn v] at Vp T
  have h (i : Fin 3) : 0 < ratioCanonical dn (v i) :=
    pos.trans_le (floor _ (fun e => ind.ne_zero i (Subtype.ext e)))
  let A := ratioCanonical dn (v 0)
  let B := ratioCanonical dn (v 1)
  let C := ratioCanonical dn (v 2)
  let u := pairing dn (v 0) (v 1)
  let w := pairing dn (v 1) (v 2)
  let z := pairing dn (v 0) (v 2)
  have nonneg : 0 ≤ A*B-u^2 := pair_minor_nonneg dn (q_nonneg_of_floor dn pos floor) _ _ (h 0)
  have strict : 0 < A*B-u^2 := by
    by_contra! hbad
    have E := le_antisymm hbad nonneg
    have ed : A*determinant A B C u z w = (A*B-u^2)*(A*C-z^2)-(A*w-u*z)^2 := by
      unfold determinant
      ring
    rw [E,zero_mul,zero_sub] at ed
    have H : 0 < A*determinant A B C u z w := mul_pos (h 0) Vp
    linarith only [H,ed,sq_nonneg (A*w-u*z)]
  have U := (hadamard_three (v := z) (w := w) (h 0) (h 2) strict).1
  have X := mul_le_mul_of_nonneg_right low (sq_nonneg (saturationIndex (markedSpan P Q R):ℝ))
  refine ⟨ip,?_⟩
  change ell^3*(saturationIndex (markedSpan P Q R):ℝ)^2 ≤ 2*A*B*C
  change (saturationIndex (markedSpan P Q R):ℝ)^2*(gram dn b).det ≤ determinant A B C u z w at T
  nlinarith only [X,T,U]

#print axioms index_two_product
#print axioms index_three_product

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareBiaxialDescent (Axis axisGap)
open WholeSquareIntegralTwist (Models)
open WholeSquareAxialRelationGrid (stripMark physical_gap ordered_endpoints start finish)
open WholeSquareAxialSaturationGrid (span markHeight)
open WholeSquareAxialRelationBudget (lower lower_pos upper)
open WholeSquareAxialLatticeFloor
  (improved improved_floor lower_lt_improved strengthened strengthened_floor improved_lt_strengthened)

private theorem improved_pos (d : ℝ) : 0 < improved d :=
  (lower_pos d).trans (lower_lt_improved d)
open WholeSquareAxialHeightBridge (ratioCanonical_mark_upper scaled_mark_height ratioCanonical_comparison logH)

variable {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)

private theorem mark_in_span (j : Fin 3) : stripMark hg M s j ∈ span hg M s := by
  fin_cases j
  · exact ⟨1,0,0,by simp⟩
  · exact ⟨0,1,0,by simp⟩
  · exact ⟨0,0,1,by simp⟩

private def liftMark (j : Fin 3) : saturation (span hg M s) :=
  ⟨stripMark hg M s j,le_saturation _ (mark_in_span hg M s j)⟩

private theorem grid_cap (j : Fin 3) :
    markHeight hg M s j < upper (axisGap g s) := by
  obtain ⟨xp,xy⟩ := ordered_endpoints hg s j
  have nz : (M.d s:ℚ) ≠ 0 := by have := M.dp s; positivity
  have H := scaled_mark_height (M.dp s) (M.mp s)
    ((physical_gap hg s j).trans (M.gap s)) xp xy
  have hh : WholeSquareAxialHeightBridge.H (stripMark hg M s j)^2 < (axisGap g s:ℝ) := by
    rw [← show ((finish g s j^3-start g s j^3:ℤ):ℝ) = _ from
      congrArg (Int.cast : ℤ → ℝ) (physical_gap hg s j)]
    exact H
  have pp := zero_lt_one.trans_le (WholeSquareAxialHeightBridge.H_ge_one (stripMark hg M s j))
  have L := Real.log_lt_log (pow_pos pp 2) hh
  rw [Real.log_pow] at L
  norm_num only [Nat.cast_ofNat] at L
  have cap := (ratioCanonical_comparison nz (stripMark hg M s j)).2
  unfold logH at cap
  unfold markHeight upper
  linarith only [L,cap]

/-- At marked rank two, any independent pair of actual marks gives its
measured-height bound and the strict common-cap bound. -/
theorem grid_two (rk : Module.finrank ℤ (saturation (span hg M s))=2)
    (k : Fin 2 → Fin 3) (ind : LinearIndependent ℤ (fun i => stripMark hg M s (k i))) :
    let ell := improved (M.d s)
    let T := upper (axisGap g s)/ell
    let I := saturationIndex (span hg M s)
    0 < I ∧ 3*ell^2*(I:ℝ)^2 < 4*markHeight hg M s (k 0)*markHeight hg M s (k 1) ∧
      3*(I:ℝ)^2 < 4*T^2 := by
  let v (i : Fin 2) := liftMark hg M s (k i)
  have vi : LinearIndependent ℤ v :=
    LinearIndependent.of_comp (AddSubgroup.toIntSubmodule (saturation (span hg M s))).subtype ind
  have e := improved_pos (M.d s)
  obtain ⟨p,h⟩ := index_two_product (by have := M.dp s; positivity)
    (stripMark hg M s 0) (stripMark hg M s 1) (stripMark hg M s 2) rk (e.trans (improved_lt_strengthened _))
    (strengthened_floor hg M s) v (fun i => mark_in_span hg M s (k i)) vi
  have Ipos : 0 < (saturationIndex (span hg M s):ℝ) := by exact_mod_cast p
  have F := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (improved_lt_strengthened (M.d s)) e.le (by decide : 2 ≠ 0))
    (sq_pos_of_pos Ipos)
  have H : 3*(improved (M.d s))^2*(saturationIndex (span hg M s):ℝ)^2 <
      4*markHeight hg M s (k 0)*markHeight hg M s (k 1) := by
    change 3*(strengthened (M.d s))^2*(saturationIndex (span hg M s):ℝ)^2 ≤
      4*markHeight hg M s (k 0)*markHeight hg M s (k 1) at h
    linarith only [F,h]
  refine ⟨p,H,?_⟩
  have hp (j : Fin 3) : 0 < markHeight hg M s j :=
    e.trans_le (improved_floor hg M s _ (WholeSquareAxialRelationGrid.strip_mark_ne_zero hg M s j))
  have B := mul_lt_mul (grid_cap hg M s (k 0)) (grid_cap hg M s (k 1)).le
    (hp (k 1)) ((hp (k 0)).trans (grid_cap hg M s (k 0))).le
  change 3*(saturationIndex (span hg M s):ℝ)^2 < 4*(upper (axisGap g s)/improved (M.d s))^2
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos e 2)]
  nlinarith only [H,B]

/-- At marked rank three the measured product uses all three actual marks. -/
theorem grid_three (rk : Module.finrank ℤ (saturation (span hg M s))=3)
    (ind : LinearIndependent ℤ (stripMark hg M s)) :
    let ell := improved (M.d s)
    let T := upper (axisGap g s)/ell
    let I := saturationIndex (span hg M s)
    0 < I ∧ ell^3*(I:ℝ)^2 <
        2*markHeight hg M s 0*markHeight hg M s 1*markHeight hg M s 2 ∧
      (I:ℝ)^2 < 2*T^3 := by
  let v := liftMark hg M s
  have vi : LinearIndependent ℤ v :=
    LinearIndependent.of_comp (AddSubgroup.toIntSubmodule (saturation (span hg M s))).subtype ind
  have e := improved_pos (M.d s)
  obtain ⟨p,h⟩ := index_three_product (by have := M.dp s; positivity)
    (stripMark hg M s 0) (stripMark hg M s 1) (stripMark hg M s 2) rk (e.trans (improved_lt_strengthened _))
    (strengthened_floor hg M s) v (mark_in_span hg M s) vi
  have Ipos : 0 < (saturationIndex (span hg M s):ℝ) := by exact_mod_cast p
  have F := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (improved_lt_strengthened (M.d s)) e.le (by decide : 3 ≠ 0))
    (sq_pos_of_pos Ipos)
  have H : (improved (M.d s))^3*(saturationIndex (span hg M s):ℝ)^2 <
      2*markHeight hg M s 0*markHeight hg M s 1*markHeight hg M s 2 := by
    exact F.trans_le h
  refine ⟨p,H,?_⟩
  have hp (j : Fin 3) : 0 < markHeight hg M s j :=
    e.trans_le (improved_floor hg M s _ (WholeSquareAxialRelationGrid.strip_mark_ne_zero hg M s j))
  have Cp := (hp 0).trans (grid_cap hg M s 0)
  have B := mul_lt_mul
    (mul_lt_mul (grid_cap hg M s 0) (grid_cap hg M s 1).le (hp 1) Cp.le)
    (grid_cap hg M s 2).le (hp 2) (mul_nonneg Cp.le Cp.le)
  change (saturationIndex (span hg M s):ℝ)^2 < 2*(upper (axisGap g s)/improved (M.d s))^3
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos e 3)]
  nlinarith only [H,B]

#print axioms grid_two
#print axioms grid_three

/-- Extend the integral coordinates of the saturated span to rational coordinates.
Every coordinate vector is rationally in the span of the three marked columns. -/
theorem independent_marks {r : ℕ}
    (rk : Module.finrank ℤ (saturation (span hg M s)) = r) :
    ∃ k : Fin r → Fin 3, k.Injective ∧ LinearIndependent ℤ (fun i => stripMark hg M s (k i)) := by
  classical
  let S := saturation (span hg M s)
  let d : ℚ := M.d s
  have dn : d ≠ 0 := by have := M.dp s; positivity
  obtain ⟨b₀⟩ := saturation_basis dn (stripMark hg M s 0) (stripMark hg M s 1)
    (stripMark hg M s 2) (improved_pos (M.d s)) (improved_floor hg M s)
  let b : Module.Basis (Fin r) ℤ S := b₀.reindex (finCongr rk)
  let v : Fin 3 → S := liftMark hg M s
  let f : S →+ (Fin r → ℚ) :=
    { toFun := fun x j => (b.repr x j : ℚ)
      map_zero' := by ext j; simp
      map_add' := by intro x y; ext j; simp }
  let W := Submodule.span ℚ (range (f ∘ v))
  have vm (i : Fin 3) : f (v i) ∈ W := Submodule.subset_span (mem_range_self i)
  have bf (j : Fin r) : f (b j) = Pi.basisFun ℚ (Fin r) j := by
    ext k
    simp [f,Module.Basis.repr_self,Finsupp.single_apply,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  have sp : W = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin r)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨n,np,h⟩ := (b j).property
    obtain ⟨a,c,e,h⟩ := h
    have H : n • b j = a • v 0+c • v 1+e • v 2 := Subtype.ext h
    have inW : f (n • b j) ∈ W := by
      rw [H,map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
      exact W.add_mem (W.add_mem (W.toAddSubgroup.zsmul_mem (vm 0) a)
        (W.toAddSubgroup.zsmul_mem (vm 1) c)) (W.toAddSubgroup.zsmul_mem (vm 2) e)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at inW
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast np.ne'
    have hm := W.smul_mem (n:ℚ)⁻¹ inW
    rwa [smul_smul, inv_mul_cancel₀ hn,one_smul,bf j] at hm
  obtain ⟨F,Fmem,_,Fli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (range (f ∘ v))
  have rw' : Module.finrank ℚ W = r := by
    rw [sp,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let e : Fin r ≃ Fin (Module.finrank ℚ W) := finCongr rw'.symm
  have H (i : Fin r) : ∃ j, f (v j) = F (e i) := Fmem (e i)
  choose k hk using H
  have ind : LinearIndependent ℚ ((f ∘ v) ∘ k) := by
    have E : (f ∘ v) ∘ k = F ∘ e := funext hk
    rw [E]
    exact Fli.comp e e.injective
  refine ⟨k,fun i j heq => ind.injective (congrArg (f ∘ v) heq),?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  have zs : ∑ j, c j • v (k j) = 0 := by
    apply Subtype.ext
    change S.subtype (∑ j : Fin r, c j • v (k j)) = (0:Point d)
    rw [map_sum]
    simp only [map_zsmul]
    exact zero
  have zf : ∑ j, (c j:ℚ) • f (v (k j)) = 0 := by
    simpa only [map_sum,map_zsmul,map_zero,Int.cast_smul_eq_zsmul]
      using congrArg f zs
  have vz := Fintype.linearIndependent_iff.mp ind (fun j => (c j:ℚ)) zf i
  exact_mod_cast vz

/-- At known rank two, some actual pair yields the uniform bound on any
labelled strip on either axis. -/
theorem grid_rank_two (rk : Module.finrank ℤ (saturation (span hg M s)) = 2) :
    ∃ k : Fin 2 → Fin 3, k.Injective ∧
      let ell := improved (M.d s)
      let T := upper (axisGap g s)/ell
      let I := saturationIndex (span hg M s)
      0 < I ∧ 3*ell^2*(I:ℝ)^2 < 4*markHeight hg M s (k 0)*markHeight hg M s (k 1) ∧
        3*(I:ℝ)^2 < 4*T^2 := by
  obtain ⟨k,inj,ind⟩ := independent_marks hg M s rk
  exact ⟨k,inj,grid_two hg M s rk k ind⟩

/-- At known rank three, every actual mark is used. -/
theorem grid_rank_three (rk : Module.finrank ℤ (saturation (span hg M s)) = 3) :
    let ell := improved (M.d s)
    let T := upper (axisGap g s)/ell
    let I := saturationIndex (span hg M s)
    0 < I ∧ ell^3*(I:ℝ)^2 <
        2*markHeight hg M s 0*markHeight hg M s 1*markHeight hg M s 2 ∧
      (I:ℝ)^2 < 2*T^3 := by
  obtain ⟨k,inj,ind⟩ := independent_marks hg M s rk
  let e := Equiv.ofBijective k ⟨inj,Finite.surjective_of_injective inj⟩
  have ek (j : Fin 3) : k (e.symm j) = j := e.apply_symm_apply j
  apply grid_three hg M s rk
  simpa only [Function.comp_def,ek] using ind.comp e.symm e.symm.injective

#print axioms independent_marks
#print axioms grid_rank_two
#print axioms grid_rank_three

/-- The nonzero marked span has rank between one and three. -/
theorem grid_rank_range :
    let r := Module.finrank ℤ (saturation (span hg M s))
    1 ≤ r ∧ r ≤ 3 := by
  let r := Module.finrank ℤ (saturation (span hg M s))
  obtain ⟨k,inj,_⟩ := independent_marks hg M s (r := r) rfl
  have E := Fintype.card_le_of_injective k inj
  have up : r ≤ 3 := by simpa only [Fintype.card_fin] using E
  refine ⟨?_,up⟩
  by_contra! h
  have hz : r=0 := by omega
  obtain ⟨b₀⟩ := saturation_basis (by have := M.dp s; positivity)
    (stripMark hg M s 0) (stripMark hg M s 1) (stripMark hg M s 2)
    (improved_pos (M.d s)) (improved_floor hg M s)
  let b := b₀.reindex (finCongr hz)
  have H : b.repr (liftMark hg M s 0) = b.repr 0 := by
    ext i
    exact Fin.elim0 i
  exact WholeSquareAxialRelationGrid.strip_mark_ne_zero hg M s 0
    (congrArg Subtype.val (b.repr.injective H))

/-- Rank one has the same measured-height transfer from an individual
nonzero actual mark. -/
theorem grid_rank_one (rk : Module.finrank ℤ (saturation (span hg M s)) = 1) (j : Fin 3) :
    let ell := improved (M.d s)
    let T := upper (axisGap g s)/ell
    let I := saturationIndex (span hg M s)
    0 < I ∧ ell*(I:ℝ)^2 < markHeight hg M s j ∧ (I:ℝ)^2 < T := by
  have dn : (M.d s:ℚ) ≠ 0 := by have := M.dp s; positivity
  have e := improved_pos (M.d s)
  obtain ⟨b₀⟩ := saturation_basis dn (stripMark hg M s 0) (stripMark hg M s 1)
    (stripMark hg M s 2) e (improved_floor hg M s)
  let b : Module.Basis (Fin 1) ℤ (saturation (span hg M s)) := b₀.reindex (finCongr rk)
  let _ : Module.Free ℤ (saturation (span hg M s)) := Module.Free.of_basis b
  let v : Fin 1 → saturation (span hg M s) := fun _ => liftMark hg M s j
  have vi : LinearIndependent ℤ v := linearIndependent_unique_iff.mpr (fun z =>
    WholeSquareAxialRelationGrid.strip_mark_ne_zero hg M s j (congrArg Subtype.val z))
  have g : (improved (M.d s)) < (gram dn b).det := by
    rw [Matrix.det_fin_one]
    unfold gram
    rw [pairing_self]
    exact (improved_lt_strengthened _).trans_le
      (strengthened_floor hg M s _ (fun h => b.linearIndependent.ne_zero 0 (Subtype.ext h)))
  obtain ⟨ip,_,H⟩ := index_transfer dn _ b v (fun _ => mark_in_span hg M s j) vi (e.trans g)
  rw [Matrix.det_fin_one (gram dn v)] at H
  have Ipos : 0 < (saturationIndex (span hg M s):ℝ) := by exact_mod_cast ip
  have U := (mul_lt_mul_of_pos_left g (sq_pos_of_pos Ipos)).trans_le H
  have U' : improved (M.d s)*(saturationIndex (span hg M s):ℝ)^2 < markHeight hg M s j := by
    have E : gram dn v 0 0 = markHeight hg M s j := pairing_self dn _
    rw [E, mul_comm ((saturationIndex (span hg M s):ℝ)^2) (improved (M.d s))] at U
    exact U
  refine ⟨ip,U',?_⟩
  apply (lt_div_iff₀ e).mpr
  rw [mul_comm]
  exact U'.trans (grid_cap hg M s j)

#print axioms grid_rank_range
#print axioms grid_rank_one

/-- The measured squared index of any physical strip satisfies a strict
three-branch cap in its actual rank. -/
def boundAt (r : ℕ) (T : ℝ) :=
  if r=1 then T else if r=2 then (4/3)*T^2 else 2*T^3

theorem grid_uniform :
    let r := Module.finrank ℤ (saturation (span hg M s))
    let T := upper (axisGap g s)/improved (M.d s)
    let I := saturationIndex (span hg M s)
    0 < I ∧ (I:ℝ)^2 < boundAt r T := by
  let r := Module.finrank ℤ (saturation (span hg M s))
  obtain ⟨a,b⟩ := grid_rank_range hg M s
  change 1 ≤ r at a
  change r ≤ 3 at b
  change 0 < saturationIndex (span hg M s) ∧ (saturationIndex (span hg M s):ℝ)^2 <
    boundAt r (upper (axisGap g s)/improved (M.d s))
  rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with R|R|R
  · rcases grid_rank_one hg M s R 0 with ⟨p,_,h⟩
    rw [R]
    exact ⟨p,by simpa [boundAt] using h⟩
  · rcases grid_rank_two hg M s R with ⟨_,_,p,_,h⟩
    rw [R]
    refine ⟨p,?_⟩
    norm_num [boundAt]
    linarith only [h]
  · rcases grid_rank_three hg M s R with ⟨p,_,h⟩
    rw [R]
    exact ⟨p,by simpa [boundAt] using h⟩

/-- Equality in the product of common-cap bounds is excluded for any two
strips, hence also for the horizontal and vertical outer strips. -/
theorem two_strips_strict (t : Axis) :
    let T (u : Axis) := upper (axisGap g u)/improved (M.d u)
    let r (u : Axis) := Module.finrank ℤ (saturation (span hg M u))
    let I (u : Axis) := saturationIndex (span hg M u)
    (I s:ℝ)^2*(I t:ℝ)^2 < boundAt (r s) (T s)*boundAt (r t) (T t) := by
  obtain ⟨p,h⟩ := grid_uniform hg M s
  obtain ⟨q,j⟩ := grid_uniform hg M t
  have P : 0 < (saturationIndex (span hg M s):ℝ)^2 := sq_pos_of_pos (by exact_mod_cast p)
  have Q : 0 < (saturationIndex (span hg M t):ℝ)^2 := sq_pos_of_pos (by exact_mod_cast q)
  exact mul_lt_mul h j.le Q (P.trans h).le

#print axioms grid_uniform
#print axioms two_strips_strict

/-- The rank in the grid bounds is the rank of the three actual marks. -/
theorem grid_rank_eq :
    Module.finrank ℤ (span hg M s) = Module.finrank ℤ (saturation (span hg M s)) :=
  saturation_rank (by have := M.dp s; positivity)
    (stripMark hg M s 0) (stripMark hg M s 1) (stripMark hg M s 2)
    (improved_pos (M.d s)) (improved_floor hg M s)

#print axioms grid_rank_eq

/-- A primitive grid supplies all six cube-free models and the bounds with
the ranks of their marked spans. -/
theorem primitive_all_strips (prim : PrimitiveRoots.Primitive g) :
    ∃ M : Models g, ∀ s : Axis,
      let r := Module.finrank ℤ (span hg M s)
      let T := upper (axisGap g s)/improved (M.d s)
      let I := saturationIndex (span hg M s)
      0 < I ∧ (1 ≤ r ∧ r ≤ 3) ∧ (I:ℝ)^2 < boundAt r T := by
  obtain ⟨d,m,e,_⟩ := WholeSquareBiaxialDescent.six_cubefree_models hg prim
  let M : Models g := ⟨d,m,fun s => (e s).1,fun s => (e s).2.1,
    fun s => (e s).2.2.1,fun s => (e s).2.2.2⟩
  refine ⟨M, fun s => ?_⟩
  rw [grid_rank_eq hg M s]
  obtain ⟨p,h⟩ := grid_uniform hg M s
  exact ⟨p,grid_rank_range hg M s,h⟩

#print axioms primitive_all_strips

end
end OMA.SemiMagicCubes.WholeSquareAxialLatticeIndex
