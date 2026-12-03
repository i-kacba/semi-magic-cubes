import WholeSquareProjectiveUniform

/-! Four moduli parameters for the full marked cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareFourModuli

open Polynomial

section Chart

variable {F : Type*} [Field F]

def gapFraction (a : F) : F := a/(1+a)

theorem rectangle_complement {h v x : F} (additive : x=1+h+v)
    (hn : 1+h ≠ 0) (vn : 1+v ≠ 0) :
    1-x/((1+h)*(1+v)) = gapFraction h * gapFraction v := by
  rw [additive]
  unfold gapFraction
  field_simp [hn, vn]
  ring

-- Products of the complements on rectangles (11,12) and (11,22).
def sideLevel (horizontalRatio verticalRatio k w : F) : F :=
  (gapFraction (verticalRatio*w)*gapFraction (horizontalRatio*k)) * (gapFraction (verticalRatio*w)*gapFraction k)

def oppositeLevel (horizontalRatio verticalRatio k w : F) : F :=
  (gapFraction (verticalRatio*w)*gapFraction (horizontalRatio*k)) * (gapFraction w*gapFraction k)

theorem vertical_ratio {horizontalRatio verticalRatio k w : F} (ratioNonzero : verticalRatio ≠ 0) (wn : w ≠ 0)
    (w1 : 1+w ≠ 0) (inner : 1+verticalRatio*w ≠ 0) (side : sideLevel horizontalRatio verticalRatio k w ≠ 0) :
    oppositeLevel horizontalRatio verticalRatio k w / sideLevel horizontalRatio verticalRatio k w = (1+verticalRatio*w)/(verticalRatio*(1+w)) := by
  have f : gapFraction (verticalRatio*w) ≠ 0 := div_ne_zero (mul_ne_zero ratioNonzero wn) inner
  have eq : oppositeLevel horizontalRatio verticalRatio k w = gapFraction w / gapFraction (verticalRatio*w) *
      sideLevel horizontalRatio verticalRatio k w := by
    unfold sideLevel oppositeLevel
    field_simp [f]
  rw [eq, mul_div_cancel_right₀ _ side]
  unfold gapFraction
  field_simp [ratioNonzero, wn, w1, inner]

theorem recover_vertical {horizontalRatio verticalRatio k w : F} (ratioNonzero : verticalRatio ≠ 0) (ratioNeOne : verticalRatio ≠ 1) (wn : w ≠ 0)
    (w1 : 1+w ≠ 0) (inner : 1+verticalRatio*w ≠ 0) (side : sideLevel horizontalRatio verticalRatio k w ≠ 0) :
    let R := oppositeLevel horizontalRatio verticalRatio k w / sideLevel horizontalRatio verticalRatio k w
    w = (1-verticalRatio*R)/(verticalRatio*(R-1)) := by
  dsimp only
  rw [vertical_ratio ratioNonzero wn w1 inner side]
  let R := (1+verticalRatio*w)/(verticalRatio*(1+w))
  change w = (1-verticalRatio*R)/(verticalRatio*(R-1))
  have e : R*(verticalRatio*(1+w)) = 1+verticalRatio*w := div_mul_cancel₀ _ (mul_ne_zero ratioNonzero w1)
  have ne : R ≠ 1 := by
    intro r1
    rw [r1, one_mul] at e
    exact ratioNeOne (by linear_combination e)
  apply (eq_div_iff (mul_ne_zero ratioNonzero (sub_ne_zero.mpr ne))).mpr
  linear_combination e

theorem horizontal_equation {horizontalRatio verticalRatio k w : F} (v : gapFraction (verticalRatio*w) ≠ 0)
    (k1 : 1+k ≠ 0) (l1 : 1+horizontalRatio*k ≠ 0) :
    let S := sideLevel horizontalRatio verticalRatio k w / (gapFraction (verticalRatio*w))^2
    horizontalRatio*(1-S)*k^2 - S*(1+horizontalRatio)*k-S=0 := by
  have eq : sideLevel horizontalRatio verticalRatio k w / (gapFraction (verticalRatio*w))^2 =
      gapFraction (horizontalRatio*k)*gapFraction k := by
    unfold sideLevel
    field_simp [v]
  dsimp only
  rw [eq]
  unfold gapFraction
  field_simp [k1, l1]
  ring

end Chart

/-- The two divisibilities behind the rational-height bound for the recovered
horizontal scale, after the quadratic has been cleared. -/
theorem scale_content {m n p q u v : ℤ} (cop : IsCoprime u v)
    (e : m*(q-p)*u^2-p*(m+n)*u*v-p*n*v^2=0) :
    u ∣ p*n ∧ v ∣ m*(q-p) := by
  have hu : u ∣ v^2*(p*n) :=
    ⟨m*(q-p)*u-p*(m+n)*v, by linear_combination -e⟩
  have hv : v ∣ u^2*(m*(q-p)) :=
    ⟨p*(m+n)*u+p*n*v, by linear_combination e⟩
  exact ⟨cop.pow_right.dvd_of_dvd_mul_left hu, cop.symm.pow_right.dvd_of_dvd_mul_left hv⟩

section Algebraic

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The horizontal scale is algebraic over the recovered coefficients. -/
theorem scale_algebraic {horizontalRatio S : K} {k : F} (Sn : S ≠ 0)
    (e : algebraMap K F (horizontalRatio*(1-S))*k^2 -
      algebraMap K F (S*(1+horizontalRatio))*k - algebraMap K F S=0) :
    IsAlgebraic K k := by
  let p : K[X] := C (horizontalRatio*(1-S))*X^2-C (S*(1+horizontalRatio))*X-C S
  refine ⟨p, ?_, ?_⟩
  · intro p0
    have pe := congrArg (eval (0 : K)) p0
    exact Sn (by simpa [p] using pe)
  · simpa only [p, map_sub, map_mul, map_pow, aeval_C, aeval_X] using e

variable [CharZero K]

/-- The axial ratio is algebraic over its elliptic quotient invariant. -/
theorem axial_algebraic {j : K} {horizontalRatio : F}
    (e : algebraMap K F j*(1-horizontalRatio)^3+27*horizontalRatio*(horizontalRatio+8)^3=0) :
    IsAlgebraic K horizontalRatio := by
  let p : K[X] := C j*(1-X)^3+27*X*(X+8)^3
  refine ⟨p, ?_, ?_⟩
  · intro p0
    have pe := congrArg (eval (1 : K)) p0
    norm_num [p] at pe
  · simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      aeval_C, aeval_X] using e

/-- The two-rectangle complement level is algebraic over its plus invariant. -/
theorem complement_algebraic {j : K} {Q : F}
    (e : algebraMap K F j*Q*(1-Q)^3-27*(8*Q+1)^3=0) :
    IsAlgebraic K Q := by
  let p : K[X] := C j*X*(1-X)^3-27*(8*X+1)^3
  refine ⟨p, ?_, ?_⟩
  · intro p0
    have pe := congrArg (eval (1 : K)) p0
    norm_num [p] at pe
  · simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      aeval_C, aeval_X] using e

end Algebraic

/-- Algebraic recovery of a four-dimensional function field from four
invariants certifies that the invariants are algebraically independent. -/
theorem full_dimension_certificate {K F : Type} [Field K] [Field F] [Algebra K F]
    {x j : Fin 4 → F} (independent : AlgebraicIndependent K x)
    (recovery : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range j)) F) :
    AlgebraicIndependent K j := by
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K j
    independent.cardinalMk_le_trdeg).1

open WholeSquareProjectiveUniform

/-- It suffices that a possibly different nonzero power of each coordinate
meridian dies in the image. No uniform bound on the individual orders is needed. -/
theorem finite_meridian_image {n : ℕ} (H : AddSubgroup (Lattice n))
    {G : Type*} [AddCommGroup G] (f : H →+ G) (onto : Function.Surjective f)
    (axis : ∀ i : Fin n, ∃ m : ℕ, m ≠ 0 ∧
      (m : ℤ) • Pi.single i (1 : ℤ) ∈ f.ker.map H.subtype) : Finite G := by
  classical
  choose m mn mm using axis
  let N := ∏ i, m i
  have : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => mn i)⟩
  apply finite_filled (N := N) H f onto
  intro i
  obtain ⟨d, hd⟩ : m i ∣ N := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  let basis : Lattice n := Pi.single i (1 : ℤ)
  change (N : ℤ) • basis ∈ f.ker.map H.subtype
  have e : (N : ℤ) • basis = (d : ℤ) • ((m i : ℤ) • basis) := by
    rw [hd, Nat.cast_mul, mul_comm (m i : ℤ) (d : ℤ), mul_smul]
  rw [e]
  exact (f.ker.map H.subtype).zsmul_mem (mm i) _

end OMA.SemiMagicCubes.WholeSquareFourModuli

#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.rectangle_complement
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.vertical_ratio
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.recover_vertical
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.horizontal_equation
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.scale_content
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.scale_algebraic
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.axial_algebraic
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.complement_algebraic
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.full_dimension_certificate
#print axioms OMA.SemiMagicCubes.WholeSquareFourModuli.finite_meridian_image
