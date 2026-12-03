import WholeSquareDeterminantLattices
import WholeSquareSpectralDenominator

/-! The two physical spectral denominators and the already credited Smith factor. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralSmithOverlap

open ResearchClaims
open WholeSquareCyclicGrowth (a b c x y z cube_balance)
open WholeSquareDeterminantLattices (secondDivisor lowerGap upperGap)
open WholeSquareMixedMinor (minor)
open WholeSquareTwoAgreementResidual (cofactor multiplier Eligible)
open WholeSquareGapRemainder (remainder)
open WholeSquareFaceNormCofactor (cof)

def dX (g : Grid ℤ) := (z g)^3-(x g)^3
def dY (g : Grid ℤ) := (z g)^3-(y g)^3

def delta (d D : ℤ) := remainder (d^2) (4*D)

def shapeProduct (u r v s : ℤ) := u*r*(u+r)*v*s*(v+s)

def xSlope (u r v s : ℤ) := u*s+r*v+r*s
def ySlope (u r v s : ℤ) := u*v+u*s+r*v

def xLine (T u r v s α β : ℤ) :=
  T*xSlope u r v s + α*u*(u+r)*s+β*v*(v+s)*r

def yLine (T u r v s α β : ℤ) :=
  T*ySlope u r v s + (u+r)*(v+s)*(α*u+β*v)

def resultant (u r v s α β : ℤ) :=
  u*v*(β*u*(v+s)*s+α*v*(u+r)*r)+r*s*(u+r)*(v+s)*(α*u+β*v)

theorem line_resultant (T u r v s α β : ℤ) :
    xSlope u r v s*yLine T u r v s α β -
      ySlope u r v s*xLine T u r v s α β = resultant u r v s α β := by
  simp only [xLine,yLine,xSlope,ySlope,resultant]
  ring

theorem common_dvd_resultant (T u r v s α β : ℤ) :
    (Int.gcd (xLine T u r v s α β) (yLine T u r v s α β) : ℤ) ∣ resultant u r v s α β := by
  rw [←line_resultant T]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)

/-- The two denominator cancellations share at most the squared line resultant,
while the lcm of the cancellations divides the common modulus. -/
theorem cancellation_budget (m X Y R : ℕ) (h : X.gcd Y ∣ R) :
    (m.gcd (X^2))*(m.gcd (Y^2)) ∣ m*(m.gcd (R^2)) := by
  let A := m.gcd (X^2)
  let B := m.gcd (Y^2)
  have am : A∣m := Nat.gcd_dvd_left _ _
  have bm : B∣m := Nat.gcd_dvd_left _ _
  have cm : A.gcd B∣m := (Nat.gcd_dvd_left A B).trans am
  have cxy : A.gcd B∣(X^2).gcd (Y^2) := Nat.dvd_gcd
    ((Nat.gcd_dvd_left A B).trans (Nat.gcd_dvd_right _ _))
    ((Nat.gcd_dvd_right A B).trans (Nat.gcd_dvd_right _ _))
  rw [Nat.pow_gcd_pow] at cxy
  have cr := cxy.trans (pow_dvd_pow_of_dvd h 2)
  change A*B ∣ _
  rw [←Nat.gcd_mul_lcm A B, mul_comm m]
  exact mul_dvd_mul (Nat.dvd_gcd cm cr) (Nat.lcm_dvd am bm)

theorem resultant_pos {u r v s α β : ℤ}
    (hu : 0<u) (hr : 0<r) (hv : 0<v) (hs : 0<s) (ha : 0<α) (hb : 0<β) :
    0 < resultant u r v s α β := by
  unfold resultant
  positivity

theorem cubic_characteristics {g : Grid ℤ} (hg : g∈WholeSquarePrimitiveFiniteness.candidates) (t : ℚ) :
    (t-(a g:ℚ)^3)*(t-(b g:ℚ)^3)*(t-(c g:ℚ)^3) -
      (t-(x g:ℚ)^3)*(t-(y g:ℚ)^3)*(t-(z g:ℚ)^3) =
        (SixGaps.gapProduct g:ℚ)*t := by
  have sm : (a g:ℚ)^3+(b g:ℚ)^3+(c g:ℚ)^3=(x g:ℚ)^3+(y g:ℚ)^3+(z g:ℚ)^3 :=
    by exact_mod_cast cube_balance hg.1
  have pr := congrArg (fun w : ℚ => w^3) (WholeSquareTieTorus.grid_prod g)
  simp only [mul_pow] at pr
  have de := WholeSquareTieTorus.grid_disc hg
  change ((a g:ℚ)^3*(b g:ℚ)^3+(a g:ℚ)^3*(c g:ℚ)^3+(b g:ℚ)^3*(c g:ℚ)^3) -
    ((x g:ℚ)^3*(y g:ℚ)^3+(x g:ℚ)^3*(z g:ℚ)^3+(y g:ℚ)^3*(z g:ℚ)^3) = _ at de
  linear_combination -t^2*sm+t*de-pr

theorem grid_lines {g : Grid ℤ} (hg : SortedRootGrid g) :
    let T := g 0 0^3
    let u := lowerGap (SixGaps.transpose g)
    let r := upperGap (SixGaps.transpose g)
    let v := lowerGap g
    let s := upperGap g
    dX g = xLine T u r v s 1 1 ∧ dY g = yLine T u r v s 1 1 ∧
      SixGaps.gapProduct g = shapeProduct u r v s := by
  dsimp only
  have cell (i j : Fin 3) : (g i j)^3=(g i 0)^3+(g 0 j)^3-(g 0 0)^3 := by
    linarith only [hg.2.2.2.2 i j]
  refine ⟨?_,?_,?_⟩
  · simp only [dX,z,x,mul_pow,cell 1 1,cell 2 2,xLine,xSlope,lowerGap,upperGap,SixGaps.transpose]
    ring
  · simp only [dY,z,y,mul_pow,cell 1 1,cell 1 2,cell 2 1,yLine,ySlope,lowerGap,upperGap,SixGaps.transpose]
    ring
  · simp only [SixGaps.gapProduct,Fin.prod_univ_three,SixGaps.gap,indexPair,shapeProduct,
      lowerGap,upperGap,SixGaps.transpose,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    ring

theorem shape_scaling (T u r v s α β : ℤ) :
    xLine T (α*u) (α*r) (β*v) (β*s) 1 1 = (α*β)*xLine T u r v s α β ∧
    yLine T (α*u) (α*r) (β*v) (β*s) 1 1 = (α*β)*yLine T u r v s α β ∧
    shapeProduct (α*u) (α*r) (β*v) (β*s) = (α*β)^3*shapeProduct u r v s := by
  unfold xLine yLine xSlope ySlope shapeProduct
  constructor
  · ring
  · constructor <;> ring

def axisContent (g : Grid ℤ) : ℤ := Int.gcd (lowerGap g) (upperGap g)

theorem smith_dvd_contents {g : Grid ℤ} (hg : SortedRootGrid g) :
    secondDivisor g ∣ axisContent (SixGaps.transpose g)*axisContent g := by
  open WholeSquareCubicSlopeDet WholeSquareFaceNormCofactor WholeSquareFaceNormJoint in
  have h (i j : Fin 3) : secondDivisor g ∣ vertical g i*horizontal g j := by
    have d := dvd_mul_of_dvd_left (common_dvd (cof g) i j) (faceNorm g i j)
    rw [cof_norm hg] at d
    exact dvd_neg.mp d
  have a : secondDivisor g ∣ lowerGap (SixGaps.transpose g)*lowerGap g := by
    simpa only [lowerGap, vertical, horizontal, next_two, prev_two, SixGaps.transpose] using h 2 2
  have b : secondDivisor g ∣ lowerGap (SixGaps.transpose g)*upperGap g := by
    simpa only [lowerGap, upperGap, vertical, horizontal, next_two, prev_two,
      next_zero, prev_zero, SixGaps.transpose] using h 2 0
  have c : secondDivisor g ∣ upperGap (SixGaps.transpose g)*lowerGap g := by
    simpa only [lowerGap, upperGap, vertical, horizontal, next_two, prev_two,
      next_zero, prev_zero, SixGaps.transpose] using h 0 2
  have d : secondDivisor g ∣ upperGap (SixGaps.transpose g)*upperGap g := by
    simpa only [upperGap, vertical, horizontal, next_zero, prev_zero, SixGaps.transpose] using h 0 0
  have take {k a b t : ℤ} (ha : k ∣ a*t) (hb : k ∣ b*t) : k ∣ (Int.gcd a b : ℤ)*t := by
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm a,mul_right_comm b]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have ex := take a c
  have ey := take b d
  unfold axisContent
  rw [mul_comm]
  exact take (by simpa only [mul_comm] using ex) (by simpa only [mul_comm] using ey)

open WholeSquareCubicSlopeDet WholeSquareFaceNormJoint
open WholeSquareFaceNormCofactor (diag anti) in
theorem score_cofactors (g : Grid ℤ) :
    z g-x g=g 0 1*cof g 0 1-g 2 0*cof g 2 0 ∧
    z g-y g=g 1 2*cof g 1 2-g 2 0*cof g 2 0 := by
  simp only [z,x,y,cof,diag,anti,next_zero,next_one,next_two,prev_zero,prev_one,prev_two]
  constructor <;> ring

open WholeSquareFaceNormJoint in
theorem smith_dvd_scores (g : Grid ℤ) :
    secondDivisor g ∣ z g-x g ∧ secondDivisor g ∣ z g-y g := by
  obtain ⟨h,j⟩ := score_cofactors g
  rw [h,j]
  constructor <;> exact dvd_sub (dvd_mul_of_dvd_right (common_dvd _ _ _) _)
    (dvd_mul_of_dvd_right (common_dvd _ _ _) _)

private theorem remainder_scale {c a b : ℤ} (cp : 0<c) (ap : 0<a) :
    remainder (c*a) (c*b) = remainder a b := by
  have eq : (Int.gcd (c*a) (c*b) : ℤ) = c*(Int.gcd a b : ℤ) := by
    rw [Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg cp.le]
  have gg : 0 < (Int.gcd a b : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left b ap.ne'
  unfold remainder
  rw [eq]
  apply Int.ediv_eq_of_eq_mul_right (mul_pos cp gg).ne'
  calc
    _ = c*((a/(Int.gcd a b : ℤ))*(Int.gcd a b : ℤ)) := by
      rw [Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)]
    _ = _ := by ring

theorem delta_scale {s D X : ℤ} (sp : 0<s) (xp : X≠0) :
    delta (s*X) (s^3*D) = remainder (X^2) (4*s*D) := by
  unfold delta
  rw [mul_pow,show 4*(s^3*D)=s^2*(4*s*D) by ring]
  exact remainder_scale (sq_pos_of_ne_zero sp.ne') (sq_pos_of_ne_zero xp)

theorem cofactor_after_smith {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    {q R W : ℤ} (qp : 0<q) (rp : 0<R)
    (hD : SixGaps.gapProduct g = q^3*R) (hK : minor g * multiplier g S = q^3*W) :
    cofactor g S = remainder R W := by
  have gpos : 0 < (Int.gcd (SixGaps.gapProduct g) (minor g * multiplier g S) : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g * multiplier g S)
      (ResidualGapProduct.gapProduct_pos hg).ne'
  have e : remainder (SixGaps.gapProduct g) (minor g * multiplier g S) = cofactor g S :=
    Int.ediv_eq_of_eq_mul_right gpos.ne' (by
      simpa only [mul_comm] using (WholeSquareDeterminantLattices.gap_factor hg S).symm)
  rw [←e,hD,hK]
  exact remainder_scale (pow_pos qp _) rp

theorem primitive_smith_normalization {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (S : Finset ℕ) :
    ∃ R W : ℤ, 0<R ∧ SixGaps.gapProduct g=(secondDivisor g)^3*R ∧
      minor g*multiplier g S=(secondDivisor g)^3*W ∧ cofactor g S=remainder R W := by
  let q := secondDivisor g
  have h := WholeSquareDeterminantLattices.smith_gap_credit hg prim S
  obtain ⟨R,hR⟩ := h.trans (Int.gcd_dvd_left _ _)
  obtain ⟨W,hW⟩ := h.trans (Int.gcd_dvd_right _ _)
  have nn : 0≤q := by dsimp [q,secondDivisor,WholeSquareFaceNormJoint.common]; positivity
  have qp : 0<q := by
    by_contra! nq
    change SixGaps.gapProduct g = q^3*R at hR
    rw [le_antisymm nq nn,zero_pow (by decide),zero_mul] at hR
    exact (ResidualGapProduct.gapProduct_pos hg).ne' hR
  have rp : 0<R := pos_of_mul_pos_right (hR ▸ ResidualGapProduct.gapProduct_pos hg)
    (pow_nonneg qp.le 3)
  exact ⟨R,W,rp,hR,hW,cofactor_after_smith hg S qp rp hR hW⟩

private theorem delta_pos {d D : ℤ} (dn : d≠0) : 0<delta d D := by
  have e : delta d D * (Int.gcd (d^2) (4*D):ℤ)=d^2 :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (e.symm ▸ sq_pos_of_ne_zero dn : 0<delta d D*(Int.gcd (d^2) (4*D):ℤ))
    (by positivity)

theorem shape_denominator_floor {T u r v s : ℤ}
    (tp : 0<T) (up : 0<u) (rp : 0<r) (vp : 0<v) (sp : 0<s) :
    T^2 < (u+r)*(v+s)*delta (xLine T u r v s 1 1) (shapeProduct u r v s) ∧
    T^2 < (u+r)*(v+s)*delta (yLine T u r v s 1 1) (shapeProduct u r v s) := by
  let L := u*s+r*v
  let B := (u+r)*(v+s)
  let D := shapeProduct u r v s
  have lp : 0<L := by dsimp [L]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  have dp : 0<D := by dsimp [D,shapeProduct]; positivity
  have lhs (d : ℤ) (small : T*L<d) : T^2 < B*delta d D := by
    have dn := (mul_pos tp lp).trans small
    have q := pow_lt_pow_left₀ small (mul_nonneg tp.le lp.le) (by decide : (2:ℕ)≠0)
    have hp : (4:ℤ)*u*r*v*s ≤ L^2 := by
      dsimp [L]
      nlinarith only [sq_nonneg (u*s-r*v)]
    have low : (4*D)*T^2 < B*d^2 := by
      calc
        _ = B*(T^2*(4*u*r*v*s)) := by dsimp [D,B,shapeProduct]; ring
        _ ≤ B*(T^2*L^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg T)) bp.le
        _ < _ := by rw [←mul_pow]; exact mul_lt_mul_of_pos_left q bp
    let h : ℤ := Int.gcd (d^2) (4*D)
    have bound : h ≤ 4*D := Int.le_of_dvd (by positivity) (Int.gcd_dvd_right _ _)
    have e : delta d D*h=d^2 := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    have p : 0 ≤ B*delta d D := mul_nonneg bp.le (delta_pos dn.ne').le
    have out : T^2*(4*D) < (B*delta d D)*(4*D) := calc
      _ = (4*D)*T^2 := by ring
      _ < B*d^2 := low
      _ = B*(delta d D*h) := by rw [e]
      _ = (B*delta d D)*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound p
    exact lt_of_mul_lt_mul_right out (by positivity)
  have xp : T*L<xLine T u r v s 1 1 := by
    have z : 0<T*(r*s)+u*(u+r)*s+v*(v+s)*r := by positivity
    unfold xLine xSlope L
    nlinarith only [z]
  have yp : T*L<yLine T u r v s 1 1 := by
    have z : 0<T*(u*v)+(u+r)*(v+s)*(u+v) := by positivity
    unfold yLine ySlope L
    nlinarith only [z]
  exact ⟨lhs _ xp,lhs _ yp⟩

theorem grid_denominator_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    let B := WholeSquareOuterSpanFloor.verticalSpan g * WholeSquareOuterSpanFloor.horizontalSpan g
    (g 0 0)^6 < B*delta (dX g) (SixGaps.gapProduct g) ∧
    (g 0 0)^6 < B*delta (dY g) (SixGaps.gapProduct g) := by
  dsimp only
  have cube := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have p := shape_denominator_floor (pow_pos (hg.2.1 0 0) 3)
    (sub_pos.mpr (cube (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1))))
    (sub_pos.mpr (cube (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2))))
    (sub_pos.mpr (cube (hg.2.2.1 0 (by decide : (0:Fin 3)<1))))
    (sub_pos.mpr (cube (hg.2.2.1 0 (by decide : (1:Fin 3)<2))))
  obtain ⟨hx,hy,hD⟩ := grid_lines hg
  rw [hx,hy,hD]
  have en : (g 0 0^3)^2 = g 0 0^6 := by ring
  have eq : (g 1 0 ^ 3 - g 0 0 ^ 3 + (g 2 0 ^ 3 - g 1 0 ^ 3)) *
      (g 0 1 ^ 3 - g 0 0 ^ 3 + (g 0 2 ^ 3 - g 0 1 ^ 3)) =
      WholeSquareOuterSpanFloor.verticalSpan g * WholeSquareOuterSpanFloor.horizontalSpan g := by
    unfold WholeSquareOuterSpanFloor.verticalSpan WholeSquareOuterSpanFloor.horizontalSpan
    ring
  simpa only [en,eq,lowerGap,upperGap,SixGaps.transpose] using p

theorem alternative_width {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {C : ℤ} (cp : 0 ≤ C)
    (cap : cofactor g S ≤ C*(g 2 2)^3 ∨
      min (delta (dX g) (SixGaps.gapProduct g)) (delta (dY g) (SixGaps.gapProduct g)) ≤ C) :
    (g 2 2)^7 < C^27 ∨
      (g 0 0)^6 < C*(WholeSquareOuterSpanFloor.verticalSpan g * WholeSquareOuterSpanFloor.horizontalSpan g) := by
  rcases cap with he | hd
  · exact Or.inl (WholeSquareCubicCofactor.height_cutoff hg hs cp he)
  · apply Or.inr
    let B := WholeSquareOuterSpanFloor.verticalSpan g * WholeSquareOuterSpanFloor.horizontalSpan g
    have bp : 0 < B := mul_pos (ResidualGapProduct.gap_pos hg 1).1 (ResidualGapProduct.gap_pos hg 1).2
    have ⟨lx,ly⟩ := grid_denominator_floor hg
    rw [mul_comm C]
    rcases min_le_iff.mp hd with dx | dy
    · exact lx.trans_le (mul_le_mul_of_nonneg_left dx bp.le)
    · exact ly.trans_le (mul_le_mul_of_nonneg_left dy bp.le)

theorem spectral_den_eq {D d : ℤ} (dn : d≠0) :
    ((WholeSquareSpectralDenominator.parameter D d).den : ℤ) = delta d D := by
  rw [WholeSquareSpectralDenominator.denominator dn, delta, remainder, Int.natCast_ediv,
    ←Int.eq_natAbs_of_nonneg (sq_nonneg d)]
  simp [Int.gcd]

theorem finite_combined
    (F : WholeSquareSpectralNorm.SpectralFiniteness)
    (R : WholeSquareCanonicalFibres.FibreFinite) (H : WholeSquareProjectiveUniform.ShiftFiniteness)
    {C : ℕ} (cp : 1 ≤ C)
    (cap : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates,
      (∃ S, Eligible g S ∧ cofactor g S ≤ (C:ℤ)*(g 2 2)^3) ∨
        min (WholeSquareSpectralDenominator.first g).den
          (WholeSquareSpectralDenominator.second g).den ≤ C) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  let box : Set (Grid ℤ) := {g | ∀ i j, g i j ∈ Set.Icc (1:ℤ) ((C:ℤ)^4)}
  have boxf : box.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply (boxf.union (WholeSquareSpectralDenominator.finite_small_denominator F R H C)).subset
  intro g hg
  rcases cap g hg with ⟨S,hs,h⟩ | h
  · apply Or.inl
    intro i j
    have c1 : (1:ℤ)≤C := by exact_mod_cast cp
    have cutoff := WholeSquareCubicCofactor.height_cutoff hg.1 hs (zero_le_one.trans c1) h
    have cap28 : (C:ℤ)^27 ≤ ((C:ℤ)^4)^7 := by
      rw [←pow_mul]
      exact pow_le_pow_right₀ c1 (by decide)
    have dz := lt_of_pow_lt_pow_left₀ 7 (pow_nonneg (zero_le_one.trans c1) 4) (cutoff.trans_le cap28)
    exact ⟨by have := hg.1.2.1 i j; omega,
      ((hg.1.2.2.1 i).monotone (show j≤2 by omega)).trans
        (((hg.1.2.2.2.1 2).monotone (show i≤2 by omega)).trans dz.le)⟩
  · exact Or.inr ⟨hg,h⟩

#print axioms line_resultant
#print axioms common_dvd_resultant
#print axioms cancellation_budget
#print axioms resultant_pos
#print axioms cubic_characteristics
#print axioms grid_lines
#print axioms shape_scaling
#print axioms smith_dvd_contents
#print axioms score_cofactors
#print axioms smith_dvd_scores
#print axioms delta_scale
#print axioms cofactor_after_smith
#print axioms primitive_smith_normalization
#print axioms shape_denominator_floor
#print axioms grid_denominator_floor
#print axioms alternative_width
#print axioms spectral_den_eq
#print axioms finite_combined

end OMA.SemiMagicCubes.WholeSquareSpectralSmithOverlap
