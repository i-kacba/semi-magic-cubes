import WholeSquarePrimitiveTransversalCharts
import WholeSquareSexticPhaseNorm
import WholeSquareFaceNormJointResidual

/-! Eliminating the Eisenstein norm of the parity sums from the Hesse
equations and comparing it with the nine normalized face norms. -/
namespace OMA.SemiMagicCubes.WholeSquareHessePhaseResultant

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareProjectiveTransversalFiniteness
open WholeSquareCubicSlopeDet (next prev next_zero next_one next_two prev_zero prev_one prev_two)
abbrev I := Fin 3

def norm {R : Type*} [CommRing R] (a b : R) : R := a^2+a*b+b^2
def eisenstein {R : Type*} [CommRing R] (a b : R) : R := a^2-a*b+b^2

private theorem norm_mul {R : Type*} [CommRing R] (a b c d : R) :
    eisenstein a b * eisenstein c d =
      eisenstein (a*c-b*d) (a*d+b*c-b*d) := by unfold eisenstein; ring

def sum3 {R : Type*} [CommRing R] (x : I → R) : R := x 0+x 1+x 2
def sym2 {R : Type*} [CommRing R] (x : I → R) : R := x 0*x 1+x 0*x 2+x 1*x 2
def prod3 {R : Type*} [CommRing R] (x : I → R) : R := x 0*x 1*x 2

theorem hesse_elimination {R : Type*} [CommRing R] (a b : I → R)
    (prod : prod3 a=prod3 b) (cube : sum3 (fun i => (a i)^3)=sum3 (fun i => (b i)^3)) :
    (sum3 a-sum3 b)*norm (sum3 a) (sum3 b) =
      3*(sum3 a*sym2 a-sum3 b*sym2 b) := by
  unfold sum3 sym2 prod3 at *
  unfold norm
  linear_combination cube - 3*prod

def auxiliary {R : Type*} [CommRing R] (a b : I → R) (t : R) : R :=
  eisenstein (3*sym2 a-(sum3 a-sum3 b)*(sum3 a+sum3 b))
    (sum3 b*(3*t-(sum3 a-sum3 b)))

theorem face_factor {R : Type*} [CommRing R] (a b : I → R)
    (prod : prod3 a=prod3 b) (cube : sum3 (fun i => (a i)^3)=sum3 (fun i => (b i)^3)) (i : I) :
    (3*sum3 b)^2*(∏ j : I, norm (a i) (b j)) =
      (a i)^2*norm (sum3 a) (sum3 b)*auxiliary a b (a i) := by
  let t := a i
  let E := sum3 a
  let F := sum3 b
  let U := sym2 a
  let V := sym2 b
  let P := prod3 b
  let A := E*t-U-V
  let B := -F*t-V
  let C := 3*U-(E-F)*(E+F)
  let D := F*(3*t-(E-F))
  have root : t^3=E*t^2-U*t+P := by
    rw [←show prod3 a=P from prod]
    dsimp [t,E,U,sum3,sym2,prod3]
    rcases WholeSquareCubicSlopeDet.three_cases i with rfl|rfl|rfl <;> ring
  have product : (∏ j : I, norm t (b j)) =
      eisenstein (t^3-V*t-P) (-F*t^2-V*t) := by
    simp only [Fin.prod_univ_three,norm,eisenstein,F,V,P,sum3,sym2,prod3]
    ring
  have reduced : (∏ j : I, norm t (b j))=t^2*eisenstein A B := by
    rw [product,root,show E*t^2-U*t+P-V*t-P=t*A by dsimp [A]; ring,
      show -F*t^2-V*t=t*B by dsimp [B]; ring]
    unfold eisenstein
    ring
  have one : E*C-(-F)*D=-(3*F)*B := by
    have H := hesse_elimination a b prod cube
    change (E-F)*norm E F=3*(E*U-F*V) at H
    unfold norm at H
    dsimp [C,D,B]
    linear_combination -H
  have two : E*D+(-F)*C-(-F)*D=3*F*(A-B) := by dsimp [A,B,C,D]; ring
  change (3*F)^2*(∏ j : I, norm t (b j))=t^2*norm E F*eisenstein C D
  rw [reduced,show norm E F=eisenstein E (-F) by unfold norm eisenstein; ring,
    mul_assoc (t^2),norm_mul,one,two]
  unfold eisenstein
  ring

/-- After taking all nine face comparisons, the primitive parity norm
occurs cubed, with the indicated explicit remaining quadratic factors. -/
theorem resultant {R : Type*} [CommRing R] (a b : I → R)
    (prod : prod3 a=prod3 b) (cube : sum3 (fun i => (a i)^3)=sum3 (fun i => (b i)^3)) :
    (3*sum3 b)^6*(∏ i : I, ∏ j : I, norm (a i) (b j)) =
      (prod3 a)^2*(norm (sum3 a) (sum3 b))^3*(∏ i : I, auxiliary a b (a i)) := by
  have h := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => face_factor a b prod cube i)
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←pow_mul,show 2*3=6 by decide,Finset.prod_pow,Fin.prod_univ_three,prod3,mul_assoc]
    using h

theorem norm_coprime_left {E F : ℤ} (co : IsCoprime E F) : IsCoprime E (norm E F) := by
  obtain ⟨a,b,h⟩ := co.pow_right (n:=2)
  refine ⟨a-b*(E+F),b,?_⟩
  unfold norm
  linear_combination h

theorem norm_det_gcd {E F : ℤ} (co : IsCoprime E F) :
    (Int.gcd (norm E F) (E-F):ℤ) ∣ 3 := by
  let d : ℤ := Int.gcd (norm E F) (E-F)
  have dn : d∣norm E F := Int.gcd_dvd_left .. 
  have dd : d∣E-F := Int.gcd_dvd_right ..
  have h : d∣3*E^2 := by
    have eq : 3*E^2=norm E F+(E-F)*(2*E+F) := by unfold norm; ring
    rw [eq]
    exact dvd_add dn (dvd_mul_of_dvd_left dd _)
  have rel := ((norm_coprime_left co).symm.pow_right (n:=2)).of_isCoprime_of_dvd_left dn
  exact rel.dvd_of_dvd_mul_right h

/-- Cancels the square of the gcd of the two parity sums. The modulus m
may be the complete part of the resulting norm away from 3. -/
theorem primitive_norm_power {E F g m P R A : ℤ} (gn : g≠0)
    (cop : IsCoprime E F) (m3 : IsCoprime m 3) (mn : m∣norm E F)
    (h : (3*(g*F))^6*R=P^2*(norm (g*E) (g*F))^3*A) : m^3∣R := by
  have norm_scale : norm (g*E) (g*F)=g^2*norm E F := by unfold norm; ring
  have eq : (3*F)^6*R=P^2*(norm E F)^3*A := by
    apply mul_left_cancel₀ (pow_ne_zero 6 gn)
    rw [norm_scale] at h
    linear_combination h
  have d : m^3∣(3*F)^6*R := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd mn 3) _) _
  have fcop : IsCoprime m F := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ mn
    exact (by simpa only [norm,mul_comm,add_assoc,add_comm,add_left_comm] using
      (norm_coprime_left cop.symm).symm)
  exact ((m3.mul_right fcop).pow (m:=3) (n:=6)).dvd_of_dvd_mul_left d

#print axioms hesse_elimination
#print axioms face_factor
#print axioms resultant
#print axioms norm_det_gcd
#print axioms primitive_norm_power



def evenPerm (i : I) : Perm := Equiv.addRight i
def oddPerm : I → Perm := ![Equiv.swap 1 2,Equiv.swap 0 1,Equiv.swap 0 2]

def evenScore (g : Grid ℤ) (i : I) : ℤ := projectiveCoordinate g (evenPerm i)
def oddScore (g : Grid ℤ) (i : I) : ℤ := projectiveCoordinate g (oddPerm i)
def scoreNorm (g : Grid ℤ) : ℤ := norm (sum3 (evenScore g)) (sum3 (oddScore g))

private def rawEven (g : Grid ℤ) : I → ℤ :=
  ![g 0 0*g 1 1*g 2 2,g 0 1*g 1 2*g 2 0,g 0 2*g 1 0*g 2 1]

private def rawOdd (g : Grid ℤ) : I → ℤ :=
  ![g 0 0*g 1 2*g 2 1,g 0 1*g 1 0*g 2 2,g 0 2*g 1 1*g 2 0]

private theorem rawEven_zero (g : Grid ℤ) : rawEven g 0=g 0 0*g 1 1*g 2 2 := rfl
private theorem rawEven_one (g : Grid ℤ) : rawEven g 1=g 0 1*g 1 2*g 2 0 := rfl
private theorem rawEven_two (g : Grid ℤ) : rawEven g 2=g 0 2*g 1 0*g 2 1 := rfl
private theorem rawOdd_zero (g : Grid ℤ) : rawOdd g 0=g 0 0*g 1 2*g 2 1 := rfl
private theorem rawOdd_one (g : Grid ℤ) : rawOdd g 1=g 0 1*g 1 0*g 2 2 := rfl
private theorem rawOdd_two (g : Grid ℤ) : rawOdd g 2=g 0 2*g 1 1*g 2 0 := rfl

private theorem raw_scores (g : Grid ℤ) :
    (∀ i, (transversalContent g:ℤ)*evenScore g i=rawEven g i) ∧
    (∀ i, (transversalContent g:ℤ)*oddScore g i=rawOdd g i) := by
  have scale (σ : Perm) :
      (transversalContent g:ℤ)*projectiveCoordinate g σ=transProd g σ := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (content_dvd _ _)
  constructor
  · intro i
    rw [evenScore,scale]
    fin_cases i <;> rfl
  · intro i
    rw [oddScore,scale]
    fin_cases i <;> rfl

theorem grid_equations {g : Grid ℤ} (hg : g∈candidates) :
    prod3 (evenScore g)=prod3 (oddScore g) ∧
    sum3 (fun i => (evenScore g i)^3)=sum3 (fun i => (oddScore g i)^3) := by
  let H : ℤ := transversalContent g
  have hn : H^3≠0 := (pow_pos (content_pos hg.1.2.1) 3).ne'
  obtain ⟨a,b⟩ := raw_scores g
  constructor
  · apply mul_left_cancel₀ hn
    calc
      _ = prod3 (rawEven g) := by unfold prod3; rw [←a 0,←a 1,←a 2]; ring
      _ = prod3 (rawOdd g) := by
        simp only [prod3,rawEven_zero,rawEven_one,rawEven_two,
          rawOdd_zero,rawOdd_one,rawOdd_two]; ring
      _ = _ := by unfold prod3; rw [←b 0,←b 1,←b 2]; ring
  · apply mul_left_cancel₀ hn
    calc
      _ = sum3 (fun i => (rawEven g i)^3) := by
        dsimp only [sum3]; rw [←a 0,←a 1,←a 2]; ring
      _ = sum3 (fun i => (rawOdd g i)^3) := by
        simpa [sum3,rawEven,rawOdd,WholeSquareCyclicGrowth.a,WholeSquareCyclicGrowth.b,
          WholeSquareCyclicGrowth.c,WholeSquareCyclicGrowth.x,WholeSquareCyclicGrowth.y,
          WholeSquareCyclicGrowth.z,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid,
          add_comm,add_assoc,add_left_comm,mul_comm,mul_assoc,mul_left_comm]
          using WholeSquareCyclicGrowth.cube_balance hg.1
      _ = _ := by
        dsimp only [sum3]; rw [←b 0,←b 1,←b 2]; ring

open WholeSquareFaceNormCofactor (faceNorm diag anti)

private theorem pair_face (g : Grid ℤ) (i j : I) :
    rawEven g (j-i)=g i j*diag g i j ∧ rawOdd g (j+i)=g i j*anti g i j := by
  rcases WholeSquareCubicSlopeDet.three_cases i with rfl|rfl|rfl <;>
    rcases WholeSquareCubicSlopeDet.three_cases j with rfl|rfl|rfl <;>
    simp only [diag,anti,next_zero,next_one,next_two,prev_zero,prev_one,prev_two]
  all_goals constructor
  all_goals first
    | change g 0 0*g 1 1*g 2 2 = _; ac_rfl
    | change g 0 1*g 1 2*g 2 0 = _; ac_rfl
    | change g 0 2*g 1 0*g 2 1 = _; ac_rfl
    | change g 0 0*g 1 2*g 2 1 = _; ac_rfl
    | change g 0 1*g 1 0*g 2 2 = _; ac_rfl
    | change g 0 2*g 1 1*g 2 0 = _; ac_rfl

/-- Each pair of opposite parity transversals has a unique shared
pivot, and its quadratic factor is that face norm times the pivot square. -/
theorem grid_face (g : Grid ℤ) (i j : I) :
    (transversalContent g:ℤ)^2*norm (evenScore g (j-i)) (oddScore g (j+i)) =
      (g i j)^2*faceNorm g i j := by
  obtain ⟨a,b⟩ := raw_scores g
  have e := pair_face g i j
  calc
    _ = norm (rawEven g (j-i)) (rawOdd g (j+i)) := by rw [←a,←b]; unfold norm; ring
    _ = _ := by rw [e.1,e.2]; unfold norm faceNorm WholeSquareUncreditedGapNorm.quad; ring

private noncomputable def pairs : (I × I) ≃ (I × I) :=
  Equiv.ofBijective (fun x => (x.2-x.1,x.2+x.1)) (by decide +kernel)

def gridFaceProduct (g : Grid ℤ) : ℤ := ∏ i : I, ∏ j : I, faceNorm g i j

private theorem grid_face_product {g : Grid ℤ} (hg : g∈candidates) :
    (transversalContent g:ℤ)^12*(∏ i : I, ∏ j : I, norm (evenScore g i) (oddScore g j)) =
      (prod3 (evenScore g))^2*gridFaceProduct g := by
  let H : ℤ := transversalContent g
  have hp : 0<H := content_pos hg.1.2.1
  let Q : I×I → ℤ := fun x => norm (evenScore g x.1) (oddScore g x.2)
  have f : (∏ x : I×I, Q (pairs x))=(∏ x : I×I, Q x) := pairs.prod_comp Q
  have e := Finset.prod_congr (s₁:=Finset.univ) rfl
    (fun x : I×I => fun _ => grid_face g x.1 x.2)
  change (∏ x : I×I, H^2*Q (pairs x))=(∏ x : I×I, (g x.1 x.2)^2*faceNorm g x.1 x.2) at e
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    show Fintype.card (I×I)=9 by decide,←pow_mul,show 2*9=18 by decide,f] at e
  have rootProduct : (∏ x : I×I, g x.1 x.2)=H^3*prod3 (evenScore g) := by
    obtain ⟨a,_⟩ := raw_scores g
    calc
      _ = prod3 (rawEven g) := by
        simp only [Fintype.prod_prod_type,Fin.prod_univ_three,prod3,rawEven_zero,rawEven_one,rawEven_two]
        ring
      _ = _ := by rw [prod3,←a 0,←a 1,←a 2]; unfold prod3; ring
  rw [Finset.prod_pow,rootProduct] at e
  simp only [Fintype.prod_prod_type] at e
  change H^18*(∏ i : I, ∏ j : I, norm (evenScore g i) (oddScore g j)) =
    (H^3*prod3 (evenScore g))^2*gridFaceProduct g at e
  apply mul_left_cancel₀ (pow_pos hp 6).ne'
  linear_combination e

theorem grid_resultant {g : Grid ℤ} (hg : g∈candidates) :
    (3*sum3 (oddScore g))^6*gridFaceProduct g =
      (transversalContent g:ℤ)^12*(scoreNorm g)^3*
        (∏ i : I, auxiliary (evenScore g) (oddScore g) (evenScore g i)) := by
  obtain ⟨p,c⟩ := grid_equations hg
  have h := resultant (evenScore g) (oddScore g) p c
  have e := grid_face_product hg
  have pp : 0<prod3 (evenScore g) := by
    obtain ⟨a,_⟩ := raw_scores g
    have d (i : I) : 0<evenScore g i := by
      have ep : 0<rawEven g i := by
        fin_cases i
        · exact mul_pos (mul_pos (hg.1.2.1 0 0) (hg.1.2.1 1 1)) (hg.1.2.1 2 2)
        · exact mul_pos (mul_pos (hg.1.2.1 0 1) (hg.1.2.1 1 2)) (hg.1.2.1 2 0)
        · exact mul_pos (mul_pos (hg.1.2.1 0 2) (hg.1.2.1 1 0)) (hg.1.2.1 2 1)
      exact pos_of_mul_pos_right (a i ▸ ep) (content_pos hg.1.2.1).le
    exact mul_pos (mul_pos (d 0) (d 1)) (d 2)
  apply mul_left_cancel₀ (pow_pos pp 2).ne'
  unfold scoreNorm
  linear_combination -(3*sum3 (oddScore g))^6*e + (transversalContent g:ℤ)^12*h

/-- The projective score norm differs from the original carrier by the
square of the full transversal gcd. -/
theorem carrier_projective (g : Grid ℤ) :
    WholeSquareSexticPhaseNorm.carrier g=(transversalContent g:ℤ)^2*scoreNorm g := by
  obtain ⟨a,b⟩ := raw_scores g
  have E : WholeSquareSexticPhaseNorm.even g=(transversalContent g:ℤ)*sum3 (evenScore g) := by
    change sum3 (rawEven g)=_
    rw [sum3,←a 0,←a 1,←a 2]
    unfold sum3
    ring
  have F : WholeSquareSexticPhaseNorm.odd g=(transversalContent g:ℤ)*sum3 (oddScore g) := by
    change sum3 (rawOdd g)=_
    rw [sum3,←b 0,←b 1,←b 2]
    unfold sum3
    ring
  unfold WholeSquareSexticPhaseNorm.carrier scoreNorm norm
  rw [E,F]
  ring

theorem det_projective (g : Grid ℤ) :
    (Matrix.of g).det=(transversalContent g:ℤ)*(sum3 (evenScore g)-sum3 (oddScore g)) := by
  obtain ⟨a,b⟩ := raw_scores g
  rw [Matrix.det_fin_three]
  unfold sum3
  calc
    _ = (rawEven g 0+rawEven g 1+rawEven g 2)-(rawOdd g 0+rawOdd g 1+rawOdd g 2) := by
      simp only [Matrix.of_apply,rawEven_zero,rawEven_one,rawEven_two,rawOdd_zero,rawOdd_one,rawOdd_two]
      ring
    _ = _ := by rw [←a 0,←a 1,←a 2,←b 0,←b 1,←b 2]; ring

theorem norm_height {k u v F : ℝ} (kp : 0<k) (up : 0<u)
    (vp : 0<v) (vF : v<F) (FE : F<k+u+v) :
    3*v^2 < norm (k+u+v) F ∧ norm (k+u+v) F < 3*(k+u+v)^2 := by
  have q (x y : ℝ) (xp : 0<x) (xy : x<y) : x^2<y^2 :=
    pow_lt_pow_left₀ xy xp.le (by decide : (2:ℕ)≠0)
  have vE : v<k+u+v := by linarith
  have prod : v*v<(k+u+v)*F := mul_lt_mul vE vF.le vp (by positivity)
  have prod₂ : (k+u+v)*F<(k+u+v)*(k+u+v) :=
    mul_lt_mul_of_pos_left FE (by positivity)
  unfold norm
  exact ⟨by nlinarith only [q v _ vp vE,q v F vp vF,prod],
    by nlinarith only [q F _ (vp.trans vF) FE,prod₂]⟩

theorem grid_norm_power {g : Grid ℤ} (hg : g∈candidates) {d e f m : ℤ}
    (dn : d≠0) (co : IsCoprime e f)
    (E : sum3 (evenScore g)=d*e) (F : sum3 (oddScore g)=d*f)
    (m3 : IsCoprime m 3) (mn : m∣norm e f) :
    m^3∣gridFaceProduct g := by
  have h := grid_resultant hg
  unfold scoreNorm at h
  rw [E,F] at h
  apply primitive_norm_power dn co m3 mn (P:=(transversalContent g:ℤ)^6)
  simpa only [←pow_mul,show 6*2=12 by decide] using h

theorem phase_coefficient {R : Type*} [CommRing R] (z : R) (hz : z^2+z+1=0)
    {E F U V : R} (h : (E-F)*norm E F=3*(E*U-F*V)) :
    3*z*F*(z^2*V-U)=(E-z*F)*(3*U-(E-F)*(E-z^2*F)) := by
  have z3 : z^3=1 := by linear_combination (z-1)*hz
  have factor : (E-z*F)*(E-z^2*F)=norm E F := by
    unfold norm
    linear_combination -E*F*hz+F^2*z3
  calc
    _ = (E-z*F)*(3*U)-3*(E*U-F*V) := by linear_combination 3*F*V*z3
    _ = _ := by rw [←h,←factor]; ring

theorem face_product_gap {g : Grid ℤ} (hg : g∈candidates) :
    gridFaceProduct g ∣ (SixGaps.gapProduct g)^3 := by
  have pair (i j : I) : faceNorm g i j ∣ WholeSquareFaceNormJoint.omitted g i j := by
    refine ⟨-WholeSquareFaceNormCofactor.cof g i j,?_⟩
    unfold WholeSquareFaceNormJoint.omitted
    linear_combination WholeSquareFaceNormCofactor.cof_norm hg.1 i j
  have eq : (∏ i : I, ∏ j : I, WholeSquareFaceNormJoint.omitted g i j) =
      (SixGaps.gapProduct g)^3 := by
    rw [←WholeSquareFaceNormJoint.omitted_times_gapBlock g 0 0]
    simp only [Fin.prod_univ_three,WholeSquareFaceNormJoint.omitted,WholeSquareFaceNormJoint.gapBlock,
      next_zero,prev_zero]
    ring
  rw [←eq]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  exact pair i j

/-- The axis product retains the full projective scaling and the primitive
parity norm, up to the displayed multiplier from the opposite sum. -/
theorem grid_axis_budget {g : Grid ℤ} (hg : g∈candidates) {d e f : ℤ}
    (dn : d≠0) (E : sum3 (evenScore g)=d*e) (F : sum3 (oddScore g)=d*f) :
    (transversalContent g:ℤ)^4*norm e f ∣ (3*f)^2*SixGaps.gapProduct g := by
  let H : ℤ := transversalContent g
  let A := ∏ i : I, auxiliary (evenScore g) (oddScore g) (evenScore g i)
  have eq : (3*f)^6*gridFaceProduct g=H^12*(norm e f)^3*A := by
    have h := grid_resultant hg
    unfold scoreNorm at h
    rw [E,F,show norm (d*e) (d*f)=d^2*norm e f by unfold norm; ring] at h
    change (3*(d*f))^6*gridFaceProduct g=H^12*(d^2*norm e f)^3*A at h
    apply mul_left_cancel₀ (pow_ne_zero 6 dn)
    linear_combination h
  have dv : (H^4*norm e f)^3 ∣ (3*f)^6*gridFaceProduct g := by
    refine ⟨A,?_⟩
    rw [eq]
    ring
  apply (Int.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
  have axis : ((3*f)^2*SixGaps.gapProduct g)^3=(3*f)^6*(SixGaps.gapProduct g)^3 := by ring
  rw [axis]
  exact dv.trans (mul_dvd_mul (dvd_refl _) (face_product_gap hg))

abbrev chartOverlap (g : Grid ℤ) := WholeSquarePrimitiveTransversalCharts.overlapProduct g

def residualGrid (g : Grid ℤ) : Grid ℤ :=
  fun i j => WholeSquarePhysicalScale.crossGcd g i j

/-- This removes the chart gcd from the carrier built from residual cells. -/
theorem residual_carrier {g : Grid ℤ} (hg : g∈candidates) :
    WholeSquareSexticPhaseNorm.carrier (residualGrid g)=(chartOverlap g:ℤ)^2*scoreNorm g := by
  let C : ℤ := WholeSquareProjectiveCellFactors.scales g
  let L : ℤ := chartOverlap g
  have H : (transversalContent g:ℤ)=C*L := by
    rw [WholeSquareProjectiveCellFactors.exact_content hg,
      WholeSquarePrimitiveTransversalCharts.remaining_content hg]
    push_cast
    rfl
  have Cp : 0<C := pos_of_mul_pos_left (H ▸ content_pos hg.1.2.1)
    (by change 0 ≤ (chartOverlap g:ℤ); positivity)
  have cell (i j : I) :
      g i j = (WholeSquarePhysicalScale.rowScale g i:ℤ)*
        (WholeSquarePhysicalScale.colScale g j:ℤ)*residualGrid g i j := by
    have h := congrArg (fun n : ℕ => (n:ℤ))
      (WholeSquarePhysicalScale.cell_factors hg.1 hg.2 i j)
    simpa only [Int.natCast_natAbs,abs_of_pos (hg.1.2.1 i j),Nat.cast_mul,residualGrid] using h
  have exactC : (∏ i : I, (WholeSquarePhysicalScale.rowScale g i:ℤ))*
      (∏ j : I, (WholeSquarePhysicalScale.colScale g j:ℤ))=C := by
    simp only [C,WholeSquareProjectiveCellFactors.scales,Nat.cast_mul,Nat.cast_prod]
  have h := WholeSquareSexticPhaseNorm.carrier_factors g (residualGrid g) _ _ cell
  rw [exactC,carrier_projective,H] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 Cp.ne')
  change C^2*WholeSquareSexticPhaseNorm.carrier (residualGrid g)=C^2*(L^2*scoreNorm g)
  linear_combination -h

theorem residual_credit {g : Grid ℤ} (hg : g∈candidates) {J : ℤ}
    (co : IsCoprime J (chartOverlap g:ℤ))
    (h : J^3∣WholeSquareSexticPhaseNorm.carrier (residualGrid g)) : J^3∣scoreNorm g := by
  rw [residual_carrier hg] at h
  exact (co.pow (m:=3) (n:=2)).dvd_of_dvd_mul_left h

theorem residual_transversal {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) :
    transProd (residualGrid g) σ=(chartOverlap g:ℤ)*projectiveCoordinate g σ := by
  let C := WholeSquareProjectiveCellFactors.cells g σ
  have dv : chartOverlap g∣C := by
    change WholeSquarePrimitiveTransversalCharts.overlapProduct g ∣
      WholeSquareProjectiveCellFactors.cells g σ
    rw [←WholeSquarePrimitiveTransversalCharts.remaining_content hg]
    exact Finset.gcd_dvd (Finset.mem_univ σ)
  have e : transProd (residualGrid g) σ=(C:ℤ) := by
    simp only [C,WholeSquareProjectiveCellFactors.cells,transProd,residualGrid,
      Fin.prod_univ_three,Nat.cast_mul]
  rw [e,WholeSquarePrimitiveTransversalCharts.coordinate hg]
  exact_mod_cast (Nat.mul_div_cancel' dv).symm

theorem overlap_coprime_of_other_units {g : Grid ℤ} (hg : g∈candidates) (J : ℕ)
    (units : ∀ p : ℕ, p.Prime → p∣J →
      (∃ i : I, ∀ r j, r≠i → ¬p∣WholeSquarePhysicalScale.crossGcd g r j) ∨
      (∃ j : I, ∀ i c, c≠j → ¬p∣WholeSquarePhysicalScale.crossGcd g i c)) :
    J.Coprime (chartOverlap g) := by
  apply Nat.coprime_of_dvd
  intro p hp pJ pL
  change p∣∏ x : I×I, WholeSquareNineCornerCharts.overlap g x.1 x.2 at pL
  obtain ⟨x,_,px⟩ := (hp.prime.dvd_finsetProd_iff _).mp pL
  rw [←WholeSquareResidualCornerCharts.chart_eq_overlap hg.1 hg.2] at px
  have d := (WholeSquareResidualMatching.chart_dvd_iff _ _ _ _).mp px
  have chooseTwo : ∀ i j : I, ∃ r : I, r≠i ∧ r≠j := by decide
  rcases units p hp pJ with ⟨i,u⟩ | ⟨j,u⟩
  · obtain ⟨r,r₁,r₂⟩ := chooseTwo x.1 i
    obtain ⟨c,c₁⟩ := exists_ne x.2
    exact u r c r₂ (d r c r₁ c₁)
  · obtain ⟨c,c₁,c₂⟩ := chooseTwo x.2 j
    obtain ⟨r,r₁⟩ := exists_ne x.1
    exact u r c c₂ (d r c r₁ c₁)

theorem combined_norm_budget {g : Grid ℤ} (hg : g∈candidates) {J : ℤ}
    (credit : J^3∣scoreNorm g) :
    J^3*(transversalContent g:ℤ)^2 ≤ 27*(g 2 2)^6 := by
  have mx (i j : I) : g i j≤g 2 2 :=
    ((hg.1.2.2.1 i).monotone (Fin.le_last j)).trans
      ((hg.1.2.2.2.1 2).monotone (Fin.le_last i))
  obtain ⟨pos,cap⟩ := WholeSquareSexticPhaseNorm.carrier_height g hg.1.2.1 mx
  have dv : J^3*(transversalContent g:ℤ)^2∣WholeSquareSexticPhaseNorm.carrier g := by
    rw [carrier_projective,mul_comm ((transversalContent g:ℤ)^2)]
    exact mul_dvd_mul credit dvd_rfl
  exact (Int.le_of_dvd pos dv).trans cap

#print axioms grid_equations
#print axioms grid_face
#print axioms grid_resultant
#print axioms carrier_projective
#print axioms det_projective
#print axioms norm_height
#print axioms grid_norm_power
#print axioms phase_coefficient
#print axioms face_product_gap
#print axioms grid_axis_budget
#print axioms residual_carrier
#print axioms residual_credit
#print axioms residual_transversal
#print axioms overlap_coprime_of_other_units
#print axioms combined_norm_budget


end OMA.SemiMagicCubes.WholeSquareHessePhaseResultant
