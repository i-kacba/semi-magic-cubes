import WholeSquarePivotWeight
import WholeSquareIdentitySteps

/-! Two normalized outer-arm comparisons. An integral determinant either
charges their coefficient heights, or vanishes and transfers an integral
cube gap to the lower rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareArmDeterminant

open ResearchClaims WholeSquarePhysicalTransversalBridge WholeSquareProjectiveTransversalGrowth
open WholeSquareSexticHeightFloor (smallerArm largerArm lowerMiddle arm_interval)

def pairScale (x y : ℤ) : ℤ := Int.gcd x y
def primitiveHeight (x y : ℤ) := max (x/pairScale x y) (y/pairScale x y)
def upperHeight (g : Grid ℤ) := primitiveHeight (f g) (i g)
def outerHeight (g : Grid ℤ) := primitiveHeight (e g) (h g)

def armDet (g : Grid ℤ) : ℤ :=
  (f g/pairScale (f g) (i g))*(h g/pairScale (e g) (h g))-
    (e g/pairScale (e g) (h g))*(i g/pairScale (f g) (i g))

private theorem pair_factors {x y : ℤ} (xp : 0 < x) (yp : 0 < y) :
    0 < pairScale x y ∧
      pairScale x y*(x/pairScale x y)=x ∧ pairScale x y*(y/pairScale x y)=y ∧
      0 < x/pairScale x y ∧ 0 < y/pairScale x y := by
  have gp : 0 < pairScale x y := by
    change 0 < (Int.gcd x y:ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left y xp.ne'
  have a : pairScale x y*(x/pairScale x y)=x := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have b : pairScale x y*(y/pairScale x y)=y := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have ap : 0 < pairScale x y*(x/pairScale x y) := by rwa [a]
  have bp : 0 < pairScale x y*(y/pairScale x y) := by rwa [b]
  exact ⟨gp,a,b,pos_of_mul_pos_right ap gp.le,pos_of_mul_pos_right bp gp.le⟩

theorem separation_at_both_rectangles {g : Grid ℤ} (hg : SortedRootGrid g) :
    a g*(adjacentMin g:ℤ) ≤ (score g 1:ℤ)*lowerMiddle g ∧
      d g*(adjacentMin g:ℤ) ≤ (score g 1:ℤ)*smallerArm g := by
  open WholeSquareProjectiveTransversalSeparation in
  have sep := (separation_window hg).1
  have l : (adjacentMin g:ℚ) ≤ (score g 1:ℚ)*WholeSquareProjectiveTransversalSeparation.leftSeparation g :=
    sep.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have r : (adjacentMin g:ℚ) ≤ (score g 1:ℚ)*WholeSquareProjectiveTransversalSeparation.rightSeparation g :=
    sep.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have a0 : (0:ℚ) < g 0 0 := by exact_mod_cast hg.2.1 0 0
  have d0 : (0:ℚ) < g 1 1 := by exact_mod_cast hg.2.1 1 1
  unfold WholeSquareProjectiveTransversalSeparation.leftSeparation at l
  unfold WholeSquareProjectiveTransversalSeparation.rightSeparation at r
  rw [←mul_div_assoc,le_div_iff₀ a0] at l
  rw [←mul_div_assoc,le_div_iff₀ d0] at r
  constructor
  · have s : ((adjacentMin g:ℤ):ℚ)*(a g:ℚ) ≤ ((score g 1:ℤ):ℚ)*(lowerMiddle g:ℚ) := by
      simpa only [a,lowerMiddle,Int.cast_min,Int.cast_natCast] using l
    rw [mul_comm (a g)]
    exact_mod_cast s
  · have s : ((adjacentMin g:ℤ):ℚ)*(d g:ℚ) ≤ ((score g 1:ℤ):ℚ)*(smallerArm g:ℚ) := by
      simpa only [d,smallerArm,Int.cast_min,Int.cast_natCast] using r
    rw [mul_comm (d g)]
    exact_mod_cast s

private theorem relative_chord {x y m U : ℤ} (xp : 0 < x) (xy : x < y)
    (up : 0 < U) (uy : U ≤ y) (eq : y^3-x^3 < m^3) :
    U^3*(y-x) < m^3*y := by
  have gap := (WholeSquareFarArmSteps.gap_bounds xp xy).1
  have h := mul_lt_mul_of_pos_right (gap.trans eq) (xp.trans xy)
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ up.le uy 3) (sub_pos.mpr xy).le
  have r : y^3*(y-x) < m^3*y := by linear_combination (norm := (ring_nf; omega)) h
  exact l.trans_lt r

theorem normalized_two_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    smallerArm g^3*(f g-e g) < d g^3*f g ∧
      smallerArm g^3*(i g-h g) < d g^3*i g := by
  have up : 0 < smallerArm g := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have ep : e g < f g := hg.2.2.2.1 2 (by decide : (0:Fin 3)<1)
  have hp : h g < i g := hg.2.2.1 2 (by decide : (0:Fin 3)<1)
  have cd : c g < d g := hg.2.2.1 1 (by decide : (0:Fin 3)<1)
  have bd : b g < d g := hg.2.2.2.1 1 (by decide : (0:Fin 3)<1)
  have cb := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ac := (physical_cubes hg).2.2.2.1
  have ab := (physical_cubes hg).2.2.2.2
  have a3 := pow_pos (hg.2.1 0 0) 3
  exact ⟨relative_chord (hg.2.1 0 2) ep up (min_le_left _ _)
      (by linarith only [ac,cb cd,a3]),
    relative_chord (hg.2.1 2 0) hp up (min_le_right _ _)
      (by linarith only [ab,cb bd,a3])⟩

theorem determinant_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    |armDet g| * (adjacentMin g:ℤ)^3 <
      (score g 1:ℤ)^3*(|armDet g|+upperHeight g*outerHeight g) := by
  let U := smallerArm g
  let D := d g
  let K : ℤ := score g 1
  let S : ℤ := adjacentMin g
  let M := |armDet g|
  let P := upperHeight g
  let Q := outerHeight g
  let x := pairScale (f g) (i g)
  let y := pairScale (e g) (h g)
  let f₀ := f g/x
  let i₀ := i g/x
  let e₀ := e g/y
  let h₀ := h g/y
  obtain ⟨xp,xf,xi,fp,ip⟩ := pair_factors (hg.2.1 1 2) (hg.2.1 2 1)
  obtain ⟨yp,ye,yh,ep,hp⟩ := pair_factors (hg.2.1 0 2) (hg.2.1 2 0)
  have up : 0 < U := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have dp : 0 < D := hg.2.1 1 1
  have du : D < U := (arm_interval hg).2.2.1
  have sp : 0 < S := by
    change 0 < (adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have gap : 0 < U^3-D^3 := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) du)
  obtain ⟨u,v⟩ := normalized_two_steps hg
  change U^3*(f g-e g) < D^3*f g at u
  change U^3*(i g-h g) < D^3*i g at v
  have upos : 0 ≤ U^3*(f g-e g)*i g :=
    mul_nonneg (mul_nonneg (pow_nonneg up.le 3) (sub_nonneg.mpr
      (hg.2.2.2.1 2 (by decide : (0:Fin 3)<1)).le)) (hg.2.1 2 1).le
  have vpos : 0 ≤ U^3*(i g-h g)*f g :=
    mul_nonneg (mul_nonneg (pow_nonneg up.le 3) (sub_nonneg.mpr
      (hg.2.2.1 2 (by decide : (0:Fin 3)<1)).le)) (hg.2.1 1 2).le
  have a : U^3 * |f g*h g-e g*i g| < D^3*(f g*i g) := by
    rw [←abs_of_nonneg (pow_nonneg up.le 3),←abs_mul]
    apply abs_lt.mpr
    constructor
    · nlinarith only [mul_lt_mul_of_pos_right v (hg.2.1 1 2),upos]
    · nlinarith only [mul_lt_mul_of_pos_right u (hg.2.1 2 1),vpos]
  have b : (U^3-D^3)*(f g*i g) < U^3*(f g*h g) := by
    have t := mul_lt_mul_of_pos_left v (hg.2.1 1 2)
    nlinarith only [t]
  have c : (U^3-D^3) * |f g*h g-e g*i g| < D^3*(f g*h g) := by
    apply (mul_lt_mul_iff_left₀ (pow_pos up 3)).mp
    have a' := mul_lt_mul_of_pos_left a gap
    have b' := mul_lt_mul_of_pos_left b (pow_pos dp 3)
    linear_combination (norm := (ring_nf; omega)) a'+b'
  have xf' : x*f₀=f g := xf
  have xi' : x*i₀=i g := xi
  have ye' : y*e₀=e g := ye
  have yh' : y*h₀=h g := yh
  have md : |f g*h g-e g*i g|=x*y*M := by
    rw [←xf',←xi',←ye',←yh',show (x*f₀)*(y*h₀)-(y*e₀)*(x*i₀)=
      (x*y)*(f₀*h₀-e₀*i₀) by ring,abs_mul,abs_of_pos (mul_pos xp yp)]
    rfl
  have reduced : (U^3-D^3)*M < D^3*(P*Q) := by
    have p : f₀ ≤ P := le_max_left _ _
    have q : h₀ ≤ Q := le_max_right _ _
    have e : f g*h g ≤ x*y*(P*Q) := by
      rw [←xf',←yh',show (x*f₀)*(y*h₀)=x*y*(f₀*h₀) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul p q hp.le (fp.le.trans p)) (mul_pos xp yp).le
    rw [md] at c
    have xy : 0 < x*y := mul_pos xp yp
    apply (mul_lt_mul_iff_left₀ xy).mp
    have h := c.trans_le (mul_le_mul_of_nonneg_left e (pow_nonneg dp.le 3))
    linear_combination (norm := (ring_nf; omega)) h
  have factor : U^3*M < D^3*(M+P*Q) := by nlinarith only [reduced]
  have le := pow_le_pow_left₀ (mul_pos dp sp).le (separation_at_both_rectangles hg).2 3
  change (D*S)^3 ≤ (K*U)^3 at le
  have x₁ := mul_lt_mul_of_pos_right factor (pow_pos sp 3)
  have x₂ := mul_le_mul_of_nonneg_right le
    (add_nonneg (abs_nonneg _) (mul_nonneg
      (fp.le.trans (le_max_left _ _)) (hp.le.trans (le_max_right _ _))) : 0 ≤ M+P*Q)
  change M*S^3 < K^3*(M+P*Q)
  apply (mul_lt_mul_iff_left₀ (pow_pos up 3)).mp
  linear_combination (norm := (ring_nf; omega)) x₁+x₂

theorem nonparallel_budget {g : Grid ℤ} (hg : SortedRootGrid g) (nonzero : armDet g≠0) :
    (adjacentMin g:ℤ)^3 < (score g 1:ℤ)^3*(1+upperHeight g*outerHeight g) := by
  have one : 1 ≤ |armDet g| := by
    have pos := abs_pos.mpr nonzero
    omega
  have klt : (score g 1:ℤ) < (adjacentMin g:ℤ) := by exact_mod_cast (adjacent_minimum hg).1
  have kp : 0 ≤ (score g 1:ℤ) := Int.natCast_nonneg _
  have gap := sub_pos.mpr (pow_lt_pow_left₀ klt kp (by decide : 3≠0))
  have lo := le_mul_of_one_le_left gap.le one
  have hi := determinant_bound hg
  nlinarith only [lo,hi]

private theorem integer_cube_distance {x y : ℤ} (xp : 0 < x) (yp : 0 < y) (ne : x≠y) :
    (max x y)^2 < |x^3-y^3| := by
  rcases lt_or_gt_of_ne ne with xy|yx
  · have h := AxialSearch.square_lt_cube_gap xp xy
    rw [max_eq_right xy.le,abs_of_neg (by linarith only [h,sq_nonneg y] : x^3-y^3 < 0)]
    linarith only [h]
  · have h := AxialSearch.square_lt_cube_gap yp yx
    rw [max_eq_left yx.le,abs_of_pos (by linarith only [h,sq_nonneg x] : 0 < x^3-y^3)]
    exact h

theorem parallel_budget {g : Grid ℤ} (hg : SortedRootGrid g) (zero : armDet g=0) :
    lowerMiddle g^2 < upperHeight g*a g^3 ∧
      (adjacentMin g:ℤ)^4 < (score g 1:ℤ)^4*upperHeight g*smallerArm g := by
  let x := pairScale (f g) (i g)
  let y := pairScale (e g) (h g)
  let F := f g/x
  let I := i g/x
  let E := e g/y
  let H := h g/y
  let T := upperHeight g
  let L := lowerMiddle g
  let S : ℤ := adjacentMin g
  let K : ℤ := score g 1
  obtain ⟨_,xf,xi,fp,ip⟩ := pair_factors (hg.2.1 1 2) (hg.2.1 2 1)
  obtain ⟨_,ye,yh,_,_⟩ := pair_factors (hg.2.1 0 2) (hg.2.1 2 0)
  have xf' : x*F=f g := xf
  have xi' : x*I=i g := xi
  have ye' : y*E=e g := ye
  have yh' : y*H=h g := yh
  change F*H-E*I=0 at zero
  have p : I*f g=F*i g := by rw [←xf',←xi']; ring
  have q : I*e g=F*h g := by
    rw [←ye',←yh']
    linear_combination -y*zero
  have eq : (I*c g)^3-(F*b g)^3=(I^3-F^3)*a g^3 := by
    linear_combination -I^3*(physical_cubes hg).2.2.2.1+F^3*(physical_cubes hg).2.2.2.2+
      congrArg (fun v : ℤ => v^3) p-congrArg (fun v : ℤ => v^3) q
  have ap : 0 < a g := hg.2.1 0 0
  have lp : 0 < L := lt_min (hg.2.1 0 1) (hg.2.1 1 0)
  have tp : 0 < T := fp.trans_le (le_max_left _ _)
  have neq : I≠F := by
    intro eq
    have fi : f g=i g := by rw [←xf',←xi',eq]
    exact (by decide : (1:Fin 3)≠2) (hg.1 fi).1
  have cb := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ne : I*c g≠F*b g := by
    intro e
    rw [e,sub_self] at eq
    exact (mul_ne_zero (sub_ne_zero.mpr (fun z => neq (cb.injective z))) (pow_ne_zero _ ap.ne')) eq.symm
  have gap := integer_cube_distance (mul_pos ip (hg.2.1 1 0)) (mul_pos fp (hg.2.1 0 1)) ne
  have size : T*L ≤ max (I*c g) (F*b g) := by
    change (max F I)*L ≤ _
    rcases max_choice F I with s|s
    · rw [s]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) fp.le).trans (le_max_right _ _)
    · rw [s]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ip.le).trans (le_max_left _ _)
  have small : |I^3-F^3| < T^3 := by
    apply abs_lt.mpr
    have ic : I^3 ≤ T^3 := cb.monotone (le_max_right _ _)
    have fc : F^3 ≤ T^3 := cb.monotone (le_max_left _ _)
    exact ⟨by linarith only [fc,pow_pos ip 3],by linarith only [ic,pow_pos fp 3]⟩
  rw [eq,abs_mul,abs_of_pos (pow_pos ap 3)] at gap
  have h := (pow_le_pow_left₀ (mul_pos tp lp).le size 2).trans_lt
    (gap.trans (mul_lt_mul_of_pos_right small (pow_pos ap 3)))
  have out : L^2 < T*a g^3 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos tp 2)).mp
    linear_combination (norm := (ring_nf; omega)) h
  refine ⟨out,?_⟩
  have sp : 0 < S := by
    change 0 < (adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  obtain ⟨low,high⟩ := separation_at_both_rectangles hg
  change a g*S ≤ K*L at low
  change d g*S ≤ K*smallerArm g at high
  have lo := pow_le_pow_left₀ (mul_pos ap sp).le low 3
  have mixed : S^3 < T*K^3*L := by
    apply (mul_lt_mul_iff_left₀ (pow_pos lp 2)).mp
    have z := (mul_lt_mul_of_pos_right out (pow_pos sp 3)).trans_le
      (show (T*a g^3)*S^3 ≤ T*(K*L)^3 by
        calc _ = T*(a g*S)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left lo tp.le)
    linear_combination (norm := (ring_nf; omega)) z
  have ls : L*S ≤ K*smallerArm g := (mul_le_mul_of_nonneg_right (arm_interval hg).2.1.le sp.le).trans high
  have kp : 0 ≤ K := Int.natCast_nonneg _
  have z := mul_lt_mul_of_pos_right mixed sp
  have w := mul_le_mul_of_nonneg_left ls (mul_nonneg tp.le (pow_nonneg kp 3))
  change S^4 < K^4*T*smallerArm g
  linear_combination (norm := (ring_nf; omega)) z+w

/-- Eliminate Z in the complementary height region. The two branches use
different coefficient heights and differ by an exact integral determinant. -/
theorem fast_score_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {B : ℤ} (bp : 0 < B)
    (fast : Z g^2 ≤ B*(adjacentMin g:ℤ)^7) :
    (armDet g≠0 ∧ Z g^6 < B^3*(score g 1:ℤ)^21*(1+upperHeight g*outerHeight g)^7) ∨
      (armDet g=0 ∧ Z g^2 < B^8*(score g 1:ℤ)^56*upperHeight g^14) := by
  let S : ℤ := adjacentMin g
  let K : ℤ := score g 1
  let T := upperHeight g
  let z := Z g
  have sp : 0 < S := by
    change 0 < (adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have zp : 0 < z := hg.2.1 2 2
  have kp : 0 ≤ K := Int.natCast_nonneg _
  change z^2 ≤ B*S^7 at fast
  by_cases e : armDet g=0
  · refine Or.inr ⟨e,?_⟩
    have uz : smallerArm g ≤ z := (arm_interval hg).2.2.2.1.le
    obtain ⟨_,_,_,fp,_⟩ := pair_factors (hg.2.1 1 2) (hg.2.1 2 1)
    have tp : 0 < T := fp.trans_le (le_max_left _ _)
    have h : S^4 < K^4*T*z :=
      (parallel_budget hg e).2.trans_le (mul_le_mul_of_nonneg_left uz (by positivity))
    have h' := pow_lt_pow_left₀ h (pow_nonneg sp.le 4) (by decide : 2≠0)
    have lim : S^8 < (K^8*T^2*B)*S^7 := by
      calc
        S^8 = (S^4)^2 := by ring
        _ < (K^4*T*z)^2 := h'
        _ = (K^8*T^2)*z^2 := by ring
        _ ≤ _ := by
          rw [show (K^8*T^2*B)*S^7=(K^8*T^2)*(B*S^7) by ring]
          exact mul_le_mul_of_nonneg_left fast (by positivity)
    have s : S < K^8*T^2*B := by
      apply (mul_lt_mul_iff_left₀ (pow_pos sp 7)).mp
      linear_combination (norm := (ring_nf; omega)) lim
    calc
      _ ≤ B*S^7 := fast
      _ < B*(K^8*T^2*B)^7 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ s sp.le (by decide)) bp
      _ = _ := by change B*(K^8*T^2*B)^7=B^8*K^56*T^14; ring
  · refine Or.inl ⟨e,?_⟩
    let C := 1+upperHeight g*outerHeight g
    have h : S^3 < K^3*C := nonparallel_budget hg e
    have hh := pow_lt_pow_left₀ h (pow_nonneg sp.le 3) (by decide : 7≠0)
    have ff := pow_le_pow_left₀ (sq_nonneg z) fast 3
    calc
      z^6 = (z^2)^3 := by ring
      _ ≤ (B*S^7)^3 := ff
      _ = B^3*(S^3)^7 := by ring
      _ < B^3*(K^3*C)^7 := mul_lt_mul_of_pos_left hh (pow_pos bp 3)
      _ = _ := by change B^3*(K^3*C)^7=B^3*K^21*C^7; ring

/-- The two cube norm defects at the common largest root, with the
outer defect retaining both successive separations. -/
theorem two_cube_norms {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < f g^3+i g^3-Z g^3 ∧
      (f g^3+i g^3-Z g^3)*(adjacentMin g:ℤ)^3 ≤ (score g 1:ℤ)^3*smallerArm g^3 ∧
    0 < e g^3+h g^3-Z g^3 ∧
      (e g^3+h g^3-Z g^3)*(adjacentMin g:ℤ)^6 ≤ (score g 1:ℤ)^6*smallerArm g^3 := by
  let S : ℤ := adjacentMin g
  let K : ℤ := score g 1
  let U := smallerArm g
  let L := lowerMiddle g
  have sp : 0 < S := by
    change 0 < (adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have kp : 0 ≤ K := Int.natCast_nonneg _
  have ap : 0 < a g := hg.2.1 0 0
  have dp : 0 < d g := hg.2.1 1 1
  obtain ⟨low,high⟩ := separation_at_both_rectangles hg
  change a g*S ≤ K*L at low
  change d g*S ≤ K*U at high
  have dl : L ≤ d g := (arm_interval hg).2.1.le
  have q : a g*S^2 ≤ K^2*U := by
    have t := mul_le_mul_of_nonneg_right low sp.le
    have w := mul_le_mul_of_nonneg_right dl sp.le
    have z := mul_le_mul_of_nonneg_left (w.trans high) kp
    linear_combination (norm := (ring_nf; omega)) t+z
  have x := pow_le_pow_left₀ (mul_pos dp sp).le high 3
  have y := pow_le_pow_left₀ (mul_pos ap (pow_pos sp 2)).le q 3
  obtain ⟨_,u,v,_,_⟩ := physical_cubes hg
  have u' : f g^3+i g^3-Z g^3=d g^3 := by linear_combination -u
  have v' : e g^3+h g^3-Z g^3=a g^3 := by linear_combination -v
  rw [u',v']
  refine ⟨pow_pos dp 3,?_,pow_pos ap 3,?_⟩
  · change d g^3*S^3 ≤ K^3*U^3
    linear_combination (norm := (ring_nf; omega)) x
  · change a g^3*S^6 ≤ K^6*U^3
    linear_combination (norm := (ring_nf; omega)) y

/-- The two approximation denominators and their common numerator form
one primitive vector. The four missing roots are forced by additivity. -/
theorem primitive_approximation_vector {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (p : ℕ) (pp : p.Prime) :
    ¬ ((p:ℤ) ∣ Z g ∧ (p:ℤ) ∣ pairScale (f g) (i g) ∧ (p:ℤ) ∣ pairScale (e g) (h g)) := by
  rintro ⟨z,u,v⟩
  have f' := u.trans (Int.gcd_dvd_left (f g) (i g))
  have i' := u.trans (Int.gcd_dvd_right (f g) (i g))
  have e' := v.trans (Int.gcd_dvd_left (e g) (h g))
  have h' := v.trans (Int.gcd_dvd_right (e g) (h g))
  obtain ⟨_,di,ou,ver,hor⟩ := physical_cubes hg
  have d' : (p:ℤ) ∣ d g := by
    apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    rw [show d g^3=f g^3+i g^3-Z g^3 by linear_combination di]
    exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd f' 3) (pow_dvd_pow_of_dvd i' 3))
      (pow_dvd_pow_of_dvd z 3)
  have a' : (p:ℤ) ∣ a g := by
    apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    rw [show a g^3=e g^3+h g^3-Z g^3 by linear_combination ou]
    exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd e' 3) (pow_dvd_pow_of_dvd h' 3))
      (pow_dvd_pow_of_dvd z 3)
  have b' : (p:ℤ) ∣ b g := by
    apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    rw [show b g^3=i g^3-h g^3+a g^3 by linear_combination -hor]
    exact dvd_add (dvd_sub (pow_dvd_pow_of_dvd i' 3) (pow_dvd_pow_of_dvd h' 3))
      (pow_dvd_pow_of_dvd a' 3)
  have c' : (p:ℤ) ∣ c g := by
    apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    rw [show c g^3=f g^3-e g^3+a g^3 by linear_combination -ver]
    exact dvd_add (dvd_sub (pow_dvd_pow_of_dvd f' 3) (pow_dvd_pow_of_dvd e' 3))
      (pow_dvd_pow_of_dvd a' 3)
  exact prim p pp (fun s t => by fin_cases s <;> fin_cases t <;> assumption)

def cubeSum (x y : ℤ) := (x/pairScale x y)^3+(y/pairScale x y)^3

private theorem product_cube {x y : ℤ} (xp : 0 < x) (yp : 0 < y)
    {α : ℝ} (eq : α^3=(cubeSum x y:ℝ)) :
    ((pairScale x y:ℝ)*α)^3=(x:ℝ)^3+(y:ℝ)^3 := by
  obtain ⟨_,xf,yf,_,_⟩ := pair_factors xp yp
  have x' : (pairScale x y:ℝ)*((x/pairScale x y:ℤ):ℝ)=x := by exact_mod_cast xf
  have y' : (pairScale x y:ℝ)*((y/pairScale x y:ℤ):ℝ)=y := by exact_mod_cast yf
  rw [mul_pow,eq]
  unfold cubeSum
  push_cast
  rw [←x',←y']
  ring

private theorem linear_defect {x z a : ℝ} (zp : 0 < z) (ap : 0 < a) (az : a < z)
    (eq : x^3=z^3+a^3) :
    0 < x-z ∧ 3*z^2*(x-z) < a^3 ∧ a^3 < 6*z^2*(x-z) := by
  have cb := Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)
  have zx : z < x := cb.lt_iff_lt.mp (by linarith only [eq,pow_pos ap 3])
  have xa : x < (4/3)*z := cb.lt_iff_lt.mp (by
    have a3 := cb az
    nlinarith only [eq,a3,pow_pos zp 3])
  have p := mul_pos zp (sub_pos.mpr zx)
  have q := mul_pos (zp.trans zx) (sub_pos.mpr zx)
  have low := mul_pos (add_pos (add_pos p p) q) (sub_pos.mpr zx)
  have h₁ := mul_lt_mul_of_pos_right xa (zp.trans zx)
  have h₂ := mul_lt_mul_of_pos_left xa (show 0 < (4/3:ℝ)*z by positivity)
  have h₃ := mul_lt_mul_of_pos_right xa zp
  have hi : x^2+x*z+z^2 < 6*z^2 := by nlinarith only [h₁,h₂,h₃,sq_pos_of_pos zp]
  refine ⟨sub_pos.mpr zx,?_,?_⟩
  · nlinarith only [eq,low]
  · nlinarith only [eq,mul_lt_mul_of_pos_right hi (sub_pos.mpr zx)]

/-- The two independent approximation forms share the same numerator Z.
The lower product bound identifies the height saving they actually need. -/
theorem joint_linear_forms {g : Grid ℤ} (hg : SortedRootGrid g) {α β : ℝ}
    (A : α^3=(cubeSum (f g) (i g):ℝ)) (B : β^3=(cubeSum (e g) (h g):ℝ)) :
    let L₁ := (pairScale (f g) (i g):ℝ)*α-(Z g:ℝ)
    let L₂ := (pairScale (e g) (h g):ℝ)*β-(Z g:ℝ)
    0 < L₁ ∧ 0 < L₂ ∧
      ((a g:ℝ)*(d g:ℝ))^3 < 36*(Z g:ℝ)^4*L₁*L₂ ∧
      9*(Z g:ℝ)^4*L₁*L₂ < ((a g:ℝ)*(d g:ℝ))^3 := by
  have zp : 0 < (Z g:ℝ) := by exact_mod_cast hg.2.1 2 2
  have dp : 0 < (d g:ℝ) := by exact_mod_cast hg.2.1 1 1
  have ap : 0 < (a g:ℝ) := by exact_mod_cast hg.2.1 0 0
  have az : (a g:ℝ) < Z g := by
    exact_mod_cast (hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
      (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2))
  have dz : (d g:ℝ) < Z g := by
    exact_mod_cast ((arm_interval hg).2.2.1).trans ((arm_interval hg).2.2.2.1)
  have up : (f g:ℝ)^3+(i g:ℝ)^3=(Z g:ℝ)^3+(d g:ℝ)^3 := by
    exact_mod_cast (physical_cubes hg).2.1.symm
  have ou : (e g:ℝ)^3+(h g:ℝ)^3=(Z g:ℝ)^3+(a g:ℝ)^3 := by
    exact_mod_cast (physical_cubes hg).2.2.1.symm
  obtain ⟨p,hp,up⟩ :=
    linear_defect zp dp dz ((product_cube (hg.2.1 1 2) (hg.2.1 2 1) A).trans up)
  obtain ⟨q,hq,uq⟩ :=
    linear_defect zp ap az ((product_cube (hg.2.1 0 2) (hg.2.1 2 0) B).trans ou)
  refine ⟨p,q,?_,?_⟩
  · have l := mul_lt_mul'' up uq (pow_nonneg dp.le 3) (pow_nonneg ap.le 3)
    linear_combination (norm := (ring_nf; linarith)) l
  · have p₁ := mul_pos (show 0 < 3*(Z g:ℝ)^2 by positivity) p
    have q₁ := mul_pos (show 0 < 3*(Z g:ℝ)^2 by positivity) q
    have l := mul_lt_mul'' hp hq p₁.le q₁.le
    linear_combination (norm := (ring_nf; linarith)) l

/-- In the residual score regime the primitive mixed quotient uses the
opposite-product content of the entire grid. Keeping its square gives a
second, content-sensitive height comparison. -/
theorem primitive_residual_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    ∃ K₀ J : ℤ, 0 < K₀ ∧ 0 < J ∧
      a g*d g*Z g=(WholeSquareCanonicalFibres.content g:ℤ)^2*K₀ ∧
      (f g-e g)*(i g-h g)=(WholeSquareCanonicalFibres.content g:ℤ)*J ∧
      a g*Z g^5*(adjacentMin g:ℤ)^11*J^2 <
        4*K₀*(score g 1:ℤ)^11*smallerArm g^7 := by
  obtain ⟨K₀,J,kp,jp,prod,step,norm,_⟩ := WholeSquareIdentitySteps.primitive_step_budget
    (show g∈WholeSquarePrimitiveFiniteness.candidates from ⟨hg,prim⟩)
  let U := smallerArm g
  let M := largerArm g
  let z := Z g
  let S : ℤ := adjacentMin g
  let K : ℤ := score g 1
  let Q := WholeSquareIdentitySteps.q
  have zp : 0 < z := hg.2.1 2 2
  have ap : 0 < a g := hg.2.1 0 0
  have dp : 0 < d g := hg.2.1 1 1
  have fp : 0 < f g := hg.2.1 1 2
  have ip : 0 < i g := hg.2.1 2 1
  have up : 0 < U := lt_min fp ip
  have mp : 0 < M := fp.trans_le (le_max_left _ _)
  have sp : 0 < S := by
    change 0 < (adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have xy : U*M=f g*i g := by
    unfold U M smallerArm largerArm
    rcases le_total (f g) (i g) with le|le
    · rw [min_eq_left le,max_eq_right le]
    · rw [min_eq_right le,max_eq_left le,mul_comm]
  have cubes : U^3+M^3=z^3+d g^3 := by
    have v := (physical_cubes hg).2.1
    unfold U M smallerArm largerArm z
    rcases le_total (f g) (i g) with le|le
    · rw [min_eq_left le,max_eq_right le,v]
    · rw [min_eq_right le,max_eq_left le,add_comm,v]
  have mz : M ≤ z := max_le (hg.2.2.2.1 2 (by decide : (1:Fin 3)<2)).le
    (hg.2.2.1 2 (by decide : (1:Fin 3)<2)).le
  have um : U ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have um₃ : U^3 ≤ M^3 := pow_le_pow_left₀ up.le um 3
  have z₃ : z^3 < 2*M^3 := by linarith only [cubes,um₃,pow_pos dp 3]
  have z₂ : z^2 < 2*M^2 := by
    apply (mul_lt_mul_iff_left₀ zp).mp
    have w := mul_le_mul_of_nonneg_left mz (show 0 ≤ 2*M^2 by positivity)
    linarith only [w,z₃]
  have z₄ : z^4 < 4*M^4 := by
    have w := pow_lt_pow_left₀ z₂ (sq_nonneg z) (by decide : 2≠0)
    linear_combination (norm := (ring_nf; omega)) w
  have fq : f g^2 < Q (f g) (e g) := by
    change f g^2 < f g^2+f g*e g+e g^2
    linarith only [mul_pos fp (hg.2.1 0 2),sq_nonneg (e g)]
  have iq : i g^2 < Q (i g) (h g) := by
    change i g^2 < i g^2+i g*h g+h g^2
    linarith only [mul_pos ip (hg.2.1 2 0),sq_nonneg (h g)]
  have qs : (f g*i g)^4 < (Q (f g) (e g)*Q (i g) (h g))^2 := by
    have v := pow_lt_pow_left₀ (mul_lt_mul'' fq iq (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by decide : 2≠0)
    linear_combination (norm := (ring_nf; omega)) v
  let C := (c g^3-a g^3)*(b g^3-a g^3)
  have cb := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have b3 : 0 < b g^3-a g^3 :=
    sub_pos.mpr (cb (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have c3 : 0 < c g^3-a g^3 :=
    sub_pos.mpr (cb (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have raw : C < (b g*c g)^3 := by
    have b := sub_lt_self (b g^3) (pow_pos ap 3)
    have c := sub_lt_self (c g^3) (pow_pos ap 3)
    exact (mul_lt_mul'' c b c3.le b3.le).trans_eq (by ring)
  have ng : a g*d g*z*J^2*(Q (f g) (e g)*Q (i g) (h g))^2=K₀*C^2 := norm
  have ds : a g*d g*z*J^2*(f g*i g)^4 < K₀*(b g*c g)^6 := by
    calc
      _ < a g*d g*z*J^2*(Q (f g) (e g)*Q (i g) (h g))^2 :=
        mul_lt_mul_of_pos_left qs (by positivity)
      _ = K₀*C^2 := ng
      _ < K₀*((b g*c g)^3)^2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ raw (mul_nonneg c3.le b3.le) (by decide)) kp
      _ = _ := by ring
  have bc : b g*c g ≤ (d g)^2 := by
    rw [pow_two]
    exact mul_le_mul (hg.2.2.2.1 1 (by decide : (0:Fin 3)<1)).le
      (hg.2.2.1 1 (by decide : (0:Fin 3)<1)).le (hg.2.1 1 0).le dp.le
  have cut : a g*z^5*J^2*U^4 < 4*K₀*(d g)^11 := by
    apply (mul_lt_mul_iff_left₀ dp).mp
    calc
      _ = (a g*d g*z*J^2*U^4)*z^4 := by ring
      _ < (a g*d g*z*J^2*U^4)*(4*M^4) := mul_lt_mul_of_pos_left z₄ (by positivity)
      _ = 4*(a g*d g*z*J^2*(f g*i g)^4) := by rw [←xy]; ring
      _ < 4*(K₀*(b g*c g)^6) := mul_lt_mul_of_pos_left ds (by decide)
      _ ≤ 4*(K₀*((d g)^2)^6) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (hg.2.1 0 1).le (hg.2.1 1 0).le) bc 6) kp.le) (by decide)
      _ = _ := by ring
  have high := (separation_at_both_rectangles hg).2
  change d g*S ≤ K*U at high
  have power := pow_le_pow_left₀ (mul_pos dp sp).le high 11
  have lo : a g*z^5*J^2*U^4*S^11 < (4*K₀)*(K*U)^11 := by
    calc
      _ < (4*K₀*(d g)^11)*S^11 := mul_lt_mul_of_pos_right cut (pow_pos sp 11)
      _ = (4*K₀)*(d g*S)^11 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left power (by positivity)
  refine ⟨K₀,J,kp,jp,prod,step,?_⟩
  change a g*z^5*S^11*J^2 < 4*K₀*K^11*U^7
  apply (mul_lt_mul_iff_left₀ (pow_pos up 4)).mp
  linear_combination (norm := (ring_nf; omega)) lo

#print axioms separation_at_both_rectangles
#print axioms normalized_two_steps
#print axioms determinant_bound
#print axioms nonparallel_budget
#print axioms parallel_budget
#print axioms fast_score_cutoff
#print axioms two_cube_norms
#print axioms primitive_approximation_vector
#print axioms joint_linear_forms
#print axioms primitive_residual_budget

end OMA.SemiMagicCubes.WholeSquareArmDeterminant
