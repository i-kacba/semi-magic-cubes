import WholeSquareSexticEllipticMark
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand

/-! Pull back the ordinary elliptic formal logarithm through its physical parameter.
The two p-adic primitives and their coefficients use their original absolute normalization. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticFormalPullback

open PowerSeries
open WholeSquareSexticLogBranch WholeSquareSexticLogSeries
variable {K : Type*} [Field K]

noncomputable def den (a : K) : PowerSeries K := 1+C a*PowerSeries.X
noncomputable def invDen (a : K) : PowerSeries K := invOfUnit (den a) 1
noncomputable def param (a : K) : PowerSeries K := PowerSeries.X*(invDen a)^2
theorem den_unit (a : K) : den a*invDen a=1 := mul_invOfUnit _ 1 (by simp [den])
theorem param_zero (a : K) : constantCoeff (param a)=0 := by simp [param]
noncomputable def pull (a : K) : PowerSeries K →ₐ[K] PowerSeries K :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (param_zero a))
theorem param_eq (a : K) : param a*(den a)^2=PowerSeries.X := by
  calc
    _ = PowerSeries.X*(den a*invDen a)^2 := by unfold param; ring
    _ = _ := by rw [den_unit]; ring

theorem param_derivative (a : K) :
    derivative K (param a)*(den a)^3=1-C a*PowerSeries.X := by
  have e := congrArg (derivative K) (param_eq a)
  have dd : derivative K (den a)=C a := by
    simp [den,Derivation.leibniz,smul_eq_mul]
  simp only [Derivation.leibniz,derivative_pow,dd,derivative_X,smul_eq_mul] at e
  norm_num at e
  calc
    _ = den a-2*C a*PowerSeries.X := by
      linear_combination den a*e - 2*C a*(param_eq a)
    _ = _ := by unfold den; ring

/-- Cleared discriminant of the equation W=Z³+3aZW-dW² in formal coordinates. -/
theorem disc_change {R : Type*} [CommRing R] (a d s z : R)
    (ze : z*(1+a*s)^2=s) :
    ((1-3*a*z)^2+4*d*z^3)*(1+a*s)^6 =
      1+(4*d+2*a^3)*s^3+a^6*s^6 := by
  calc
    _ = ((1-3*a*z)*(1+a*s)^2)^2*(1+a*s)^2+4*d*(z*(1+a*s)^2)^3 := by ring
    _ = _ := by
      rw [show (1-3*a*z)*(1+a*s)^2=(1+a*s)^2-3*a*s by linear_combination -3*a*ze,ze]
      ring

/-- The normalized formal differential of the standard elliptic logarithm
has square 1/((1-3aZ)^2+4dZ³) in the parameter Z=-x/y. -/
def Standard (a d : K) (F : PowerSeries K) : Prop :=
  constantCoeff F=0 ∧ constantCoeff (derivative K F)=1 ∧
  (derivative K F)^2*((1-3*C a*PowerSeries.X)^2+4*C d*PowerSeries.X^3)=1

variable [CharZero K]

/-- A model logarithm with the usual invariant differential has the required
pullback as a formal identity over any characteristic-zero field. -/
theorem slope {a d : K} {F B G : PowerSeries K} (std : Standard a d F)
    (b0 : constantCoeff B=1) (bg : B*G=1)
    (sq : B^2=1+(4*C d+2*(C a)^3)*PowerSeries.X^3+(C a)^6*PowerSeries.X^6) :
    derivative K (pull a F)=G-PowerSeries.X*(C a*G) := by
  let A := pull a (derivative K F)
  have eq := congrArg (pull a) std.2.2
  simp only [map_pow,map_sub,map_one,map_mul,map_add,map_ofNat] at eq
  have PX : pull a PowerSeries.X=param a := substAlgHom_X _
  have PC (c : K) : pull a (C c)=C c := (pull a).commutes c
  rw [PX,PC,PC] at eq
  change A^2*((1-3*C a*param a)^2+4*C d*(param a)^3)=1 at eq
  have b2 := disc_change (C a) (C d) PowerSeries.X (param a) (param_eq a)
  change _*(den a)^6=_ at b2
  have sqe : (A*B)^2=((den a)^3)^2 := by
    rw [mul_pow,sq,←b2,←mul_assoc,eq,one_mul]; ring
  have a0 : constantCoeff A=1 := by
    have zero := constantCoeff_subst_eq_zero (param_zero a) (derivative K F-1)
      (by rw [map_sub,map_one,std.2.1,sub_self])
    rw [←coe_substAlgHom (HasSubst.of_constantCoeff_zero' (param_zero a)),map_sub,map_one] at zero
    change constantCoeff (A-1)=0 at zero
    simpa [sub_eq_zero] using zero
  have root : A*B=(den a)^3 := (sq_eq_sq_iff_eq_or_eq_neg.mp sqe).resolve_right (by
    intro neg
    have v := congrArg constantCoeff neg
    simp [a0,b0,den] at v
    exact (by norm_num : (2:K)≠0) (by linear_combination v))
  have chain : derivative K (pull a F)=A*derivative K (param a) := by
    simpa only [pull,A,coe_substAlgHom] using derivative_subst (f:=F)
      (HasSubst.of_constantCoeff_zero' (param_zero a))
  rw [chain]
  calc
    _ = (A*B)*derivative K (param a)*G := by
      linear_combination -A*derivative K (param a)*bg
    _ = _ := by rw [root,mul_comm ((den a)^3),param_derivative]; ring

variable {p : ℕ} [Fact p.Prime]

noncomputable def chosenT (h k : ℤ_[p]) := (plus_series_exists h k).choose
noncomputable def branchB (h k : ℤ_[p]) : PowerSeries ℤ_[p] :=
  2*chosenT h k+C h*PowerSeries.X-1
noncomputable def branchG (h k : ℤ_[p]) : PowerSeries ℤ_[p] := invOfUnit (branchB h k) 1
noncomputable def coeffs (h k : ℤ_[p]) (n : ℕ) := coeff n (branchG h k)

theorem branch_zero (h k : ℤ_[p]) : constantCoeff (branchB h k)=1 := by
  have t0 : constantCoeff (chosenT h k)=1 := (plus_series_exists h k).choose_spec.1
  norm_num [branchB,t0,map_ofNat]

theorem coeffs_zero (h k : ℤ_[p]) : coeffs h k 0=1 := by
  simp [coeffs,coeff_zero_eq_constantCoeff_apply,branchG]

noncomputable def spread (ι : ℚ_[p] →+* K) : PowerSeries ℤ_[p] →+* PowerSeries K :=
  (expand 3 (by decide : (3:ℕ)≠0) : PowerSeries K →ₐ[K] PowerSeries K).toRingHom.comp
    (PowerSeries.map (ι.comp PadicInt.Coe.ringHom))

theorem physical_slope (ι : ℚ_[p] →+* K) {a d : K} {h k : ℤ_[p]}
    (ah : ι (h:ℚ_[p])=a^3) (ak : ι (k:ℚ_[p])=a^3+d)
    {F : PowerSeries K} (std : Standard a d F) :
    derivative K (pull a F)=spread ι (branchG h k)-PowerSeries.X*(C a*spread ι (branchG h k)) := by
  have bspec : (branchB h k)^2=1+(4*C k-2*C h)*PowerSeries.X+(C h)^2*PowerSeries.X^2 := by
    have e := (plus_series_exists h k).choose_spec.2
    change (chosenT h k)^2+(C h*PowerSeries.X-1)*chosenT h k-C k*PowerSeries.X=0 at e
    unfold branchB
    linear_combination 4*e
  have ds := congrArg (spread ι) bspec
  have bx : spread ι PowerSeries.X=PowerSeries.X^3 := by simp [spread,expand_X]
  have bc (r : ℤ_[p]) : spread ι (C r)=C (ι (r:ℚ_[p])) := by simp [spread,expand_C]; rfl
  simp only [map_pow,map_one,map_add,map_sub,map_mul,map_ofNat,bc,bx,ah,ak,map_pow] at ds
  apply slope std (B:=spread ι (branchB h k))
  · change constantCoeff ((expand 3 (by decide)) ((PowerSeries.map _) (branchB h k)))=1
    rw [constantCoeff_expand]
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,branch_zero,map_one]
  · simpa only [branchG,map_mul,map_one] using congrArg (spread ι)
      (mul_invOfUnit (branchB h k) 1 (branch_zero h k))
  · rw [ds]; ring

theorem three_coeffs (ι : ℚ_[p] →+* K) {a : K} {D : PowerSeries K} (C₀ : PowerSeries ℤ_[p])
    (sl : derivative K D=spread ι C₀-PowerSeries.X*(C a*spread ι C₀)) (n : ℕ) :
    coeff (3*n+1) D * ((3*n+1:ℕ):K)=ι (coeff (R:=ℤ_[p]) n C₀:ℚ_[p]) ∧
    coeff (3*n+2) D * ((3*n+2:ℕ):K)= -a*ι (coeff (R:=ℤ_[p]) n C₀:ℚ_[p]) ∧
    coeff (3*n+3) D=0 := by
  have atMul (j : ℕ) : coeff (3*j) (spread ι C₀)=ι (coeff (R:=ℤ_[p]) j C₀:ℚ_[p]) := by
    simp [spread,coeff_expand_mul]; rfl
  have off (j : ℕ) (no : ¬3∣j) : coeff j (spread ι C₀)=0 := by
    simp [spread,coeff_expand_of_not_dvd _ _ _ no]
  have prev : coeff (3*n) (PowerSeries.X*(C a*spread ι C₀))=0 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [show 3*(n+1)=3*n+2+1 by omega,coeff_succ_X_mul,coeff_C_mul,off _ (by omega),mul_zero]
  have h0 := congrArg (coeff (3*n)) sl
  have h1 := congrArg (coeff (3*n+1)) sl
  have h2 := congrArg (coeff (3*n+2)) sl
  simp only [coeff_derivative,map_sub,atMul,prev,sub_zero] at h0
  simp only [coeff_derivative,map_sub,off _ (by omega : ¬3∣3*n+1),coeff_succ_X_mul,
    coeff_C_mul,atMul,zero_sub] at h1
  simp only [coeff_derivative,map_sub,off _ (by omega : ¬3∣3*n+2),
    show 3*n+2=3*n+1+1 by omega,coeff_succ_X_mul,coeff_C_mul,off _ (by omega : ¬3∣3*n+1),
    mul_zero,sub_zero] at h2
  constructor
  · simpa [Nat.cast_add] using h0
  constructor
  · push_cast
    convert h1 using 1 <;> push_cast <;> ring
  · exact (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast (show (3*n+2)+1≠0 by omega))

#print axioms param_derivative
#print axioms disc_change
#print axioms slope
#print axioms coeffs_zero
#print axioms physical_slope
#print axioms three_coeffs

end OMA.SemiMagicCubes.WholeSquareSexticFormalPullback

