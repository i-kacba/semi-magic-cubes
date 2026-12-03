import WholeSquareIntegralSumBalance
import WholeSquareIntegralSumDescent

/-! Arithmetic certificates for the rank-zero parameter s=4. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralFour

open WholeSquareDiscriminantPair
open WholeSquareIntegralSumDescent (val_add_lt)
open WholeSquareTwistCouplingEscape (rat_cube_of_digits)

def Tate (s : ℕ) (x y : ℚ) : Prop := y*(y+(s:ℚ)*x+1)=x^3
def Four (u v : ℚ) : Prop := v^2=discriminant 4 1 u

/-- A lower valuation bound, allowing zero as a summand. -/
def AtLeast (p : ℕ) (n : ℤ) (x : ℚ) : Prop := x=0 ∨ n≤padicValRat p x

private theorem add_bound {p : ℕ} [Fact p.Prime] {n : ℤ} {a b : ℚ}
    (a' : AtLeast p n a) (b' : AtLeast p n b) : AtLeast p n (a+b) := by
  rcases a' with rfl|a'
  · simpa only [zero_add] using b'
  rcases b' with rfl|b'
  · exact Or.inr (by simpa only [add_zero] using a')
  by_cases z : a+b=0
  · exact Or.inl z
  exact Or.inr ((le_min a' b').trans (padicValRat.min_le_padicValRat_add z))

private theorem strict_add {p : ℕ} [Fact p.Prime] {n : ℤ} {a b : ℚ} (an : a≠0)
    (lt : padicValRat p a<n) (b' : AtLeast p n b) :
    a+b≠0 ∧ padicValRat p (a+b)=padicValRat p a := by
  rcases b' with rfl|bp
  · simpa only [add_zero] using And.intro an (show padicValRat p a=padicValRat p a from rfl)
  by_cases bn : b=0
  · simpa only [bn,add_zero] using And.intro an (show padicValRat p a=padicValRat p a from rfl)
  exact val_add_lt an bn (lt.trans_le bp)

private theorem tate_valuation {p s : ℕ} [Fact p.Prime] (sn : s≠0) {x y : ℚ}
    (xn : x≠0) (yn : y≠0) (h : Tate s x y) : (3:ℤ) ∣ padicValRat p y := by
  unfold Tate at h
  have tn : y+(s:ℚ)*x+1≠0 := by
    intro z
    rw [z,mul_zero] at h
    exact (pow_ne_zero 3 xn) h.symm
  have diag := congrArg (padicValRat p) h
  rw [padicValRat.mul yn tn,padicValRat.pow] at diag
  push_cast at diag
  have vs : 0≤padicValRat p (s:ℚ) := zero_le_padicValRat_of_nat s
  have sx : padicValRat p ((s:ℚ)*x)=padicValRat p (s:ℚ)+padicValRat p x :=
    padicValRat.mul (by exact_mod_cast sn) xn
  have low (m : ℤ) (xm : m≤padicValRat p x) (m0 : m≤0) : AtLeast p m ((s:ℚ)*x+1) :=
    add_bound (Or.inr (by rw [sx]; omega)) (Or.inr (by simpa only [padicValRat.one] using m0))
  rcases lt_or_ge (padicValRat p x) 0 with xx|xx
  · have rest := low (padicValRat p x) le_rfl xx.le
    have yl : padicValRat p y<padicValRat p x := by
      by_contra! ny
      have bound := add_bound (a:=y) (Or.inr ny) rest
      rw [←add_assoc] at bound
      have lo := bound.resolve_left tn
      omega
    have e := (strict_add yn yl rest).2
    rw [←add_assoc] at e
    omega
  · have rest := low 0 xx le_rfl
    have y0 : 0≤padicValRat p y := by
      by_contra! ylt
      have e := (strict_add yn ylt rest).2
      rw [←add_assoc] at e
      omega
    by_cases yy : padicValRat p y=0
    · rw [yy]
      exact dvd_zero _
    have yp : 0<padicValRat p y := by omega
    have bound := add_bound (a:=y) (Or.inr y0) rest
    rw [←add_assoc] at bound
    have t0 := bound.resolve_left tn
    have xp : 0<padicValRat p x := by omega
    have z := add_bound (p:=p) (a:=y) (b:=(s:ℚ)*x) (n:=1)
      (Or.inr (by omega)) (Or.inr (by rw [sx]; omega))
    have one : padicValRat p (1:ℚ)<1 := by rw [padicValRat.one]; decide
    have ans := (strict_add (a:=1) (by norm_num) one z).2
    rw [add_comm,padicValRat.one] at ans
    omega

/-- The descent function on the source of the cyclic 3-isogeny is a cube
at every affine rational point, including both points above x=0. -/
theorem source_function_cube {s : ℕ} (sn : s≠0) {x y : ℚ} (h : Tate s x y) :
    ∃ t : ℚ, y=t^3 := by
  by_cases yn : y=0
  · exact ⟨0,by simp [yn]⟩
  by_cases xn : x=0
  · subst x
    have h' : y*(y+1)=0 := by simpa [Tate] using h
    have q := (mul_eq_zero.mp h').resolve_left yn
    exact ⟨-1,by norm_num <;> linarith⟩
  exact rat_cube_of_digits yn fun p pp => by
    let : Fact p.Prime := ⟨pp⟩
    exact tate_valuation sn xn yn h

theorem dual_model {u v : ℚ} (h : Four u v) :
    (v/2)^2=(u+16/3)^3-3*(2*u+155/18)^2 := by
  unfold Four discriminant at h
  linear_combination h/4

theorem dual_norm {K : Type*} [Field K] [CharZero K] (l : K) (ll : l^2= -3)
    {u v : ℚ} (h : Four u v) :
    (((v/2:ℚ):K)+l*((2*u+155/18:ℚ):K))*
    (((v/2:ℚ):K)-l*((2*u+155/18:ℚ):K))=((u+16/3:ℚ):K)^3 := by
  have e := congrArg (fun x : ℚ => (x:K)) (dual_model h)
  push_cast at e ⊢
  linear_combination e-((2*(u:K)+155/18)^2)*ll

theorem first_branch_scaling {K : Type*} [Field K] [CharZero K] (l : K) (ll : l^2= -3)
    (u v : ℚ) :
    l^3*(((v/2:ℚ):K)+l*((2*u+155/18:ℚ):K))=
      ((18*u+155/2:ℚ):K)+l*((-3*v/2:ℚ):K) := by
  push_cast
  linear_combination (l*(v:K)/2+(l^2-3)*(2*(u:K)+155/18))*ll

private theorem coeffs :
    padicValRat 3 (4:ℚ)=0 ∧ padicValRat 3 (16:ℚ)=0 ∧
    padicValRat 3 (-72:ℚ)=2 ∧ padicValRat 3 (-283:ℚ)=0 := by decide +kernel

/-- At three the normalized ordinate has the expected integrality or pole
depth in the two different branches of the discriminant model. -/
theorem three_branches {u v : ℚ} (h : Four u v) :
    (0≤padicValRat 3 u ∧ 0≤padicValRat 3 v) ∨
    (padicValRat 3 u<0 ∧ 2*padicValRat 3 v=3*padicValRat 3 u) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have eq : v^2=4*u^3+16*u^2+(-72)*u+(-283) := by
    unfold Four discriminant at h
    linear_combination h
  by_cases un : u=0
  · subst u
    left
    refine ⟨by simp,?_⟩
    have e : v^2=(-283:ℚ) := by simpa using eq
    have ve := congrArg (padicValRat 3) e
    rw [padicValRat.pow,coeffs.2.2.2] at ve
    push_cast at ve
    omega
  have r4 : padicValRat 3 (4*u^3)=3*padicValRat 3 u := by
    rw [show padicValRat 3 (4*u^3)=padicValRat 3 4+padicValRat 3 (u^3) from padicValRat.mul (by norm_num) (pow_ne_zero _ un),
      show padicValRat 3 (u^3)=3*padicValRat 3 u from padicValRat.pow u,show padicValRat 3 4=0 from coeffs.1,zero_add]
  have r16 : padicValRat 3 (16*u^2)=2*padicValRat 3 u := by
    rw [show padicValRat 3 (16*u^2)=padicValRat 3 16+padicValRat 3 (u^2) from padicValRat.mul (by norm_num) (pow_ne_zero _ un),
      show padicValRat 3 (u^2)=2*padicValRat 3 u from padicValRat.pow u,show padicValRat 3 16=0 from coeffs.2.1,zero_add]
  have r72 : padicValRat 3 ((-72)*u)=2+padicValRat 3 u := by
    rw [show padicValRat 3 ((-72)*u)=padicValRat 3 (-72)+padicValRat 3 u from padicValRat.mul (by norm_num) un,
      show padicValRat 3 (-72)=2 from coeffs.2.2.1]
  have c283 : padicValRat 3 (-283)=0 := coeffs.2.2.2
  rcases lt_or_ge (padicValRat 3 u) 0 with lt|ok
  · right
    have m : AtLeast 3 (2*padicValRat 3 u) (16*u^2+(-72)*u+(-283)) :=
      add_bound (add_bound (Or.inr (by rw [r16])) (Or.inr (by rw [r72]; omega)))
        (Or.inr (by rw [c283]; omega))
    have q := (strict_add (a:=4*u^3) (mul_ne_zero (by norm_num) (pow_ne_zero 3 un)) (by rw [r4]; omega) m).2
    rw [show 4*u^3+(16*u^2+(-72)*u+(-283))=v^2 by linear_combination -eq] at q
    change padicValRat 3 (v^2)=padicValRat 3 (4*u^3) at q
    rw [padicValRat.pow,r4] at q
    exact ⟨lt,by push_cast at q; exact q⟩
  · left
    refine ⟨ok,?_⟩
    have b : AtLeast 3 0 (4*u^3+16*u^2+(-72)*u+(-283)) :=
      add_bound (add_bound (add_bound (Or.inr (by rw [r4]; omega)) (Or.inr (by rw [r16]; omega)))
        (Or.inr (by rw [r72]; omega))) (Or.inr (by rw [c283]))
    rw [← eq] at b
    rcases b with z|b
    · have vz : v=0 := (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp z
      simp [vz]
    · rw [padicValRat.pow] at b
      push_cast at b
      omega

theorem integral_branch_residue {u v : ℚ} (hu : 0≤padicValRat 3 u) (hv : 0≤padicValRat 3 v) :
    padicValRat 3 (18*u+155/2)=0 ∧ AtLeast 3 1 (-3*v/2) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have val (u : ℚ) (un : u≠0) : padicValRat 3 (18*u)=2+padicValRat 3 u := by
    rw [padicValRat.mul (by norm_num) un,show padicValRat 3 (18:ℚ)=2 by decide +kernel]
  have bound : AtLeast 3 1 (18*u) := by
    by_cases un : u=0
    · exact Or.inl (by simp [un])
    · exact Or.inr (by rw [val u un]; omega)
  have c : padicValRat 3 (155/2:ℚ)=0 := by decide +kernel
  have af := (strict_add (a:=(155/2:ℚ)) (by norm_num) (by rw [c]; decide) bound).2
  refine ⟨by simpa only [add_comm,c] using af,?_⟩
  by_cases vn : v=0
  · exact Or.inl (by simp [vn])
  right
  rw [padicValRat.div (mul_ne_zero (by norm_num) vn) (by norm_num),padicValRat.mul (by norm_num) vn,
    show padicValRat 3 (-3:ℚ)=1 by decide +kernel,show padicValRat 3 (2:ℚ)=0 by decide +kernel]
  omega

/-- The cyclotomic factorization of 37. -/
theorem factor37 {K : Type*} [Field K] [CharZero K] (z : K) (hz : z^2+z+1=0) :
    (7+3*z)*(7+3*z^2)=37 := by
  linear_combination (9*(z-1)+21)*hz

namespace RamifiedResidue

abbrev R := ZMod 3 × ZMod 3
def mul (a b : R) : R := (a.1*b.1,a.1*b.2+a.2*b.1)
def zeta : R := (1,2)
def zetaSq : R := (1,1)

theorem unit_cubes_constant :
    ∀ a : R, a.1≠0 → (mul (mul a a) a).2=0 ∧ (mul (mul a a) a).1≠0 := by decide

theorem unit_phase :
    ∀ a : R, a.1≠0 → a.2=0 → (mul zeta a).2≠0 ∧ (mul zetaSq a).2≠0 := by decide

#print axioms unit_cubes_constant
#print axioms unit_phase
end RamifiedResidue

def reductionAffines (p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap (fun x =>
    ((List.range p).filter (fun y =>
      (y*y+4*x*y+y+20*x+71)%p=x^3%p)).map (fun y => (x,y)))

theorem good_reductions :
    37%2≠0 ∧ 37%3≠0 ∧ (reductionAffines 2).length=2 ∧
    (reductionAffines 3).length=2 := by decide

theorem four_marks : Four 7 37 ∧ Four 7 (-37) := by
  norm_num [Four,discriminant]

def affineFour : Set (ℚ × ℚ) := {q | Four q.1 q.2}

/-- Transfer of the rational group count on the smooth model to affine coordinates. -/
theorem affine_classification (hf : affineFour.Finite) (h : affineFour.ncard ≤ 2) :
    ∀ u v : ℚ, Four u v → u=7 := by
  let pts : Set (ℚ × ℚ) := {(7,37),(7,-37)}
  have sub : pts⊆affineFour := by
    intro q hq
    change q=(7,37) ∨ q=(7,-37) at hq
    rcases hq with hq|hq
    · rcases hq with rfl
      exact four_marks.1
    · rcases hq with rfl
      exact four_marks.2
  have count : pts.ncard=2 := by
    exact Set.ncard_pair (by norm_num : ((7,37):ℚ×ℚ)≠(7,-37))
  have eq : pts=affineFour := Set.eq_of_subset_of_ncard_le sub (by rw [count]; exact h) hf
  intro u v hv
  have mem : (u,v) ∈ pts := by rw [eq]; exact hv
  change (u,v)=(7,37) ∨ (u,v)=(7,-37) at mem
  rcases mem with a|a
  · exact congrArg Prod.fst a
  · exact congrArg Prod.fst a

open ResearchClaims WholeSquareProjectiveUniform
open WholeSquareTwistMenuDescent (evenP)
open WholeSquareTwistMenuDescentHesse (S T)

/-- A positive physical triple at s=4 would give a negative abscissa.
Only the rational point bound on the explicit curve is used here. -/
theorem grid_sum_ne_four (hf : affineFour.Finite) (ha : affineFour.ncard ≤ 2)
    {g : Grid ℚ} (hg : g∈normalized) : S g/T g≠4 := by
  intro eq
  have pos := hg.1.2.1
  have ep (i : Fin 3) : 0<evenP g i := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  let a := evenP g 0
  let b := evenP g 1
  let c := evenP g 2
  let m := a*b*c
  have mp : 0 < m := mul_pos (mul_pos (ep 0) (ep 1)) (ep 2)
  let A := a^3/m
  let B := b^3/m
  let C := c^3/m
  have sum : A+B+C=4 := by
    dsimp [A,B,C]
    rw [←add_div,←add_div]
    exact eq
  have pr : a^3*b^3*c^3=m^3 := by dsimp [m]; ring
  have prod : A*B*C=1 := (normalized_values mp.ne' pr).1
  have h := discriminant_coordinates A B C
  rw [sum,prod] at h
  have x := affine_classification hf ha (-second A B C) (oriented A B C) h
  have Apos : 0<A := div_pos (pow_pos (ep 0) _) mp
  have Bpos : 0<B := div_pos (pow_pos (ep 1) _) mp
  have Cpos : 0<C := div_pos (pow_pos (ep 2) _) mp
  have neg : -second A B C<0 :=
    neg_neg_of_pos (add_pos (add_pos (mul_pos Apos Bpos) (mul_pos Apos Cpos)) (mul_pos Bpos Cpos))
  linarith only [x,neg]

#print axioms source_function_cube
#print axioms dual_model
#print axioms dual_norm
#print axioms first_branch_scaling
#print axioms three_branches
#print axioms integral_branch_residue
#print axioms factor37
#print axioms good_reductions
#print axioms affine_classification
#print axioms grid_sum_ne_four
/-- After multiplying by a rational cube, a pole at three has a unit rational
coefficient and a coefficient of the ramified generator divisible by three. -/
theorem pole_branch_residue {u v : ℚ} (n : ℕ) (np : 0<n)
    (hu : padicValRat 3 u= -2*(n:ℤ)) (hv : padicValRat 3 v= -3*(n:ℤ)) :
    padicValRat 3 ((3:ℚ)^(3*n)*(v/2))=0 ∧
    AtLeast 3 1 ((3:ℚ)^(3*n)*(2*u+155/18)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let W : ℚ := 3^(3*n)
  have wp : 0<W := by dsimp [W]; positivity
  have nZ : (0:ℤ)<n := by exact_mod_cast np
  have vw : padicValRat 3 W=3*(n:ℤ) := by
    dsimp [W]
    rw [padicValRat.pow,show padicValRat 3 (3:ℚ)=1 by decide +kernel]
    push_cast
    ring
  have c2 : padicValRat 3 (2:ℚ)=0 := by decide +kernel
  have un : u≠0 := by
    intro e
    rw [e,padicValRat.zero] at hu
    omega
  have vn : v≠0 := by
    intro e
    rw [e,padicValRat.zero] at hv
    omega
  change padicValRat 3 (W*(v/2))=0 ∧ AtLeast 3 1 (W*(2*u+155/18))
  refine ⟨?_,?_⟩
  · rw [padicValRat.mul wp.ne' (div_ne_zero vn (by norm_num)),
      padicValRat.div vn (by norm_num),vw,hv,c2]
    omega
  · have b1 : AtLeast 3 (-2*(n:ℤ)) (2*u) :=
      Or.inr (by rw [padicValRat.mul (by norm_num) un,c2,hu]; omega)
    have b2 : AtLeast 3 (-2*(n:ℤ)) (155/18) :=
      Or.inr (by rw [show padicValRat 3 (155/18:ℚ)= -2 by decide +kernel]; omega)
    rcases add_bound b1 b2 with z|z
    · exact Or.inl (by simp [z])
    · by_cases bn : 2*u+155/18=0
      · exact Or.inl (by simp [bn])
      exact Or.inr (by rw [padicValRat.mul wp.ne' bn,vw]; omega)

/-- The nonidentity rational 2-torsion chart on an integral Hesse model. -/
theorem integral_two_torsion_parameter {s : ℤ} {t : ℚ} (sp : 3<s)
    (h : t^3-(s:ℚ)*t+2=0) : s=5 := by
  have ⟨de,nu⟩ := WholeSquareIntegralSumBalance.cubic_divisibility
    (a:=1) (b:=0) (c:= -s) (d:=2) (x:=t) (by push_cast; linear_combination h)
  have de : t.den=1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp de)
  have n : t.num.natAbs∣2 := Int.natAbs_dvd_natAbs.mpr nu
  have n := (Nat.dvd_prime Nat.prime_two).mp n
  have t' : t=(t.num:ℚ) := (Rat.coe_int_num_of_den_eq_one de).symm
  have vals : t.num=1 ∨ t.num= -1 ∨ t.num=2 ∨ t.num= -2 := by omega
  have spQ : (3:ℚ)<s := by exact_mod_cast sp
  rcases vals with a|a|a|a <;> rw [t',a] at h <;> norm_num at h
  · linarith
  · linarith
  · exact_mod_cast (show (s:ℚ)=5 by linarith)
  · linarith

theorem concrete_bad_factors :
    (4:ℕ)^3-27=37 ∧ (7:ℕ)^3-27=2^2*79 ∧
    (8:ℕ)^3-27=5*97 ∧ (11:ℕ)^3-27=2^3*163 ∧
    Nat.Prime 37 ∧ Nat.Prime 79 ∧ Nat.Prime 97 ∧ Nat.Prime 163 := by norm_num

#print axioms pole_branch_residue
#print axioms integral_two_torsion_parameter
#print axioms concrete_bad_factors

/-- The two Hesse-discriminant and isogeny presentations agree for moving s. -/
theorem general_dual_model {s u v : ℚ} (h : v^2=discriminant s 1 u) :
    (v/2)^2=(u+s^2/3)^3-3*((s/2)*(u+s^2/3)-(s^3-27)/18)^2 := by
  unfold discriminant at h
  linear_combination h/4

/-- At the explicit nonzero 3-torsion mark, the split-prime class is attained. -/
theorem torsion_class {K : Type*} [Field K] [CharZero K] (z : K) (hz : z^2+z+1=0) :
    (1+2*z)^3*((37/2:K)+(1+2*z)*(407/18:K))=(7+3*z)*(7+3*z^2)^2 := by
  have ll : (1+2*z)^2= -3 := by linear_combination 4*hz
  have scale := first_branch_scaling (1+2*z) ll 7 37
  push_cast at scale
  have e : (1+2*z)^3*((37/2:K)+(1+2*z)*(407/18:K))=37*(7+3*z^2) := by
    linear_combination scale-111*hz
  rw [e,← factor37 z hz]
  ring

#print axioms general_dual_model
#print axioms torsion_class

end OMA.SemiMagicCubes.WholeSquareIntegralFour
