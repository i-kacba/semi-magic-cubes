import WholeSquareIntegralSumGrowth
import WholeSquareIntegralSumBalance

/-! The integral normalized sum is impossible on either physical tie. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralSum
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
open WholeSquareIdentityHesse WholeSquareDiscriminantPair
open WholeSquareIntegralSumBalance
open WholeSquareTwistMenuDescent (evenP oddP)
open WholeSquareTwistMenuDescentHesse (S T sc pr sums product_eq smooth_parameter)

theorem second_sum_five {a b c : ℚ} (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (h : a^3+b^3+c^3=5*(a*b*c)) :
    second (a^3) (b^3) (c^3)=17*(a*b*c)^2/4 := by
  let m := a*b*c
  have mp : 0 < m := mul_pos (mul_pos ap bp) cp
  let A := a^3/m
  let B := b^3/m
  let C := c^3/m
  let u := -second A B C
  let v := oriented A B C
  have sum : A+B+C=5 := by
    change a^3/m+b^3/m+c^3/m=5
    rw [← add_div,← add_div]
    exact (div_eq_iff mp.ne').2 h
  have eqprod : a^3*b^3*c^3=m^3 := by dsimp [m]; ring
  have prod : A*B*C=1 := (normalized_values mp.ne' eqprod).1
  have main := discriminant_coordinates A B C
  change v^2=discriminant (A+B+C) (A*B*C) u at main
  rw [sum,prod] at main
  have model : (4*v)^2=(4*u+17)*((4*u+17)^2-26*(4*u+17)-343) := by
    unfold discriminant at main
    linear_combination 16*main
  have up : u<0 := by
    have a' : 0<A := div_pos (pow_pos ap _) mp
    have b' : 0<B := div_pos (pow_pos bp _) mp
    have c' : 0<C := div_pos (pow_pos cp _) mp
    exact neg_neg_of_pos (add_pos (add_pos (mul_pos a' b') (mul_pos a' c')) (mul_pos b' c'))
  have e : 4*u+17=0 := by
    rcases WholeSquareIntegralSumGrowth.abscissae model with e|e|e
    · exact e
    · linarith only [e,up]
    · exfalso
      have ep : second A B C=6 := by dsimp [u] at e; linarith
      have poly : A^3-(A+B+C)*A^2+second A B C*A-A*B*C=0 := by unfold second; ring
      rw [sum,ep,prod] at poly
      exact no_rational_root (show 0<A by dsimp [A]; positivity) poly
  have scaling := (normalized_values mp.ne' eqprod).2.1
  change second A B C=second _ _ _/m^2 at scaling
  have hi := (eq_div_iff (pow_ne_zero 2 mp.ne')).1 scaling
  dsimp [u] at e
  have ab : second A B C=17/4 := by linarith only [e]
  rw [ab] at hi
  linear_combination -hi

private theorem unequal_seconds {g : Grid ℚ} (hg : g ∈ normalized) :
    second (oddP g 0 ^ 3) (oddP g 1 ^ 3) (oddP g 2 ^ 3) <
      second (evenP g 0 ^ 3) (evenP g 1 ^ 3) (evenP g 2 ^ 3) := by
  let p := fun i : Fin 3 => g i 0^3
  let q := fun i : Fin 3 => g 0 i^3
  have cells (i j : Fin 3) : g i j^3=p i+q j-p 0 := by
    dsimp [p,q]
    linarith only [hg.1.2.2.2.2 i j]
  have e : second (evenP g 0 ^ 3) (evenP g 1 ^ 3) (evenP g 2 ^ 3) -
      second (oddP g 0 ^ 3) (oddP g 1 ^ 3) (oddP g 2 ^ 3) =
      (p 1-p 0)*(p 2-p 0)*(p 2-p 1)*((q 1-q 0)*(q 2-q 0)*(q 2-q 1)) := by
    unfold second evenP oddP
    simp only [mul_pow,
      show (0:Fin 3)+1=1 by decide,show (0:Fin 3)+2=2 by decide,
      show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
      show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide,
      show (0:Fin 3)-1=2 by decide,show (0:Fin 3)-2=1 by decide,
      show (1:Fin 3)-1=0 by decide,show (1:Fin 3)-2=2 by decide,
      show (2:Fin 3)-1=1 by decide,show (2:Fin 3)-2=0 by decide]
    rw [cells 1 1,cells 1 2,cells 2 1,cells 2 2]
    dsimp [p,q]
    ring
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have hp (i j : Fin 3) (h : i<j) : 0<p j-p i :=
    sub_pos.mpr (mono (hg.1.2.2.2.1 0 h))
  have hq (i j : Fin 3) (h : i<j) : 0<q j-q i :=
    sub_pos.mpr (mono (hg.1.2.2.1 0 h))
  apply sub_pos.mp
  rw [e]
  exact mul_pos (mul_pos (mul_pos (hp 0 1 (by decide)) (hp 0 2 (by decide))) (hp 1 2 (by decide)))
    (mul_pos (mul_pos (hq 0 1 (by decide)) (hq 0 2 (by decide))) (hq 1 2 (by decide)))

theorem grid_sum_ne_five {g : Grid ℚ} (hg : g ∈ normalized) : S g / T g ≠ 5 := by
  intro eq
  have pos := hg.1.2.1
  have ep (i : Fin 3) : 0<evenP g i :=
    mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have op (i : Fin 3) : 0<oddP g i :=
    mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have tn : T g≠0 := (mul_pos (mul_pos (ep 0) (ep 1)) (ep 2)).ne'
  have e := (div_eq_iff tn).1 eq
  have o : sc (oddP g)=5*pr (oddP g) := by rw [sums hg,product_eq,e]
  have ev := second_sum_five (ep 0) (ep 1) (ep 2) e
  have od := second_sum_five (op 0) (op 1) (op 2) o
  have prod : oddP g 0*oddP g 1*oddP g 2 = evenP g 0*evenP g 1*evenP g 2 := product_eq g
  rw [prod] at od
  linarith only [ev,od,unequal_seconds hg]

private theorem tie_parameter {x : Pair} {s : ℤ} (xp : 0<x.1) (yp : 0<x.2)
    (sp : 3<s) (h : 3*parameter x=s) (tie : tied x) : s=5 := by
  rcases x with ⟨u,v⟩
  have he : 1+u^3+v^3=(s:ℚ)*u*v := by
    change 3*((1+u^3+v^3)/(3*u*v))=(s:ℚ) at h
    have a : (1+u^3+v^3)/(3*u*v)=(s:ℚ)/3 := by
      apply (eq_div_iff (by norm_num : (3:ℚ)≠0)).2
      linarith only [h]
    have b := (div_eq_iff (show 3*u*v≠0 from mul_ne_zero (mul_ne_zero (by norm_num) xp.ne') yp.ne')).1 a
    linear_combination b
  rcases tie with e|e|e
  · change u=1 at e
    subst u
    apply integral_tie_parameter (t:=1/v) (by positivity) sp
    field_simp [ne_of_gt yp]
    linear_combination he
  · change v=1 at e
    subst v
    apply integral_tie_parameter (t:=1/u) (by positivity) sp
    field_simp [ne_of_gt xp]
    linear_combination he
  · change u=v at e
    subst v
    exact integral_tie_parameter xp sp (by linear_combination he)

theorem no_integral_tie {g : Grid ℤ} (hg : g∈candidates) (s : ℤ)
    (hi : 3*parameter (evenKey g)=s) :
    ¬ (tied (evenKey g) ∨ tied (oddProjective (oddKey g))) := by
  have h := normalize_mem hg
  obtain ⟨xp,yp,sp,hc⟩ := key_equations hg
  have si : 3<s := by exact_mod_cast (show (3:ℚ)<s by linarith only [hi,sp])
  have se : 3*parameter (evenKey g)=S (normalize g)/T (normalize g) := by
    let e := evenP (normalize g)
    have ep (i : Fin 3) : 0<e i :=
      mul_pos (mul_pos (h.1.2.1 _ _) (h.1.2.1 _ _)) (h.1.2.1 _ _)
    change 3*((1+(e 1/e 0)^3+(e 2/e 0)^3)/(3*(e 1/e 0)*(e 2/e 0))) =
      (e 0^3+e 1^3+e 2^3)/(e 0*e 1*e 2)
    have nz (i : Fin 3) := (ep i).ne'
    field_simp [nz]
  have forbidden : s≠5 := by
    intro e
    apply grid_sum_ne_five h
    rw [← se,hi,e] <;> norm_num
  intro ht
  rcases ht with a|a
  · exact forbidden (tie_parameter xp yp si hi a)
  · obtain ⟨ap,bp,cp⟩ := odd_positive hg
    obtain ⟨oq,or,oe,_⟩ := reverse_companion xp yp ap bp cp hc
    exact forbidden (tie_parameter oq or si (by rw [oe,hi]) a)

#print axioms second_sum_five
#print axioms grid_sum_ne_five
#print axioms no_integral_tie
end OMA.SemiMagicCubes.WholeSquareIntegralSum
