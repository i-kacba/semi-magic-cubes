import WholeSquareIntegralFour

/-! Scaled models and exact denominator depths for a rational Hesse parameter. -/
namespace OMA.SemiMagicCubes.WholeSquareRationalHesseDescent
open WholeSquareDiscriminantPair (discriminant second oriented tate_discriminant)
open WholeSquareIntegralSumDescent (val_add_lt)

def delta (a1 a2 a3 a4 a6 : ℚ) : ℚ :=
  let b2 := a1^2+4*a2
  let b4 := 2*a4+a1*a3
  let b6 := a3^2+4*a6
  let b8 := a1^2*a6+4*a2*a6-a1*a3*a4+a2*a3^2-a4^2
  0-b2^2*b8-8*b4^3-27*b6^2+9*b2*b4*b6

theorem integral_discriminants (a b : ℚ) :
    delta a 0 (b^3) 0 0=b^9*(a^3-27*b^3) ∧
    delta a 0 (b^3) (-5*a*b^3) (-b^3*(a^3+7*b^3))=b^3*(a^3-27*b^3)^3 := by
  constructor <;> unfold delta <;> ring

theorem scaled_discriminant {a b u v : ℚ} (bn : b≠0)
    (h : v^2=discriminant (a/b) 1 u) :
    let X := b^2*u
    let Y := b^3*((v-(a/b)*u-1)/2)
    Y^2+a*X*Y+b^3*Y=X^3-5*a*b^3*X-b^3*(a^3+7*b^3) := by
  have ht := tate_discriminant (a/b) 1 u v h
  dsimp at ht ⊢
  field_simp [bn] at ht ⊢
  linear_combination ht

theorem scaled_dual {a b u v : ℚ} (bn : b≠0)
    (h : v^2=discriminant (a/b) 1 u) :
    let x := b^2*u+a^2/3
    let y := b^3*v/2
    y^2=x^3-3*((a/2)*x-(a^3-27*b^3)/18)^2 := by
  have hd := WholeSquareIntegralFour.general_dual_model h
  dsimp at hd ⊢
  field_simp [bn] at hd
  linear_combination hd/34992

theorem oriented_ordinate (a b c : ℚ) (h : a*b*c=1) :
    (oriented a b c+(a+b+c)*second a b c-1)/2=1+(a^2*b+b^2*c+c^2*a) := by
  unfold oriented second
  linear_combination (3/2)*h

theorem source_function_of_scores {b x y z : ℚ} (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    b^3*(x^3/(x*y*z))^2*(y^3/(x*y*z))=(b*x^2*y/(x*y*z))^3 := by
  field_simp

def cubeSum (x y z : ℚ) := x^3+y^3+z^3
def scaledU (b x y z : ℚ) := -b^2*second (x^3) (y^3) (z^3)/(x*y*z)^2

section Valuations
variable {p : ℕ} [Fact p.Prime]
local notation "ν" => padicValRat p

private theorem unique_low {x y z : ℚ} (xn : x≠0)
    (hy : ν x<ν y) (hz : ν x<ν z) : x+y+z≠0 ∧ ν (x+y+z)=ν x := by
  rw [add_assoc]
  by_cases hn : y+z=0
  · simpa [hn] using xn
  have hv := padicValRat.min_le_padicValRat_add (p:=p) hn
  exact val_add_lt xn hn (lt_of_lt_of_le (lt_min hy hz) hv)

private theorem low_bound {x y z : ℚ} {n : ℤ} (hn : x+y+z≠0)
    (hx : n≤ν x) (hy : n≤ν y) (hz : n≤ν z) : n≤ν (x+y+z) := by
  by_cases h : x+y=0
  · simpa [h] using hz
  exact (le_min ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h)) hz).trans
    (padicValRat.min_le_padicValRat_add hn)

private theorem cube_level (x : ℚ) : ν (x^3)=3*ν x := by
  rw [padicValRat.pow]
  norm_num

private theorem second_levels {x y z : ℚ} (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (hx : ν x=0) (hy : 0≤ν y) (hyz : ν y≤ν z) (hn : second (x^3) (y^3) (z^3)≠0) :
    3*ν y≤ν (second (x^3) (y^3) (z^3)) ∧
      (ν y<ν z → ν (second (x^3) (y^3) (z^3))=3*ν y) := by
  have xy : ν (x^3*y^3)=3*ν y := by
    rw [padicValRat.mul (pow_ne_zero _ xn) (pow_ne_zero _ yn),cube_level,cube_level,hx]
    ring
  have xz : ν (x^3*z^3)=3*ν z := by
    rw [padicValRat.mul (pow_ne_zero _ xn) (pow_ne_zero _ zn),cube_level,cube_level,hx]
    ring
  have yz : ν (y^3*z^3)=3*ν y+3*ν z := by
    rw [padicValRat.mul (pow_ne_zero _ yn) (pow_ne_zero _ zn),cube_level,cube_level]
  unfold second at hn ⊢
  constructor
  · exact low_bound hn (by omega) (by omega) (by omega)
  · intro hlt
    exact (unique_low (p:=p) (y:=x^3*z^3) (z:=y^3*z^3)
      (mul_ne_zero (pow_ne_zero _ xn) (pow_ne_zero _ yn)) (by omega) (by omega)).2.trans xy

theorem denominator_depth {b x y z : ℚ} (bn : b≠0) (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (hx : ν x=0) (hy : 0≤ν y) (hyz : ν y≤ν z)
    (hs : cubeSum x y z≠0) (hu : second (x^3) (y^3) (z^3)≠0)
    (hb : ν b=max 0 (ν (x*y*z)-ν (cubeSum x y z))) :
    ν (x*y*z)=ν b+max 0 (-ν (scaledU b x y z)/2) ∧
    (0<ν y → ν b=ν y+ν z ∧ 3*ν y≤ν (scaledU b x y z) ∧
       (ν y<ν z → ν (scaledU b x y z)=3*ν y)) := by
  have xp : x*y*z≠0 := mul_ne_zero (mul_ne_zero xn yn) zn
  have vp : ν (x*y*z)=ν y+ν z := by
    rw [padicValRat.mul (mul_ne_zero xn yn) zn,padicValRat.mul xn yn,hx,zero_add]
  have vu : ν (scaledU b x y z)=2*ν b+ν (second (x^3) (y^3) (z^3))-2*ν (x*y*z) := by
    unfold scaledU
    rw [padicValRat.div (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ bn)) hu) (pow_ne_zero _ xp),
      padicValRat.mul (neg_ne_zero.mpr (pow_ne_zero _ bn)) hu,padicValRat.neg,
      padicValRat.pow,padicValRat.pow]
    norm_num
  have vs : 0≤ν (cubeSum x y z) := by
    unfold cubeSum at hs ⊢
    exact low_bound hs (by rw [cube_level,hx]; omega) (by rw [cube_level]; omega)
      (by rw [cube_level]; omega)
  obtain ⟨hl,he⟩ := second_levels xn yn zn hx hy hyz hu
  by_cases hp : 0<ν y
  · have hs0 : ν (cubeSum x y z)=0 := by
      have h := (unique_low (p:=p) (y:=y^3) (z:=z^3) (pow_ne_zero 3 xn)
        (by rw [cube_level,cube_level,hx]; omega)
        (by rw [cube_level,cube_level,hx]; omega)).2
      simpa only [cubeSum,cube_level,hx,mul_zero] using h
    rw [hs0,sub_zero,max_eq_right (by omega)] at hb
    refine ⟨by omega, fun _ => ⟨by omega, by omega, ?_⟩⟩
    intro hlt
    rw [he hlt] at vu
    omega
  · refine ⟨?_, by omega⟩
    by_cases hz : 0<ν z
    · rw [he (by omega)] at vu
      omega
    · omega

end Valuations

theorem profile_height {a D x y z T : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : a*D=cubeSum x y z) (hT : T=max x (max y z)) :
    T^3<a*D ∧ a*D≤3*T^3 := by
  have h1 := le_max_left x (max y z)
  have h2 := (le_max_left y z).trans (le_max_right x (max y z))
  have h3 := (le_max_right y z).trans (le_max_right x (max y z))
  have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).monotone
  have bx := mono h1
  have by' := mono h2
  have bz := mono h3
  have px : 0<x^3 := pow_pos hx _
  have py : 0<y^3 := pow_pos hy _
  have pz : 0<z^3 := pow_pos hz _
  rw [hT,he]
  unfold cubeSum
  refine ⟨?_, by linarith⟩
  rcases max_cases x (max y z) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith
  · rw [h]
    rcases max_cases y z with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> linarith

def controlA : ℚ := 73/76
def controlB : ℚ := 17/38

theorem control_pair {y t : ℚ} (h : y^3=t^3+7) :
    (controlA*t)*controlB*(y/2)=(controlB*(y/2))*t*controlA ∧
    cubeSum (controlA*t) controlB (y/2)=cubeSum (controlB*(y/2)) t controlA := by
  constructor
  · ring
  · unfold cubeSum controlA controlB
    linear_combination ((1-(17/38:ℚ)^3)/8)*h

theorem control_pole {y t : ℚ} (h : y^3=t^3+7) (ht : padicValRat 5 t<0) :
    padicValRat 5 y=padicValRat 5 t ∧
    padicValRat 5 (cubeSum (controlA*t) controlB (y/2) /
      ((controlA*t)*controlB*(y/2)))=padicValRat 5 t := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have tn : t≠0 := by intro he; simp [he] at ht
  have seven : padicValRat 5 (7:ℚ)=0 := by decide +kernel
  have tv := val_add_lt (p:=5) (pow_ne_zero 3 tn) (by norm_num : (7:ℚ)≠0)
    (by rw [cube_level,seven]; omega)
  have yn : y≠0 := by intro he; exact tv.1 (by simpa [he] using h.symm)
  have yv := tv.2
  rw [← h,cube_level,cube_level] at yv
  have vy : padicValRat 5 y=padicValRat 5 t := by omega
  have aV : padicValRat 5 controlA=0 := by decide +kernel
  have bV : padicValRat 5 controlB=0 := by decide +kernel
  have two : padicValRat 5 (2:ℚ)=0 := by decide +kernel
  have an : controlA≠0 := by norm_num [controlA]
  have bn : controlB≠0 := by norm_num [controlB]
  have cn : controlA^3+1/8≠0 := by norm_num [controlA]
  have dn : controlB^3+7/8≠0 := by norm_num [controlB]
  have cV : padicValRat 5 (controlA^3+1/8)=0 := by decide +kernel
  have dV : padicValRat 5 (controlB^3+7/8)=0 := by decide +kernel
  have cv : padicValRat 5 ((controlA^3+1/8)*t^3)=3*padicValRat 5 t := by
    rw [padicValRat.mul cn (pow_ne_zero _ tn),cV,zero_add,cube_level]
  have sv := val_add_lt (p:=5) (mul_ne_zero cn (pow_ne_zero _ tn)) dn
    (by rw [cv,dV]; omega)
  have sumEq : cubeSum (controlA*t) controlB (y/2)=
      (controlA^3+1/8)*t^3+(controlB^3+7/8) := by
    unfold cubeSum
    linear_combination h/8
  have pn : (controlA*t)*controlB*(y/2)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero an tn) bn) (div_ne_zero yn (by norm_num))
  refine ⟨vy,?_⟩
  rw [sumEq,padicValRat.div sv.1 pn,sv.2,cv,
    padicValRat.mul (mul_ne_zero (mul_ne_zero an tn) bn) (div_ne_zero yn (by norm_num)),
    padicValRat.mul (mul_ne_zero an tn) bn,padicValRat.mul an tn,
    padicValRat.div yn (by norm_num),aV,bV,two,vy]
  omega

#print axioms integral_discriminants
#print axioms scaled_discriminant
#print axioms scaled_dual
#print axioms oriented_ordinate
#print axioms source_function_of_scores
#print axioms denominator_depth
#print axioms profile_height
#print axioms control_pair
#print axioms control_pole
end OMA.SemiMagicCubes.WholeSquareRationalHesseDescent
