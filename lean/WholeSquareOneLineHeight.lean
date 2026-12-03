import OneGapSiegel
import PrimitiveRootGrid

/-! A one-line height estimate with arbitrary split support, retaining the
gcd cancelled when the other two row denominators are put over one scale. -/
namespace OMA.SemiMagicCubes.WholeSquareOneLineHeight

open OneGapDenominator

theorem pair_bounds {I J w : ℕ} {u z H X : ℤ}
    (wp : 0 < w) (decomp : w=I*J) (ns : ∀ p : ℕ, p.Prime → p ∣ I → p % 3 ≠ 1)
    (units : ∀ p : ℕ, p.Prime → p ∣ I → ¬ (p:ℤ) ∣ z ∧ ¬ (p:ℤ) ∣ u)
    (up : 0 < u) (uz : u < z) (Xp : 0 < X) (cap : H ≤ X^3)
    (gap : z^3-u^3=H*(w:ℤ)^3) :
    (w:ℤ)^2 < 3*X*(J:ℤ)^3 ∧ z^2 < 3*H*(J:ℤ)^3 := by
  let W : ℤ := w
  let A : ℤ := I
  let B : ℤ := J
  have IA : 0 < I := Nat.pos_of_mul_pos_right (decomp ▸ wp)
  have JB : 0 < J := Nat.pos_of_mul_pos_left (decomp ▸ wp)
  have ap : 0 < A := by dsimp [A]; exact_mod_cast IA
  have bp : 0 < B := by dsimp [B]; exact_mod_cast JB
  have Wp : 0 < W := by dsimp [W]; exact_mod_cast wp
  have dec : W=A*B := by dsimp [W,A,B]; exact_mod_cast decomp
  have zp : 0 < z := up.trans uz
  let d := z-u
  let Q := z^2+z*u+u^2
  have dp : 0 < d := sub_pos.mpr uz
  have factor : d*Q=H*W^3 := by unfold d Q W; linear_combination gap
  have norm : z^2 < Q := by unfold Q; nlinarith only [mul_pos zp up,sq_nonneg u]
  have wide : d^2 < Q := by unfold d Q; nlinarith only [mul_pos zp up]
  let M : ℤ := (I^3 / cN I : ℕ)
  obtain ⟨prod,three,branch⟩ := cN_spec I
  have hcM : (cN I:ℤ)*M=A^3 := by dsimp [M,A]; exact_mod_cast prod
  have hc3 : (cN I:ℤ) ≤ 3 := by exact_mod_cast three
  have mp : 0 < M := by
    have q : 0 ≤ M := by dsimp [M]; exact_mod_cast Nat.zero_le (I^3/cN I)
    by_contra! h
    have e : M=0 := by omega
    rw [e,mul_zero] at hcM
    exact (pow_pos ap 3).ne' hcM.symm
  have div : A^3 ∣ z^3-u^3 := by
    rw [gap]
    change A^3 ∣ H*W^3
    rw [dec,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have md : M ∣ d := inert_dvd ns units div hcM branch
  have leM : M ≤ d := Int.le_of_dvd dp md
  have spacing : A^3 ≤ 3*d := by
    rw [← hcM]
    exact mul_le_mul hc3 leM mp.le (by decide)
  have step : d < X*W := by
    have b : d^3 < (X*W)^3 := calc
      _ = d*d^2 := by ring
      _ < d*Q := mul_lt_mul_of_pos_left wide dp
      _ = H*W^3 := factor
      _ ≤ X^3*W^3 := mul_le_mul_of_nonneg_right cap (pow_nonneg Wp.le _)
      _ = _ := by ring
    exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp b
  constructor
  · have l : A^2 < 3*X*B := by
      apply lt_of_mul_lt_mul_left (a:=A) _ ap.le
      calc
        _ = A^3 := by ring
        _ ≤ 3*d := spacing
        _ < 3*(X*W) := mul_lt_mul_of_pos_left step (by decide)
        _ = _ := by rw [dec]; ring
    change W^2 < 3*X*B^3
    calc
      _ = A^2*B^2 := by rw [dec,mul_pow]
      _ < (3*X*B)*B^2 := mul_lt_mul_of_pos_right l (pow_pos bp _)
      _ = _ := by ring
  · change z^2 < 3*H*B^3
    apply lt_of_mul_lt_mul_left (a:=A^3) _ (pow_nonneg ap.le _)
    calc
      _ ≤ (3*d)*z^2 := mul_le_mul_of_nonneg_right spacing (sq_nonneg _)
      _ < (3*d)*Q := mul_lt_mul_of_pos_left norm (by positivity)
      _ = 3*(H*W^3) := by rw [←factor]; ring
      _ = _ := by rw [dec]; ring

/-- The positive rational gap need only have an integer value. No
restrictions on the number, bases or exponents of split primes enter. -/
theorem rational_pair {x y : ℚ} {H X : ℤ} {I J : ℕ}
    (xp : 0 < x) (xy : x < y) (Xp : 0 < X) (cap : H ≤ X^3)
    (gap : y^3-x^3=(H:ℚ)) (decomp : x.den=I*J)
    (ns : ∀ p : ℕ, p.Prime → p ∣ I → p % 3 ≠ 1) :
    y.den=x.den ∧ (x.den:ℤ)^2 < 3*X*(J:ℤ)^3 ∧ y.num^2 < 3*H*(J:ℤ)^3 := by
  obtain ⟨w, key⟩ := OneGapSiegel.common_den gap
  have n0 : (x.num:ℚ)=x*(x.den:ℚ) := (Rat.mul_den_eq_num x).symm
  have n1 : (y.num:ℚ)=y*(x.den:ℚ) := by rw [←w]; exact (Rat.mul_den_eq_num y).symm
  have p : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  have xy' : x.num < y.num := by
    exact_mod_cast (show (x.num:ℚ)<(y.num:ℚ) by
      rw [n0,n1]; exact mul_lt_mul_of_pos_right xy p)
  have iu : I ∣ x.den := decomp ▸ dvd_mul_right I J
  have both (q : ℕ) (pr : q.Prime) (d : q ∣ I) : ¬ (q:ℤ) ∣ y.num ∧ ¬ (q:ℤ) ∣ x.num := by
    have qd := d.trans iu
    exact ⟨not_dvd_of_coprime y.reduced pr (w ▸ qd),not_dvd_of_coprime x.reduced pr qd⟩
  exact ⟨w,pair_bounds x.den_pos decomp ns both (Rat.num_pos.mpr xp) xy' Xp cap key⟩

/-- The largest value rebuilt from a marked line and the two reduced
numerators of the other far endpoints. -/
def rebuilt (w v : ℕ) (X z t : ℤ) : ℤ :=
  max ((Nat.lcm w v:ℤ)*X)
    (max (((Nat.lcm w v/w : ℕ):ℤ)*z) (((Nat.lcm w v/v : ℕ):ℤ)*t))

/-- The integer part of the gcd which was not spent on the common split part. -/
def retainedGcd (w v a b : ℕ) : ℕ := Nat.gcd w v / Nat.gcd a b

private theorem scale_cancel {w v : ℕ} (wp : 0 < w) :
    Nat.gcd w v * (Nat.lcm w v / w)=v := by
  apply Nat.eq_of_mul_eq_mul_left wp
  calc w*(Nat.gcd w v*(Nat.lcm w v/w)) = Nat.gcd w v*((Nat.lcm w v/w)*w) := by ring
       _ = Nat.gcd w v*Nat.lcm w v := by rw [Nat.div_mul_cancel (Nat.dvd_lcm_left w v)]
       _ = _ := Nat.gcd_mul_lcm w v

/-- Combining the two shifted lines retains both their common split
part and the remaining gcd. This is stronger than the uniform J-squared cap. -/
theorem cancelled_height {w v a b : ℕ} {X z t Z : ℤ}
    (wp : 0 < w) (vp : 0 < v) (ad : a ∣ w) (bd : b ∣ v)
    (Xp : 0 < X) (zp : 0 < z) (tp : 0 < t) (Zp : 0 < Z)
    (wH : (w:ℤ)^2 < 3*X*(a:ℤ)^3) (vH : (v:ℤ)^2 < 3*X*(b:ℤ)^3)
    (zH : z^2 < 3*X^3*(a:ℤ)^3) (tH : t^2 < 3*X^3*(b:ℤ)^3)
    (scale : Z ≤ rebuilt w v X z t) :
    ((retainedGcd w v a b:ℤ)*Z)^2 < 9*X^4*(Nat.lcm a b:ℤ)^3*(Nat.gcd a b:ℤ) ∧
    Z < 3*X^2*(Nat.lcm a b:ℤ)^2 := by
  let G : ℤ := Nat.gcd w v
  let J : ℤ := Nat.lcm a b
  let E : ℤ := Nat.gcd a b
  let Q : ℤ := retainedGcd w v a b
  have ap : 0 < a := Nat.pos_of_dvd_of_pos ad wp
  have bp : 0 < b := Nat.pos_of_dvd_of_pos bd vp
  have ep : 0 < E := by dsimp [E]; exact_mod_cast (Nat.gcd_pos_of_pos_left b ap)
  have jp : 0 < J := by dsimp [J]; exact_mod_cast (Nat.lcm_pos ap bp)
  have gp : 0 < G := by dsimp [G]; exact_mod_cast (Nat.gcd_pos_of_pos_left v wp)
  have ed : Nat.gcd a b ∣ Nat.gcd w v :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left a b).trans ad) ((Nat.gcd_dvd_right a b).trans bd)
  have qe : Q*E=G := by dsimp [Q,E,G,retainedGcd]; exact_mod_cast Nat.div_mul_cancel ed
  have qp : 0 < Q := pos_of_mul_pos_left (qe.symm ▸ gp) ep.le
  have prod : E*J=(a:ℤ)*(b:ℤ) := by dsimp [E,J]; exact_mod_cast Nat.gcd_mul_lcm a b
  have EJ : E ≤ J := by
    dsimp [E,J]
    exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos ap bp) ((Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b))
  have gprod : G*(Nat.lcm w v:ℤ)=(w:ℤ)*(v:ℤ) := by dsimp [G]; exact_mod_cast Nat.gcd_mul_lcm w v
  have l : G*((Nat.lcm w v/w:ℕ):ℤ)=(v:ℤ) := by dsimp [G]; exact_mod_cast scale_cancel (v:=v) wp
  have r : G*((Nat.lcm w v/v:ℕ):ℤ)=(w:ℤ) := by
    dsimp [G]
    exact_mod_cast (by simpa only [Nat.gcd_comm w v,Nat.lcm_comm w v] using scale_cancel (v:=w) vp :
      Nat.gcd w v * (Nat.lcm w v / v)=w)
  let C := 9*X^4*((a:ℤ)*(b:ℤ))^3
  have first : (G*((Nat.lcm w v:ℤ)*X))^2<C := by
    calc
      _ = ((w:ℤ)^2*(v:ℤ)^2)*X^2 := by rw [←mul_assoc,gprod]; ring
      _ < ((3*X*(a:ℤ)^3)*(3*X*(b:ℤ)^3))*X^2 :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul'' wH vH (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos Xp)
      _ = _ := by unfold C; ring
  have other0 : (G*(((Nat.lcm w v/w:ℕ):ℤ)*z))^2<C := by
    calc
      _ = z^2*(v:ℤ)^2 := by rw [← mul_assoc,l]; ring
      _ < (3*X^3*(a:ℤ)^3)*(3*X*(b:ℤ)^3) := mul_lt_mul'' zH vH (sq_nonneg _) (sq_nonneg _)
      _ = _ := by unfold C; ring
  have other1 : (G*(((Nat.lcm w v/v:ℕ):ℤ)*t))^2<C := by
    calc
      _ = (w:ℤ)^2*t^2 := by rw [← mul_assoc,r]; ring
      _ < (3*X*(a:ℤ)^3)*(3*X^3*(b:ℤ)^3) := mul_lt_mul'' wH tH (sq_nonneg _) (sq_nonneg _)
      _ = _ := by unfold C; ring
  have cap : (G*Z)^2<C := by
    have e := pow_le_pow_left₀ (mul_nonneg gp.le Zp.le) (mul_le_mul_of_nonneg_left scale gp.le) 2
    apply e.trans_lt
    unfold rebuilt
    rcases max_choice ((Nat.lcm w v:ℤ)*X)
      (max (((Nat.lcm w v/w:ℕ):ℤ)*z) (((Nat.lcm w v/v:ℕ):ℤ)*t)) with h | h
    · rwa [h]
    · rw [h]
      rcases max_choice (((Nat.lcm w v/w:ℕ):ℤ)*z) (((Nat.lcm w v/v:ℕ):ℤ)*t) with h' | h'
      · rwa [h']
      · rwa [h']
  have key : (Q*Z)^2 < 9*X^4*J^3*E := by
    apply lt_of_mul_lt_mul_right (a:=E^2) _ (sq_nonneg _)
    calc
      _ = (G*Z)^2 := by rw [←qe]; ring
      _ < C := cap
      _ = _ := by unfold C; rw [←prod]; ring
  refine ⟨key,?_⟩
  have G1 : 1 ≤ Q := by omega
  have small : Z ≤ Q*Z := by simpa using mul_le_mul_of_nonneg_right G1 Zp.le
  have h : Z^2 < (3*X^2*J^2)^2 := by
    calc
      _ ≤ (Q*Z)^2 := pow_le_pow_left₀ Zp.le small 2
      _ < 9*X^4*J^3*E := key
      _ ≤ 9*X^4*J^3*J := mul_le_mul_of_nonneg_left EJ (by positivity)
      _ = _ := by ring
  exact lt_of_not_ge (fun e => h.not_ge (pow_le_pow_left₀ (by positivity) e 2))

#print axioms pair_bounds
#print axioms rational_pair
#print axioms cancelled_height

end OMA.SemiMagicCubes.WholeSquareOneLineHeight
