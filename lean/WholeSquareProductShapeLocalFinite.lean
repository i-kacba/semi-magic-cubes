import WholeSquareProductShapeLocal

/-! One rational scale for a finite set of completions at a fixed shape.
The finite set may contain 3 or any prime dividing a root numerator or denominator. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape.Local
open CubeProgressions

def Passes (S : Finset Nat.Primes) (k v w h : ℚ) : Prop :=
  ∀ p ∈ S, @BoundaryAt p.val ⟨p.property⟩ k v w h

def modulus (S : Finset Nat.Primes) : ℤ := 27 * ∏ p ∈ S, (p.val:ℤ)

theorem modulus_pos (S : Finset Nat.Primes) : 0 < modulus S := by
  apply mul_pos (by decide : (0:ℤ)<27)
  exact Finset.prod_pos fun (p : Nat.Primes) _ => by exact_mod_cast p.property.pos

theorem modulus_dvd (S : Finset Nat.Primes) (p : Nat.Primes) (mem : p∈S) :
    (p.val:ℤ) ∣ modulus S :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : Nat.Primes => (p.val:ℤ)) mem) _

/-- All shapes with three nonzero cube complements at h=1 admit simultaneous
interior local lifts. The interior condition provides the two column complements. -/
theorem finite_lifts {k v w : ℚ} (ord : Ordered k v w) (extra : CubeValue (1-k))
    (cv : CubeValue (1-v)) (cw : CubeValue (1-w)) (S : Finset Nat.Primes) :
    ∃ t : ℚ, 0<t ∧ t<1/100 ∧ InRange v w (scale t) ∧ Passes S k v w (scale t) := by
  obtain ⟨x,ex⟩ := extra
  obtain ⟨y,ey⟩ := cv
  obtain ⟨z,ez⟩ := cw
  obtain ⟨kp,ku,vp,vw,wu⟩ := ord
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have xp : 0<x := mono.lt_iff_lt.mp (by simpa only [zero_pow (by decide : 3≠0),ex] using sub_pos.mpr ku)
  have yp : 0<y := mono.lt_iff_lt.mp (by simpa only [zero_pow (by decide : 3≠0),ey] using sub_pos.mpr (vw.trans wu))
  have zp : 0<z := mono.lt_iff_lt.mp (by simpa only [zero_pow (by decide : 3≠0),ez] using sub_pos.mpr wu)
  let a := x.num*y.num*z.num
  let j : ℤ := (x.den:ℤ)*y.num*z.num
  let l : ℤ := x.num*(y.den:ℤ)*z.num
  let n : ℤ := x.num*y.num*(z.den:ℤ)
  have ax : (a:ℚ)=x*(j:ℚ) := by dsimp [a,j]; push_cast; rw [←Rat.mul_den_eq_num x]; ring
  have ay : (a:ℚ)=y*(l:ℚ) := by dsimp [a,l]; push_cast; rw [←Rat.mul_den_eq_num y]; ring
  have az : (a:ℚ)=z*(n:ℚ) := by dsimp [a,n]; push_cast; rw [←Rat.mul_den_eq_num z]; ring
  have ap : 0<a := mul_pos (mul_pos (Rat.num_pos.mpr xp) (Rat.num_pos.mpr yp)) (Rat.num_pos.mpr zp)
  have np : 0<n := mul_pos (mul_pos (Rat.num_pos.mpr xp) (Rat.num_pos.mpr yp)) (by exact_mod_cast z.den_pos)
  let m := modulus S
  let q := 100*a+n
  let t := parameter a q m
  have mp : (0:ℚ) < m := by exact_mod_cast modulus_pos S
  have ar : (0:ℚ)<a := by exact_mod_cast ap
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have de : (denom q m:ℚ)=1+(100*(a:ℚ)+(n:ℚ))*(m:ℚ) := by simp [denom,q]
  have dp : (0:ℚ)<denom q m := by rw [de]; positivity
  have tp : 0<t := div_pos (mul_pos ar mp) dp
  have small : t<1/100 := by
    change (a:ℚ)*m/(denom q m:ℚ)<1/100
    apply (div_lt_iff₀ dp).mpr
    rw [de]
    nlinarith [mul_pos nr mp]
  have tz : t<z := by
    apply (div_lt_iff₀ dp).mpr
    calc (a:ℚ)*m = z*((n:ℚ)*m) := by rw [az]; ring
      _ < z*(denom q m:ℚ) := by
        apply mul_lt_mul_of_pos_left _ zp
        rw [de]
        nlinarith [mul_pos ar mp]
  have cube_small : t^3<1-w := (mono tz).trans_eq ez
  have wp := vp.trans vw
  have dpos : 0<1-t^3 := by linarith
  have range : InRange v w (scale t) := by
    refine ⟨(one_lt_div dpos).mpr (by linarith [pow_pos tp 3]),lt_min ?_ ?_⟩
    · exact one_div_lt_one_div_of_lt vp (by linarith)
    · exact one_div_lt_one_div_of_lt wp (by linarith)
  refine ⟨t,tp,small,range,?_⟩
  intro p mem
  letI : Fact p.val.Prime := ⟨p.property⟩
  apply boundary_at ⟨kp,ku,vp,vw,wu⟩ a j l n q m x y z ex ey ez ax ay az
    (modulus_dvd S p mem) (dvd_mul_right 27 _) dp.ne' range

#print axioms modulus_pos
#print axioms modulus_dvd
#print axioms finite_lifts
end OMA.SemiMagicCubes.WholeSquareProductShape.Local
