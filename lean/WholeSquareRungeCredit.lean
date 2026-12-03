import WholeSquareRungeJointGrid

/-! Absolute divisors of the two determinants and the floor after using
their entire absolute values. All inequalities are cross-multiplied. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint

private theorem abs_dvd {a b : ℤ} (h : a∣b) : a∣|b| := by
  rcases le_total 0 b with hb|hb
  · simpa only [abs_of_nonneg hb] using h
  · simpa only [abs_of_nonpos hb,dvd_neg] using h

/-- Credit prime to the original content multiplies the measured gcd. -/
theorem external_factor {W d v : ℤ} (dp : 0<d) (nz : v≠0)
    (cop : IsCoprime W d) (div : W∣v) : W*d^3≤|v| *residual d v := by
  let k := (Int.gcd (d^3) v : ℤ)
  have kd : k∣d^3 := Int.gcd_dvd_left _ _
  have kp : 0<k := lt_of_le_of_ne (by dsimp [k];positivity) (by
    intro h;rw [←h,zero_dvd_iff] at kd;exact (pow_pos dp 3).ne' kd)
  have kx : k*residual d v=d^3 := by
    dsimp [k,residual]; exact Int.mul_ediv_cancel' kd
  have rp : 0<residual d v := pos_of_mul_pos_right (kx ▸ pow_pos dp 3) kp.le
  have cp := (show IsCoprime W (d^3) from cop.pow_right).of_isCoprime_of_dvd_right kd
  have prod : W*k∣v := cp.mul_dvd div (Int.gcd_dvd_right _ _)
  have le := Int.le_of_dvd (abs_pos.mpr nz) (abs_dvd prod)
  rw [←kx,←mul_assoc]
  exact mul_le_mul_of_nonneg_right le rp.le

theorem determinant_ceiling (P Q : Data) (ha : P.A=Q.A) (hb : P.B=Q.B)
    (lt : P.x*Q.d<Q.x*P.d) {d : ℤ} (p : P.d≤d) (q : Q.d≤d) :
    (P.B*d^3)^2*(|slopeDet P Q|^3*valueDet P Q)<9*P.B^9*d^12 := by
  have dp := P.dp.trans_le p
  have bp := (sizes P).1.trans (sizes P).2.1
  have hd := pow_le_pow_left₀ (mul_nonneg P.dp.le Q.dp.le) (mul_le_mul p q Q.dp.le dp.le) 3
  have up : |slopeDet P Q|^3*valueDet P Q < 9*P.B^7*d^6 := by
    nlinarith only [(joint_budget P Q ha hb lt).2,mul_le_mul_of_nonneg_left hd (show 0≤9*P.B^7 by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left up (sq_pos_of_pos (mul_pos bp (pow_pos dp 3)))]

/-- Every common absolute divisor prime to d earns four powers. The left
side uses the raw outer gap and hence exceeds W^4 Z^4 on a grid. -/
theorem credit_bound (P Q : Data) (ha : P.A=Q.A) (hb : P.B=Q.B)
    (lt : P.x*Q.d<Q.x*P.d) {d W : ℤ} (p : P.d≤d) (q : Q.d≤d) (wp : 0<W)
    (cop : IsCoprime W d) (sd : W∣slopeDet P Q) (vd : W∣valueDet P Q) :
    W^4*(P.B*d^3)^2 < 9*P.B^9*residual d (slopeDet P Q)^3*residual d (valueDet P Q) := by
  let D := slopeDet P Q
  let V := valueDet P Q
  let R := residual d D
  let S := residual d V
  have dp := P.dp.trans_le p
  have bp := (sizes P).1.trans (sizes P).2.1
  have vz : 0<V := value_separates P Q ha hb lt
  have dn : D≠0 := by
    have e := (joint_budget P Q ha hb lt).1
    change 0 < |D|^3*V at e
    intro h;rw [h] at e;norm_num at e
  have a : W*d^3≤|D| *R := external_factor dp dn cop sd
  have v : W*d^3≤V*S := by simpa only [abs_of_pos vz] using external_factor dp vz.ne' cop vd
  have wa := mul_pos wp (pow_pos dp 3)
  have h := mul_le_mul (pow_le_pow_left₀ wa.le a 3) v wa.le (pow_nonneg (wa.le.trans a) 3)
  have rp : 0<R := pos_of_mul_pos_right (wa.trans_le a) (abs_nonneg _)
  have sp : 0<S := pos_of_mul_pos_right (wa.trans_le v) vz.le
  have top := determinant_ceiling P Q ha hb lt p q
  change (P.B*d^3)^2*(|D|^3*V)<9*P.B^9*d^12 at top
  change W^4*(P.B*d^3)^2<9*P.B^9*R^3*S
  apply (mul_lt_mul_iff_left₀ (pow_pos dp 12)).mp
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (P.B*d^3)),
    mul_lt_mul_of_pos_right top (mul_pos (pow_pos rp 3) sp)]

/-- Necessary lower bound for two perpendicular line budgets before any
external credit, using only the two actual gaps and the intersection. -/
theorem perpendicular_floor {Z B C d e : ℤ} (zp : 0<Z) (dp : 0<d) (ep : 0<e)
    (b : Z^2<B*d^3) (c : Z^2<C*e^3) (inter : d*e≤Z) : Z^9<B^9*C^9 := by
  have bc := mul_lt_mul_of_pos_right b (sq_pos_of_pos zp)
  have bd := (sq_pos_of_pos zp).trans b
  have h := mul_lt_mul_of_pos_left c bd
  have de := pow_le_pow_left₀ (mul_pos dp ep).le inter 3
  have bp := pos_of_mul_pos_left bd (pow_pos dp 3).le
  have cp := pos_of_mul_pos_left ((sq_pos_of_pos zp).trans c) (pow_pos ep 3).le
  have cut : Z*Z^3<(B*C)*Z^3 := by nlinarith only [bc,h,mul_le_mul_of_nonneg_left de (mul_pos bp cp).le]
  have low := (mul_lt_mul_iff_left₀ (pow_pos zp 3)).mp cut
  simpa only [mul_pow] using (pow_lt_pow_left₀ low zp.le (by decide : 9≠0))

/-- The ceiling forces a sixth-power floor on an eight-cube control with
a macroscopic outer gap, for any admitted content. -/
theorem wide_eight_floor (P Q : Data) (ha : P.A=Q.A) (hb : P.B=Q.B)
    (lt : P.x*Q.d<Q.x*P.d) {d Z : ℤ} (p : P.d≤d) (q : Q.d≤d) (zp : 0<Z)
    (wide : Z^3≤512*(P.B*d^3)) :
    Z^6*(|slopeDet P Q|^3*valueDet P Q)<9*512^2*P.B^9*d^12 := by
  have sq := pow_le_pow_left₀ (pow_pos zp 3).le wide 2
  have cap := determinant_ceiling P Q ha hb lt p q
  nlinarith only [mul_le_mul_of_nonneg_right sq (joint_budget P Q ha hb lt).1.le,
    mul_lt_mul_of_pos_left cap (by decide : (0:ℤ)<512^2)]

#print axioms external_factor
#print axioms determinant_ceiling
#print axioms credit_bound
#print axioms perpendicular_floor
#print axioms wide_eight_floor
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
