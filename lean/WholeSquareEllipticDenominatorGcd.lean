import WholeSquareCenterSlopeFilter
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-! Side pairs as rational points on elliptic curves, retaining the exact
denominator and the equation that restores the center. -/
namespace OMA.SemiMagicCubes.WholeSquareEllipticDenominatorGcd

open WholeSquareCenterSlopeFilter (equal_den_of_cube_gap)

def xCoord (x y : ℚ) : ℚ := x*y

def yCoord (x y : ℚ) : ℚ := x^3+y^3

/-- The factor 4 gives a Weierstrass model with integral coefficients. -/
theorem side_curve {x y : ℚ} {K : ℤ} (gap : y^3-x^3=(K:ℚ)) :
    (4*yCoord x y)^2=(4*xCoord x y)^3+16*(K:ℚ)^2 := by
  unfold xCoord yCoord
  rw [←gap]
  ring

/-- Before multiplying the abscissa by 4, none of the denominator cancels,
including at primes of bad reduction. -/
theorem side_den {x y : ℚ} {K : ℤ} (gap : y^3-x^3=(K:ℚ)) :
    (xCoord x y).den=x.den^2 := by
  have hd := equal_den_of_cube_gap gap
  have cop : Nat.Coprime (x.num*y.num).natAbs (x.den*y.den) := by
    rw [Int.natAbs_mul,hd]
    have hy : Nat.Coprime y.num.natAbs x.den := hd ▸ y.reduced
    exact (x.reduced.mul_right x.reduced).mul_left (hy.mul_right hy)
  have he := Rat.den_mul_den_eq_den_mul_gcd x y
  rw [cop.gcd_eq_one,mul_one,hd,←pow_two] at he
  exact he.symm

/-- The two pairs of corner-normalized side roots have the same midpoint
denominators as their abscissas, after taking square roots. -/
theorem simultaneous_den {b d f h : ℚ} {V H : ℤ}
    (vgap : h^3-b^3=(V:ℚ)) (hgap : f^3-d^3=(H:ℚ)) :
    Nat.gcd (xCoord b h).den (xCoord d f).den=(Nat.gcd b.den d.den)^2 ∧
    Nat.lcm b.den d.den * Nat.gcd b.den d.den=b.den*d.den := by
  exact ⟨by rw [side_den vgap,side_den hgap,Nat.pow_gcd_pow],
    by rw [mul_comm (Nat.lcm _ _),Nat.gcd_mul_lcm]⟩

/-- This is the exact center constraint on the lifted elliptic points.
It includes the corner data and holds over ℚ without a sign condition. -/
theorem center_iff {a b d f h i z : ℚ}
    (corner : i^3-a^3=(h^3-b^3)+(f^3-d^3)) :
    z^3=b^3+d^3-a^3 ↔ 2*z^3=yCoord b h+yCoord d f-a^3-i^3 := by
  unfold yCoord
  constructor <;> intro e <;> linarith only [corner,e]

/-- On the four signed diagonal subgroups the center level lies
strictly outside the two finite branch values of the ordinate. -/
theorem diagonal_level {a V H s t : ℚ} (ap : 0<a) (vp : 0<V) (hp : 0<H)
    (hs : |s|≤1) (ht : |t|≤1) : |s*V+t*H|<2*a^3+H+V := by
  have sv : |s*V|≤V := by
    rw [abs_mul,abs_of_pos vp]
    simpa using mul_le_mul_of_nonneg_right hs vp.le
  have th : |t*H|≤H := by
    rw [abs_mul,abs_of_pos hp]
    simpa using mul_le_mul_of_nonneg_right ht hp.le
  have le : |s*V+t*H|≤V+H := (abs_add_le _ _).trans (add_le_add sv th)
  linarith only [le,pow_pos ap 3]

/-- The product-coordinate formula, including the affine constants that
determine the ramification of the rational lift. -/
theorem lift_data {x y : ℚ} {K : ℤ} (gap : y^3-x^3=(K:ℚ)) :
    2*x^3=yCoord x y-(K:ℚ) ∧
    (xCoord x y)^3=x^3*(x^3+(K:ℚ)) := by
  unfold xCoord yCoord
  constructor
  · linarith only [gap]
  · rw [←gap]
    ring

/-- Each of the three roots is a cube root of the sum or difference of
the other two cubes and an integer. Any two denominators clear all three. -/
theorem center_den_lcms {b d z : ℚ} {A : ℤ}
    (center : z^3=b^3+d^3-(A:ℚ)) :
    b.den.lcm d.den=b.den.lcm z.den ∧
    b.den.lcm d.den=d.den.lcm z.den := by
  have hz : z.den ∣ b.den.lcm d.den := by
    apply (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    rw [←Nat.pow_lcm_pow,←Rat.den_pow,←Rat.den_pow,←Rat.den_pow,center,
      Rat.sub_intCast_den]
    exact Rat.add_den_dvd_lcm _ _
  have hb : b.den ∣ d.den.lcm z.den := by
    apply (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    have e : b^3=z^3-d^3+(A:ℚ) := by linarith only [center]
    rw [←Nat.pow_lcm_pow,←Rat.den_pow,←Rat.den_pow,←Rat.den_pow,e,
      Rat.add_intCast_den,Nat.lcm_comm]
    exact Rat.sub_den_dvd_lcm _ _
  have hd : d.den ∣ b.den.lcm z.den := by
    apply (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    have e : d^3=z^3-b^3+(A:ℚ) := by linarith only [center]
    rw [←Nat.pow_lcm_pow,←Rat.den_pow,←Rat.den_pow,←Rat.den_pow,e,
      Rat.add_intCast_den,Nat.lcm_comm]
    exact Rat.sub_den_dvd_lcm _ _
  exact ⟨Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_lcm_left ..) hd)
    (Nat.lcm_dvd (Nat.dvd_lcm_left ..) hz),
    Nat.dvd_antisymm (Nat.lcm_dvd hb (Nat.dvd_lcm_left ..))
      (Nat.lcm_dvd (Nat.dvd_lcm_right ..) hz)⟩

/-- Only powers shared by all three roots can be overcounted when the
three pairwise gcds are multiplied. In particular this product controls
the whole scale, including the unequal side-denominator powers. -/
theorem center_gcd_product {b d z : ℚ} {A : ℤ}
    (center : z^3=b^3+d^3-(A:ℚ)) :
    b.den.gcd d.den * b.den.gcd z.den * d.den.gcd z.den =
      b.den.lcm d.den * (b.den.gcd (d.den.gcd z.den))^2 := by
  let P := b.den
  let Q := d.den
  let R := z.den
  change P.gcd Q * P.gcd R * Q.gcd R = P.lcm Q * (P.gcd (Q.gcd R))^2
  have p := b.den_ne_zero
  have q := d.den_ne_zero
  have r := z.den_ne_zero
  have pq : P.gcd Q ≠ 0 := (Nat.gcd_pos_of_pos_left _ b.den_pos).ne'
  have pr : P.gcd R ≠ 0 := (Nat.gcd_pos_of_pos_left _ b.den_pos).ne'
  have qr : Q.gcd R ≠ 0 := (Nat.gcd_pos_of_pos_left _ d.den_pos).ne'
  have pqr : P.gcd (Q.gcd R) ≠ 0 := (Nat.gcd_pos_of_pos_left _ b.den_pos).ne'
  have pl : P.lcm Q ≠ 0 := Nat.lcm_ne_zero p q
  apply Nat.eq_of_factorization_eq (mul_ne_zero (mul_ne_zero pq pr) qr)
    (mul_ne_zero pl (pow_ne_zero _ pqr))
  intro e
  have fac (u v : ℕ) (nzU : u ≠ 0) (nzV : v ≠ 0) :
      (u.lcm v).factorization e=max (u.factorization e) (v.factorization e) := by
    rw [Nat.factorization_lcm nzU nzV,Finsupp.sup_apply]
  rcases center_den_lcms center with ⟨hl,hr⟩
  change P.lcm Q=P.lcm R at hl
  change P.lcm Q=Q.lcm R at hr
  have el := congrArg (fun n : ℕ => n.factorization e) hl
  have er := congrArg (fun n : ℕ => n.factorization e) hr
  rw [fac P Q p q,fac P R p r] at el
  rw [fac P Q p q,fac Q R q r] at er
  rw [Nat.factorization_mul (mul_ne_zero pq pr) qr,Nat.factorization_mul pq pr,
    Nat.factorization_mul pl (pow_ne_zero _ pqr),Nat.factorization_pow]
  simp only [Nat.factorization_gcd (a:=P) (b:=Q) p q,
    Nat.factorization_gcd (a:=P) (b:=R) p r,
    Nat.factorization_gcd (a:=Q) (b:=R) q r,
    Nat.factorization_gcd (a:=P) (b:=Q.gcd R) p qr,
    Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [fac P Q p q]
  change min (P.factorization e) (Q.factorization e) +
    min (P.factorization e) (R.factorization e) + min (Q.factorization e) (R.factorization e) =
      max (P.factorization e) (Q.factorization e) +
        2 * min (P.factorization e) (min (Q.factorization e) (R.factorization e))
  omega

/-- Polynomial form of the missing estimate. An upper bound for the
common denominator yields a bound on the lcm only with enough overlap.
Here m/n is the exponent in the common denominator estimate and s/r is
the overlap exponent. -/
theorem overlap_bound {L G C m n r s : ℕ} (Lp : 0<L) (Gp : 0<G)
    (margin : 0<s*(n-m)-m*r) (mn : m≤n)
    (gcd_bound : G^n≤C*(G*L)^m) (overlap : L^s≤G^r) :
    L^(s*(n-m)-m*r)≤C^r := by
  have e : G^(n-m)≤C*L^m := by
    have d : G^(n-m)*G^m≤(C*L^m)*G^m := by
      rw [←pow_add,Nat.sub_add_cancel mn]
      rw [mul_pow, mul_comm (G^m) (L^m), ←mul_assoc] at gcd_bound
      exact gcd_bound
    exact Nat.le_of_mul_le_mul_right d (pow_pos Gp _)
  have d : L^(s*(n-m))≤C^r*L^(m*r) := calc
    _ = (L^s)^(n-m) := pow_mul _ _ _
    _ ≤ (G^r)^(n-m) := Nat.pow_le_pow_left overlap _
    _ = (G^(n-m))^r := by rw [←pow_mul,←pow_mul,Nat.mul_comm r]
    _ ≤ (C*L^m)^r := Nat.pow_le_pow_left e _
    _ = _ := by rw [mul_pow,←pow_mul]
  have mr : m * r ≤ s * (n - m) := le_of_lt (Nat.sub_pos_iff_lt.mp margin)
  have out : L^(s*(n-m)-m*r)*L^(m*r)≤C^r*L^(m*r) := by
    rwa [←pow_add,Nat.sub_add_cancel mr]
  exact Nat.le_of_mul_le_mul_right out (pow_pos Lp _)

#print axioms side_curve
#print axioms side_den
#print axioms simultaneous_den
#print axioms center_iff
#print axioms diagonal_level
#print axioms lift_data
#print axioms center_den_lcms
#print axioms center_gcd_product
#print axioms overlap_bound

end OMA.SemiMagicCubes.WholeSquareEllipticDenominatorGcd
