import WholeSquareTransversalWidths

/-! The fixed-corner cubic perimeter cannot have bounded identity score. -/
namespace OMA.SemiMagicCubes.WholeSquareCentrePerimeter

open ResearchClaims WholeSquareRunge
open WholeSquareCyclicContent (content_iff integral_factors transProd_factored)
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareCanonicalFibres (content computed_budget)
open WholeSquareTransversalWidths (normalized)

private theorem pair_content {x y d K : ℤ} (co : IsCoprime x d)
    (cube : y^3-x^3=K*d^3) : (Int.gcd x y:ℤ)^3 ∣ K := by
  let a : ℤ := Int.gcd x y
  have hx : a ∣ x := Int.gcd_dvd_left ..
  have hy : a ∣ y := Int.gcd_dvd_right ..
  have ca := co.of_isCoprime_of_dvd_left hx
  have e : a^3 ∣ K*d^3 := cube ▸ dvd_sub (pow_dvd_pow_of_dvd hy 3) (pow_dvd_pow_of_dvd hx 3)
  exact ((ca.pow_left (m:=3)).pow_right (n:=3)).dvd_of_dvd_mul_right e

private theorem gcd_products {m a b x y u v : ℤ}
    (h1 : m∣a*x*(b*u)) (h2 : m∣a*x*(b*v))
    (h3 : m∣a*y*(b*u)) (h4 : m∣a*y*(b*v)) :
    m∣a*b*(Int.gcd x y:ℤ)*(Int.gcd u v:ℤ) := by
  let p := Int.gcdA x y
  let q := Int.gcdB x y
  let l := Int.gcdA u v
  let r := Int.gcdB u v
  rw [Int.gcd_eq_gcd_ab x y,Int.gcd_eq_gcd_ab u v]
  change m∣a*b*(x*p+y*q)*(u*l+v*r)
  rw [show a*b*(x*p+y*q)*(u*l+v*r) =
      (a*x*(b*u))*(p*l)+(a*x*(b*v))*(p*r)+
      (a*y*(b*u))*(q*l)+(a*y*(b*v))*(q*r) by ring]
  exact dvd_add (dvd_add (dvd_add (h1.mul_right _) (h2.mul_right _)) (h3.mul_right _)) (h4.mul_right _)

theorem perimeter_content {g : Grid ℤ} {a b d e U V X Y : ℤ}
    (ha : g 0 1=a*U) (hb : g 2 1=a*V)
    (hc : g 1 0=b*X) (hd : g 1 2=b*Y)
    (cop : IsCoprime U d) (coq : IsCoprime X e)
    (h : V^3-U^3=999*d^3) (v : Y^3-X^3=728*e^3)
    (ap : 0 < a) (bp : 0 < b) (Un : U≠0) (Xn : X≠0) :
    (content g : ℤ) ≤ 6*a*b := by
  let G : ℤ := content g
  let s : ℤ := Int.gcd U V
  let t : ℤ := Int.gcd X Y
  have all := (content_iff g G).mp dvd_rfl
  have h1 := all 0 1 1 0 (by decide) (by decide)
  have h2 := all 0 1 1 2 (by decide) (by decide)
  have h3 := all 2 1 1 0 (by decide) (by decide)
  have h4 := all 2 1 1 2 (by decide) (by decide)
  rw [ha,hc] at h1
  rw [ha,hd] at h2
  rw [hb,hc] at h3
  rw [hb,hd] at h4
  have dvd := gcd_products h1 h2 h3 h4
  have su (s : ℤ) (s0 : 0 ≤ s) (h : s^3 ∣ 999) : s ≤ 3 := by
    have ub := Int.le_of_dvd (by decide : (0:ℤ)<999) h
    have sm : StrictMono (fun z : ℤ => z^3) := Odd.strictMono_pow (by decide)
    have cap : s < 10 := sm.lt_iff_lt.mp (ub.trans_lt (by decide))
    interval_cases s <;> norm_num at h <;> norm_num
  have tv (t : ℤ) (t0 : 0 ≤ t) (h : t^3 ∣ 728) : t ≤ 2 := by
    have ub := Int.le_of_dvd (by decide : (0:ℤ)<728) h
    have sm : StrictMono (fun z : ℤ => z^3) := Odd.strictMono_pow (by decide)
    have cap : t < 10 := sm.lt_iff_lt.mp (ub.trans_lt (by decide))
    interval_cases t <;> norm_num at h <;> norm_num
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  have sp : 0 < s := by
    dsimp [s,Int.gcd]
    exact_mod_cast Nat.gcd_pos_of_pos_left V.natAbs (Int.natAbs_pos.mpr Un)
  have tp : 0 < t := by
    dsimp [t,Int.gcd]
    exact_mod_cast Nat.gcd_pos_of_pos_left Y.natAbs (Int.natAbs_pos.mpr Xn)
  have le := Int.le_of_dvd (mul_pos (mul_pos (mul_pos ap bp) sp) tp) dvd
  have st : s*t ≤ 3*2 := mul_le_mul (su s s0 (pair_content cop h))
    (tv t t0 (pair_content coq v)) t0 (by decide)
  have cap := mul_le_mul_of_nonneg_left st (mul_nonneg ap.le bp.le)
  nlinarith only [le,cap]

/-- At the least clearing scale L the parameter q is the gcd of the
two rational edge denominators. A hypothetical full lift already
forces the normalized identity score to grow at least linearly. -/
theorem perimeter_identity {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {L a b d e U V X Y q : ℤ} (lp : 0 < L) (ap : 0 < a) (bp : 0 < b) (qp : 0 < q)
    (clear : L=a*b*q) (z0 : g 0 0=L) (z2 : g 2 2=12*L)
    (ha : g 0 1=a*U) (hb : g 2 1=a*V) (hc : g 1 0=b*X) (hd : g 1 2=b*Y)
    (cop : IsCoprime U d) (coq : IsCoprime X e)
    (h : V^3-U^3=999*d^3) (v : Y^3-X^3=728*e^3) :
    L*q^2 < 3*normalized g 1 := by
  let G : ℤ := content g
  let k := normalized g 1
  have Gp : 0 < G := (computed_budget (g:=g) ⟨hg,prim⟩).1
  have Un : U≠0 := by
    intro e
    have p := hg.2.1 0 1
    rw [ha,e,mul_zero] at p
    exact (lt_irrefl _ p)
  have Xn : X≠0 := by
    intro e
    have p := hg.2.1 1 0
    rw [hc,e,mul_zero] at p
    exact (lt_irrefl _ p)
  have bound : G ≤ 6*a*b := perimeter_content ha hb hc hd cop coq h v ap bp Un Xn
  have cap : G*q ≤ 6*L := by
    have d := mul_le_mul_of_nonneg_right bound qp.le
    rw [clear]
    nlinarith only [d]
  obtain ⟨u,_,fac⟩ := integral_factors hg prim
  have dvd : G^2 ∣ transProd g 1 := ⟨_,transProd_factored hg prim fac 1⟩
  have exactScore : G^2*k=transProd g 1 := Int.mul_ediv_cancel' dvd
  have central : L < g 1 1 := by
    rw [←z0]
    exact ((hg.2.2.1 0) (by decide : (0:I)<1)).trans
      ((hg.2.2.2.1 1) (by decide : (0:I)<1))
  have str : 12*L^3 < G^2*k := by
    rw [exactScore]
    change 12*L^3 < g 0 0*g 1 1*g 2 2
    rw [z0,z2]
    have lower := mul_pos (sub_pos.mpr central) (sq_pos_of_pos lp)
    nlinarith only [lower]
  have kp := pos_of_mul_pos_right ((show 0<12*L^3 by positivity).trans str) (sq_nonneg G)
  have cub := mul_lt_mul_of_pos_right str (sq_pos_of_pos qp)
  have sq := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg Gp.le qp.le) cap 2) kp.le
  apply (mul_lt_mul_iff_right₀ (show 0<12*L^2 by positivity)).mp
  nlinarith only [cub,sq]

#print axioms perimeter_content
#print axioms perimeter_identity

end OMA.SemiMagicCubes.WholeSquareCentrePerimeter
