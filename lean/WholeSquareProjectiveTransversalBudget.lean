import WholeSquareCanonicalAbelianIntegral

/-! An integral-section budget using the common divisor of the six transversal products. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveTransversalBudget

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareCanonicalAbelianIntegral

private theorem combine {D S x y : ℤ} (hx : D ∣ S*x) (hy : D ∣ S*y) :
    D ∣ S*(Int.gcd x y : ℤ) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u*Int.gcdA x y+v*Int.gcdB x y,?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdA x y*hu + Int.gcdB x y*hv

/-- The four transversals avoiding the complementary cell contain every
pair of exterior roots, multiplied by one fixed corner root and the scale. -/
theorem exterior_content {g : Grid ℤ} {D s a b c d L : ℤ}
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (la : a ∣ L) (lb : b ∣ L) (lc : c ∣ L) (ld : d ∣ L)
    (dv : ∀ σ, D ∣ transProd g σ) :
    D ∣ s*L*(Int.gcd (g 2 0) (g 2 1):ℤ)*(Int.gcd (g 0 2) (g 1 2):ℤ) := by
  let X := g 2 0
  let Y := g 2 1
  let U := g 0 2
  let V := g 1 2
  have clear {k x y : ℤ} (hk : k ∣ L) (hx : D ∣ s*k*x*y) : D ∣ s*L*x*y := by
    obtain ⟨l,hl⟩ := hk
    obtain ⟨z,hz⟩ := hx
    exact ⟨z*l,by rw [hl]; linear_combination l*hz⟩
  have xu : D ∣ s*L*X*U := clear ld (by
    have e := dv (Equiv.swap (0:Fin 3) 2)
    change D ∣ g 0 2*g 1 1*g 2 0 at e
    rw [sd] at e
    simpa only [X,U,mul_comm,mul_left_comm,mul_assoc] using e)
  have yu : D ∣ s*L*Y*U := clear lc (by
    have e := dv (Equiv.swap (0:Fin 3) 1 * Equiv.swap 0 2)
    change D ∣ g 0 2*g 1 0*g 2 1 at e
    rw [sc] at e
    simpa only [Y,U,mul_comm,mul_left_comm,mul_assoc] using e)
  have xv : D ∣ s*L*X*V := clear lb (by
    have e := dv (Equiv.swap (0:Fin 3) 2 * Equiv.swap 0 1)
    change D ∣ g 0 1*g 1 2*g 2 0 at e
    rw [sb] at e
    simpa only [X,V,mul_comm,mul_left_comm,mul_assoc] using e)
  have yv : D ∣ s*L*Y*V := clear la (by
    have e := dv (Equiv.swap (1:Fin 3) 2)
    change D ∣ g 0 0*g 1 2*g 2 1 at e
    rw [sa] at e
    simpa only [Y,V,mul_comm,mul_left_comm,mul_assoc] using e)
  have axis {z : ℤ} (hx : D ∣ s*L*X*z) (hy : D ∣ s*L*Y*z) :
      D ∣ s*L*(Int.gcd X Y:ℤ)*z := by
    have e := combine (S:=s*L*z) (x:=X) (y:=Y)
      (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hx)
      (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hy)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using e
  exact combine (axis xu yu) (axis xv yv)

private theorem cube_quotient {s m H : ℕ} (sp : 0<s) (dv : m^3 ∣ s^3*H) :
    (m / s.gcd m)^3 ∣ H := by
  let h := s.gcd m
  have hp : 0<h := Nat.gcd_pos_of_pos_left _ sp
  have sm : h*(s/h)=s := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left s m))
  have mm : h*(m/h)=m := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right s m))
  rw [←sm,←mm,mul_pow,mul_pow,mul_assoc] at dv
  have cancel := (mul_dvd_mul_iff_left (pow_pos hp 3).ne').mp dv
  have co : Nat.Coprime (s/h) (m/h) := Nat.coprime_div_gcd_div_gcd hp
  exact (co.symm.pow 3 3).dvd_of_dvd_mul_left cancel

private theorem triple (s x y : ℤ) :
    gcd3 s x y = (Int.gcd s (Int.gcd x y : ℤ) : ℤ) := by
  unfold gcd3
  simp only [Int.gcd, Int.natAbs_natCast, Nat.gcd_assoc]

private theorem triple_dvds (s x y : ℤ) :
    gcd3 s x y ∣ s ∧ gcd3 s x y ∣ x ∧ gcd3 s x y ∣ y := by
  rw [triple]
  have dz : (Int.gcd s (Int.gcd x y : ℤ) : ℤ) ∣ (Int.gcd x y : ℤ) := Int.gcd_dvd_right _ _
  exact ⟨Int.gcd_dvd_left _ _, dz.trans (Int.gcd_dvd_left _ _), dz.trans (Int.gcd_dvd_right _ _)⟩

private theorem triple_pos {s : ℤ} (x y : ℤ) (sp : 0<s) : 0<gcd3 s x y := by
  rw [triple]
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (Int.gcd x y : ℤ) sp.ne'

/-- The part of the exterior pair gcd left after removing its gcd with the
scale has cube dividing the fixed difference of corner cubes. -/
theorem exterior_quotient {s x y H : ℤ} (sp : 0<s) (Hpos : 0<H)
    (eq : y^3-x^3=H*s^3) :
    ∃ q : ℤ, (Int.gcd x y : ℤ)=gcd3 s x y*q ∧ q^3 ∣ H := by
  let m := Int.gcd x y
  have dvd : (m:ℤ)^3 ∣ H*s^3 := by
    rw [←eq]
    exact dvd_sub (pow_dvd_pow_of_dvd (Int.gcd_dvd_right x y) _) (pow_dvd_pow_of_dvd (Int.gcd_dvd_left x y) _)
  have dn : m^3 ∣ s.toNat^3*H.toNat := by
    have ss : (s.toNat:ℤ)=s := Int.toNat_of_nonneg sp.le
    have hh : (H.toNat:ℤ)=H := Int.toNat_of_nonneg Hpos.le
    exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_mul,Nat.cast_pow,ss,hh,mul_comm] using dvd)
  have sn : 0<s.toNat := by omega
  let h := s.toNat.gcd m
  have hs : s.natAbs=s.toNat := by omega
  have ht : gcd3 s x y=(h:ℤ) := by
    rw [triple]
    simp only [Int.gcd,Int.natAbs_natCast,hs,h,m]
  refine ⟨(m/h:ℕ),?_,?_⟩
  · rw [ht,←Nat.cast_mul]
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right s.toNat m)).symm.trans (Nat.mul_comm _ _)
  · have e := cube_quotient sn dn
    have e' : ((m/h)^3:ℕ) ∣ H.toNat := e
    simpa only [Nat.cast_pow,Int.toNat_of_nonneg Hpos.le] using Int.natCast_dvd_natCast.mpr e'

private theorem exterior_gcd_le {s x y H : ℤ} (sp : 0<s) (xp : 0<x) (Hpos : 0<H)
    (eq : y^3-x^3=H*s^3) : (Int.gcd x y:ℤ) ≤ gcd3 s x y*H := by
  have mp : (0:ℤ)<Int.gcd x y := by exact_mod_cast Int.gcd_pos_of_ne_zero_left y xp.ne'
  obtain ⟨q,hq,dq⟩ := exterior_quotient sp Hpos eq
  have hp := triple_pos x y sp
  have qp : 0<q := pos_of_mul_pos_right (hq ▸ mp) hp.le
  have qH := Int.le_of_dvd Hpos dq
  have q3 : q≤q^3 := by
    have base := mul_nonneg (show 0 ≤ q-1 by omega) (add_nonneg (sq_nonneg q) qp.le)
    nlinarith only [base]
  rw [hq]
  exact mul_le_mul_of_nonneg_left (q3.trans qH) hp.le

/-- A fixed corner shape turns one bounded transversal score into a bound
on the primitive section. The common divisor may be the gcd of all six products. -/
theorem projective_section_budget {g : Grid ℤ} (pos : ∀ i j, 0<g i j)
    {D s a b c d L B : ℤ} (gp : 0<D) (sp : 0<s) (lp : 0<L)
    (ab : a<b) (ac : a<c)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (la : a∣L) (lb : b∣L) (lc : c∣L) (ld : d∣L) (dv : ∀ σ, D ∣ transProd g σ)
    (row : (g 2 1)^3-(g 2 0)^3=(b^3-a^3)*s^3)
    (col : (g 1 2)^3-(g 0 2)^3=(c^3-a^3)*s^3)
    (last : (g 2 2)^3+(g 0 0)^3=(g 2 0)^3+(g 0 2)^3)
    (cap : g 0 1*g 1 0*g 2 2≤B*D) :
    let h := gcd3 s (g 2 0) (g 2 1)
    let j := gcd3 s (g 0 2) (g 1 2)
    ∃ n : ℤ, 0<n ∧ g 2 2*s=h*j*n ∧
      branchValue a (g 2 0/h) (g 0 2/j) (s/h) (s/j)=n^3 ∧
      n*b*c≤B*L*(b^3-a^3)*(c^3-a^3) := by
  dsimp only
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  have hp : 0<h := triple_pos _ _ sp
  have jp : 0<j := triple_pos _ _ sp
  obtain ⟨hs,hx,_⟩ := triple_dvds s (g 2 0) (g 2 1)
  obtain ⟨js,ju,_⟩ := triple_dvds s (g 0 2) (g 1 2)
  have canc {v z : ℤ} (div : v∣z) : v*(z/v)=z := by rw [mul_comm,Int.ediv_mul_cancel div]
  have e := branch_identity (a:=a) (s:=s) (e:=g 2 2) (x:=g 2 0) (u:=g 0 2)
    (h:=h) (j:=j) (by simpa only [sa,mul_comm s a] using last)
    (canc hx) (canc ju) (canc hs) (canc js)
  obtain ⟨n,en⟩ := (Int.pow_dvd_pow_iff (show (3:ℕ)≠0 by decide)).mp
    (show (h*j)^3 ∣ (g 2 2*s)^3 from ⟨_, e.symm.trans (mul_comm _ _)⟩)
  have np := pos_of_mul_pos_right (en ▸ mul_pos (pos 2 2) sp) (mul_pos hp jp).le
  have fe : branchValue a (g 2 0/h) (g 0 2/j) (s/h) (s/j)=n^3 := by
    apply mul_right_cancel₀ (pow_pos (mul_pos hp jp) 3).ne'
    calc _ = (g 2 2*s)^3 := e
         _ = n^3*(h*j)^3 := by rw [en]; ring
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have H := sub_pos.mpr (mono ab)
  have J := sub_pos.mpr (mono ac)
  have mx := exterior_gcd_le sp (pos 2 0) H row
  have mu := exterior_gcd_le sp (pos 0 2) J col
  have mx0 : (0:ℤ)≤Int.gcd (g 2 0) (g 2 1) := Int.natCast_nonneg _
  have mu0 : (0:ℤ)≤Int.gcd (g 0 2) (g 1 2) := Int.natCast_nonneg _
  have dcap : D ≤ s*L*h*j*(b^3-a^3)*(c^3-a^3) := by
    calc D ≤ s*L*(Int.gcd (g 2 0) (g 2 1):ℤ)*(Int.gcd (g 0 2) (g 1 2):ℤ) :=
           Int.le_of_dvd (mul_pos (mul_pos (mul_pos sp lp)
             (by exact_mod_cast Int.gcd_pos_of_ne_zero_left (g 2 1) (pos 2 0).ne'))
             (by exact_mod_cast Int.gcd_pos_of_ne_zero_left (g 1 2) (pos 0 2).ne'))
             (exterior_content sa sb sc sd la lb lc ld dv)
         _ = (s*L)*((Int.gcd (g 2 0) (g 2 1):ℤ)*(Int.gcd (g 0 2) (g 1 2):ℤ)) := by ring
         _ ≤ (s*L)*((h*(b^3-a^3))*(j*(c^3-a^3))) :=
           mul_le_mul_of_nonneg_left (mul_le_mul mx mu mu0 (mul_pos hp H).le) (mul_pos sp lp).le
         _ = _ := by ring
  have Bp : 0<B := pos_of_mul_pos_left ((mul_pos (mul_pos (pos 0 1) (pos 1 0)) (pos 2 2)).trans_le cap) gp.le
  refine ⟨n,np,en,fe,?_⟩
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos sp hp) jp)).mp
  calc (s*h*j)*(n*b*c) = g 0 1*g 1 0*g 2 2 := by rw [sb,sc]; linear_combination -(s*b*c)*en
     _ ≤ B*D := cap
     _ ≤ B*(s*L*h*j*(b^3-a^3)*(c^3-a^3)) := mul_le_mul_of_nonneg_left dcap Bp.le
     _ = _ := by ring

/-- Normalize the given reordered grid by its corner scale and enter the
fixed chart for the integral-points theorem. -/
theorem grid_to_projective_chart {g : Grid ℤ} (pos : ∀ i j, 0<g i j)
    {D s a b c d L B : ℤ} (gp : 0<D) (sp : 0<s) (lp : 0<L)
    (bp : 0<b) (cp : 0<c) (ab : a<b) (ac : a<c)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (la : a∣L) (lb : b∣L) (lc : c∣L) (ld : d∣L) (dv : ∀ σ, D ∣ transProd g σ)
    (row : (g 2 1)^3-(g 2 0)^3=(b^3-a^3)*s^3)
    (col : (g 1 2)^3-(g 0 2)^3=(c^3-a^3)*s^3)
    (last : (g 2 2)^3+(g 0 0)^3=(g 2 0)^3+(g 0 2)^3)
    (cap : g 0 1*g 1 0*g 2 2≤B*D) :
    (fun i j => (g i j:ℚ)/s) ∈ fixedChart a b c d ((B*L*(b^3-a^3)*(c^3-a^3))^3) := by
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  have hp := triple_pos (g 2 0) (g 2 1) sp
  have jp := triple_pos (g 0 2) (g 1 2) sp
  obtain ⟨hs,hx,hy⟩ := triple_dvds s (g 2 0) (g 2 1)
  obtain ⟨js,ju,jv⟩ := triple_dvds s (g 0 2) (g 1 2)
  obtain ⟨n,np,_,fe,lim⟩ := projective_section_budget pos gp sp lp ab ac
    sa sb sc sd la lb lc ld dv row col last cap
  have sn : (s:ℚ)≠0 := by exact_mod_cast sp.ne'
  have axial {t v : ℤ} (eq : v=s*t) : (v:ℚ)/s=t := by
    apply (div_eq_iff sn).mpr
    exact_mod_cast eq.trans (mul_comm s t)
  refine ⟨axial sa,axial sb,axial sc,axial sd,?_,?_⟩
  · simp only [div_pow,←add_div]
    exact congrArg (fun z : ℚ => z/(s:ℚ)^3) (by exact_mod_cast last)
  have clear {u x : ℤ} (dx : u∣x) : u*(x/u)=x := by rw [mul_comm,Int.ediv_mul_cancel dx]
  have part {u x : ℤ} (up : 0<u) (ds : u∣s) (dx : u∣x) :
      (x:ℚ)/s=((x/u:ℤ):ℚ)/(s/u:ℤ) := by
    have sn' := Int.ediv_pos_of_pos_of_dvd sp up.le ds
    apply (div_eq_div_iff sn (by exact_mod_cast sn'.ne')).mpr
    have eq : x*(s/u)=(x/u)*s := by linear_combination (x/u)*(clear ds) - (s/u)*(clear dx)
    exact_mod_cast eq
  have diff {u x y z : ℤ} (up : 0<u) (ds : u∣s) (dx : u∣x) (dy : u∣y)
      (e : y^3-x^3=(z^3-a^3)*s^3) :
      (y/u)^3-(x/u)^3=(z^3-a^3)*(s/u)^3 := by
    apply mul_left_cancel₀ (pow_pos up 3).ne'
    calc u^3*((y/u)^3-(x/u)^3)=(u*(y/u))^3-(u*(x/u))^3 := by ring
         _ = (z^3-a^3)*(u*(s/u))^3 := by rw [clear dy,clear dx,clear ds,e]
         _ = _ := by ring
  have small : n≤B*L*(b^3-a^3)*(c^3-a^3) := by
    have nb := mul_nonneg np.le (show 0≤b-1 by omega)
    have nc := mul_nonneg (mul_pos np bp).le (show 0≤c-1 by omega)
    nlinarith only [nb,nc,lim]
  exact ⟨g 2 0/h,g 2 1/h,g 0 2/j,g 1 2/j,s/h,s/j,
    Int.ediv_pos_of_pos_of_dvd sp hp.le hs,Int.ediv_pos_of_pos_of_dvd sp jp.le js,
    diff hp hs hx hy row,diff jp js ju jv col,(by rw [fe]; exact pow_pos np 3),
    (by rw [fe]; exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone small),
    Prod.ext (Prod.ext (part hp hs hx) (part hp hs hy)) (Prod.ext (part jp js ju) (part jp js jv))⟩

#print axioms exterior_content
#print axioms exterior_quotient
#print axioms projective_section_budget
#print axioms grid_to_projective_chart
end OMA.SemiMagicCubes.WholeSquareProjectiveTransversalBudget
