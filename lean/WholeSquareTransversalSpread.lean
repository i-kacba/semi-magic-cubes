import WholeSquareOrdinaryTransversals
import WholeSquareOuterTransfer

/-! The ordinary transversal spread and an integral secant bound retaining
the content of the two mixed strip differences on the shorter axis. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSpread

open ResearchClaims WholeSquareMixedHeight WholeSquareMixedMinor
open WholeSquareOrdinaryTransversals

def spread (g : Grid ℤ) : ℤ :=
  max (max (even g 0) (max (even g 1) (even g 2)))
      (max (odd g 0) (max (odd g 1) (odd g 2))) -
  min (min (even g 0) (min (even g 1) (even g 2)))
      (min (odd g 0) (min (odd g 1) (odd g 2)))

theorem spread_eq_outer {g : Grid ℤ} (hg : SortedRootGrid g) : spread g = outer g := by
  obtain ⟨e0o0,e0o1,o0e1,o0e2,_,_,top,o0top,o1top⟩ := strict_cross_order hg
  have oe : max (even g 0) (max (even g 1) (even g 2)) ≤ odd g 2 :=
    max_le (top 0).le (max_le (top 1).le (top 2).le)
  have eo : even g 0 ≤ min (odd g 0) (min (odd g 1) (odd g 2)) :=
    le_min e0o0.le (le_min e0o1.le (top 0).le)
  unfold spread
  rw [max_eq_right o1top.le,max_eq_right o0top.le,max_eq_right oe,
    min_eq_left (le_min (e0o0.trans o0e1).le (e0o0.trans o0e2).le),min_eq_left eo]
  simp [even,odd,ordinary,outer,Matrix.cons_val_two]
  ring

theorem height_of_spread {g : Grid ℤ} (hg : SortedRootGrid g) :
    32*g 2 2 < 5*(spread g)^3 := by
  rw [spread_eq_outer hg]
  exact WholeSquareOuterTransfer.height hg

def horizontalContent (g : Grid ℤ) : ℤ :=
  Int.gcd (m g 0 0+m g 1 0) (m g 0 1+m g 1 1)

def content (g : Grid ℤ) : ℤ :=
  if g 0 2 ≤ g 2 0 then horizontalContent g else horizontalContent (fun i j => g j i)

private theorem horizontal_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < horizontalContent g := by
  have p (i : Fin 2) : 0 < m g i 0 := by
    change 0 < g i.castSucc 1+g i.succ 0-g i.castSucc 0-g i.succ 1
    exact mixed_difference_pos _ _ _ _ (hg.2.1 _ _)
      (hg.2.2.1 i.castSucc (by decide))
      (hg.2.2.2.1 0 i.castSucc_lt_succ)
      (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ 0 1])
  have nz := (add_pos (p 0) (p 1)).ne'
  unfold horizontalContent
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ nz

private theorem horizontal_dvd_minor (g : Grid ℤ) : horizontalContent g ∣ minor g := by
  have a : horizontalContent g ∣ m g 0 0+m g 1 0 := Int.gcd_dvd_left _ _
  have b : horizontalContent g ∣ m g 0 1+m g 1 1 := Int.gcd_dvd_right _ _
  rw [show minor g = m g 0 0*(m g 0 1+m g 1 1)-m g 0 1*(m g 0 0+m g 1 0) by unfold minor; ring]
  exact dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right a _)

theorem horizontal_dvd_secant (g : Grid ℤ) :
    horizontalContent g ∣ WholeSquareSecantArea.area (g 0) (g 2) := by
  have a : horizontalContent g ∣ m g 0 0+m g 1 0 := Int.gcd_dvd_left _ _
  have b : horizontalContent g ∣ m g 0 1+m g 1 1 := Int.gcd_dvd_right _ _
  rw [show WholeSquareSecantArea.area (g 0) (g 2) =
      (g 0 2-g 0 1)*(m g 0 0+m g 1 0)-(g 0 1-g 0 0)*(m g 0 1+m g 1 1) by
    simp only [WholeSquareSecantArea.area,m,
      show (0 : Fin 2).castSucc = 0 from rfl,show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 2).succ = 1 from rfl,show (1 : Fin 2).succ = 2 from rfl]
    ring]
  exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)

theorem horizontal_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    2*horizontalContent g*(g 2 2)^2 < g 0 2*(g 0 2-g 0 0)^3 := by
  let a := g 0 0
  let b := g 0 2
  let Z := g 2 2
  let p := g 0 1-a
  let q := b-g 0 1
  let s := b-a
  let A := WholeSquareSecantArea.area (g 0) (g 2)
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have pa : 0 < a := hg.2.1 _ _
  have ab : a < b := hg.2.2.1 0 (by decide)
  have eq (i : Fin 3) : (g 2 i)^3 = (g 0 i)^3+(g 2 0^3-a^3) := by
    linarith only [hg.2.2.2.2 2 i]
  obtain ⟨ap,_,hi⟩ := WholeSquareSecantArea.secant_area (hg.2.2.1 0) (hg.2.2.1 2)
    pa (hg.2.1 2 0) (sub_pos.mpr (cube (hg.2.2.2.1 0 (by decide)))) eq
  have c := Int.le_of_dvd ap (horizontal_dvd_secant g)
  change A*Z^2 < p*q*(b^2-a^2) at hi
  have pn : p+q=s := by dsimp [p,q,s]; ring
  have wide : 4*(p*q) ≤ s^2 := by nlinarith only [sq_nonneg (p-q),pn]
  have area := mul_le_mul_of_nonneg_right wide (mul_pos (sub_pos.mpr ab) (add_pos pa (pa.trans ab))).le
  have low := mul_le_mul_of_nonneg_right c (sq_nonneg Z)
  have top := mul_lt_mul_of_pos_right (show a+b<2*b by omega) (pow_pos (sub_pos.mpr ab) 3)
  have id : b^2-a^2=s*(b+a) := by dsimp [s]; ring
  rw [id] at hi
  change 4*(p*q)*(s*(a+b)) ≤ s^2*(s*(a+b)) at area
  change (a+b)*s^3<2*b*s^3 at top
  change 2*horizontalContent g*Z^2 < b*s^3
  nlinarith only [hi,area,low,top]

private theorem transpose_parameters (g : Grid ℤ) :
    outer (fun i j => g j i) = outer g ∧ minor (fun i j => g j i) = minor g := by
  constructor
  · unfold outer; ring
  · simp only [minor,m,
      show (0 : Fin 2).castSucc = 0 from rfl,show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 2).succ = 1 from rfl,show (1 : Fin 2).succ = 2 from rfl]
    ring

private theorem deep {g : Grid ℤ} (hg : SortedRootGrid g)
    (sep : 6*g 0 0 < g 2 2) (short : g 0 2 ≤ g 2 0) :
    horizontalContent g*(g 2 2)^2*minor g < 133*(outer g)^6 := by
  let a := g 0 0
  let b := g 0 2
  let c := g 2 0
  let Z := g 2 2
  let s := b-a
  let t := c-a
  let S := outer g
  let K := minor g
  let d := horizontalContent g
  have zp : 0 < Z := hg.2.1 _ _
  have sp : 0 < s := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have pS : 0 < S := lt_of_lt_of_le (by decide : (0:ℤ)<24)
    (SpreadHeight.outer_mixed_at_least_24 hg)
  have sum : a+s+t=Z+S := by dsimp [a,b,c,Z,s,t,S,outer]; ring
  have st : s ≤ t := sub_le_sub_right short a
  have ab : a < b := hg.2.2.1 0 (by decide)
  have ac : a < c := hg.2.2.2.1 0 (by decide)
  have cz : c < Z := hg.2.2.1 2 (by decide)
  have cb : a^3+Z^3=b^3+c^3 := by linarith only [AxialSearch.rectangle hg 0 2 0 2]
  have ar : s*t < S*(Z+S) := by
    have q := area_upper (show 0<a from hg.2.1 0 0) ab ac cz cb
    have e : Z+S=b+c-a := by dsimp [Z,S,a,b,c,outer]; ring
    rw [e]
    exact q
  have tlarge : 5*(Z+S)<12*t := by omega
  have small : 5*s<12*S := by
    apply lt_of_mul_lt_mul_right _ (add_pos zp pS).le
    nlinarith only [mul_lt_mul_of_pos_left tlarge sp,mul_lt_mul_of_pos_left ar (by decide : (0:ℤ)<12)]
  have rel := WholeSquareWeightedSpan.relative hg
  change 4*a*K ≤ 31*S^2*min s t at rel
  rw [min_eq_left st] at rel
  have k := WholeSquareWeightedSpan.minor_le hg
  change 4*K ≤ S^2 at k
  have step : 4*b*K ≤ 32*S^2*s := by
    nlinarith only [rel,mul_le_mul_of_nonneg_right k sp.le,show b=a+s by dsimp [s]; ring]
  have sec : 2*d*Z^2 < b*s^3 := horizontal_height hg
  have kp := minor_pos_int hg
  have four : 0<4*K := mul_pos (by decide) kp
  have bound : 8*(d*Z^2*K) < 32*S^2*s^4 := by
    nlinarith only [mul_lt_mul_of_pos_right sec four,
      mul_le_mul_of_nonneg_right step (pow_nonneg sp.le 3)]
  have sq := pow_lt_pow_left₀ small (by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow,mul_pow] at sq
  change d*Z^2*K < 133*S^6
  nlinarith only [mul_lt_mul_of_pos_left bound (by decide : (0:ℤ)<625),
    mul_lt_mul_of_pos_left sq (by positivity : 0<32*S^2),pow_pos pS 6]

/-- Retains the mixed minor and the strip content selected by a shorter
outer root span. A larger common strip divisor improves the height cap. -/
theorem weighted_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    content g*(g 2 2)^2*minor g < 133*(spread g)^6 := by
  rw [spread_eq_outer hg]
  by_cases near : g 2 2 ≤ 6*g 0 0
  · have Kp := minor_pos_int hg
    have Zp := hg.2.1 2 2
    have Sp : 0<outer g := lt_of_lt_of_le (by decide : (0:ℤ)<24)
      (SpreadHeight.outer_mixed_at_least_24 hg)
    have cp : content g ∣ minor g := by
      unfold content
      split_ifs
      · exact horizontal_dvd_minor g
      · rw [← (transpose_parameters g).2]
        exact horizontal_dvd_minor _
    have right : 8*(g 2 2)*minor g < 90*(outer g)^3 := by
      nlinarith only [WholeSquareSharpMixedArea.height hg,mul_le_mul_of_nonneg_right near Kp.le]
    have sq := pow_lt_pow_left₀ right (by positivity) (by decide : 2 ≠ 0)
    have factor := mul_le_mul_of_nonneg_right (Int.le_of_dvd Kp cp)
      (mul_nonneg (sq_nonneg (g 2 2)) Kp.le)
    nlinarith only [sq,factor,pow_pos Sp 6]
  · unfold content
    split_ifs with h
    · exact deep hg (by omega) h
    · obtain ⟨os,ms⟩ := transpose_parameters g
      have e := deep (AxialSearch.transpose_grid hg) (by omega)
        (show g 2 0 ≤ g 0 2 by omega)
      rwa [os,ms] at e

theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < content g := by
  unfold content
  split_ifs
  · exact horizontal_pos hg
  · exact horizontal_pos (AxialSearch.transpose_grid hg)

theorem cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (saving : (spread g)^6 ≤ C*(content g*g 2 2*minor g)) :
    g 2 2 < 133*C := by
  let d := content g*g 2 2*minor g
  have dp : 0 < d := mul_pos (mul_pos (content_pos hg) (hg.2.1 2 2)) (minor_pos_int hg)
  apply (mul_lt_mul_iff_right₀ dp).mp
  calc
    d*g 2 2 = content g*(g 2 2)^2*minor g := by dsimp [d]; ring
    _ < 133*(spread g)^6 := weighted_height hg
    _ ≤ 133*(C*d) := mul_le_mul_of_nonneg_left saving (by decide)
    _ = d*(133*C) := by ring

/-- If the mixed differences are a fixed table times a common factor, the
height is at most of order the three-halves power of that factor. -/
theorem normalized_height {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ} (dp : 0 < d)
    (u : Fin 2 → Fin 2 → ℤ) (scale : ∀ i j, m g i j = d*u i j) :
    (g 2 2)^2*(u 0 0*u 1 1-u 0 1*u 1 0) <
      133*d^3*(u 0 0+u 0 1+u 1 0+u 1 1)^6 := by
  let T := u 0 0+u 0 1+u 1 0+u 1 1
  let J := u 0 0*u 1 1-u 0 1*u 1 0
  have a (i j : Fin 2) : d ∣ m g i j := ⟨u i j, scale i j⟩
  have b (i j : Fin 2) : d ∣ m (fun r s => g s r) i j := by
    change d ∣ WholeSquareMixedDistortion.mixed (fun r s => g s r) i j
    rw [WholeSquareMixedDistortion.mixed_transpose]
    exact a j i
  have dv : d ∣ content g := by
    unfold content horizontalContent
    split_ifs
    · exact Int.dvd_coe_gcd (dvd_add (a _ _) (a _ _)) (dvd_add (a _ _) (a _ _))
    · exact Int.dvd_coe_gcd (dvd_add (b _ _) (b _ _)) (dvd_add (b _ _) (b _ _))
  have K : minor g = d^2*J := by unfold minor J; simp only [scale]; ring
  have S : spread g = d*T := by
    rw [spread_eq_outer hg]
    have sum : m g 0 0+m g 0 1+m g 1 0+m g 1 1 = outer g :=
      WholeSquareMixedDistortion.mixed_sum g
    rw [← sum]
    simp only [scale]
    dsimp [T]
    ring
  have factor := mul_le_mul_of_nonneg_right (Int.le_of_dvd (content_pos hg) dv)
    (mul_nonneg (sq_nonneg (g 2 2)) (minor_pos_int hg).le)
  have h := weighted_height hg
  rw [S,K] at h
  rw [K] at factor
  change (g 2 2)^2*J < 133*d^3*T^6
  apply (mul_lt_mul_iff_left₀ (pow_pos dp 3)).mp
  calc
    ((g 2 2)^2*J)*d^3 = d*((g 2 2)^2*(d^2*J)) := by ring
    _ ≤ content g*((g 2 2)^2*(d^2*J)) := factor
    _ < 133*(d*T)^6 := by simpa only [mul_assoc] using h
    _ = (133*d^3*T^6)*d^3 := by ring

/-- Positivity and the six-divisibility of the four mixed differences
alone give no growth for the strip contents or the minor. -/
theorem low_credit_profile (n : ℤ) (hn : 2 ≤ n) :
    ∃ x y z w : ℤ, (6 ≤ x ∧ 6 ≤ y ∧ 6 ≤ z ∧ 6 ≤ w) ∧
      ((6:ℤ) ∣ x) ∧ ((6:ℤ) ∣ y) ∧ ((6:ℤ) ∣ z) ∧ ((6:ℤ) ∣ w) ∧
      x+y+z+w=24*n ∧ x*w-y*z=36 ∧
      (Int.gcd (x+z) (y+w):ℤ)=6 ∧ (Int.gcd (x+y) (z+w):ℤ)=6 := by
  let x := 6*n
  let y := 6*(n-1)
  let z := 6*(n+1)
  let w := 6*n
  have dx : (6:ℤ) ∣ x := dvd_mul_right _ _
  have dy : (6:ℤ) ∣ y := dvd_mul_right _ _
  have dz : (6:ℤ) ∣ z := dvd_mul_right _ _
  have dw : (6:ℤ) ∣ w := dvd_mul_right _ _
  have low : (6:ℤ) ∣ (Int.gcd (x+z) (y+w):ℤ) :=
    Int.dvd_coe_gcd (dvd_add dx dz) (dvd_add dy dw)
  have e : n*(y+w)-(n-1)*(x+z)=6 := by dsimp [x,y,z,w]; ring
  have high : (Int.gcd (x+z) (y+w):ℤ) ∣ 6 := by
    rw [← e]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) n)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) (n-1))
  have pos : 0 < (Int.gcd (x+z) (y+w):ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (y+w) (by dsimp [x,z]; omega)
  have same := le_antisymm (Int.le_of_dvd (by decide : (0:ℤ)<6) high) (Int.le_of_dvd pos low)
  refine ⟨x,y,z,w,by dsimp [x,y,z,w]; omega,dx,dy,dz,dw,?_,?_,same,?_⟩
  · dsimp [x,y,z,w]; ring
  · dsimp [x,y,z,w]; ring
  · simpa only [show x+y=y+w by dsimp [x,w]; ring,
      show z+w=x+z by dsimp [w,x]; ring,Int.gcd_comm (y+w) (x+z)] using same

#print axioms spread_eq_outer
#print axioms height_of_spread
#print axioms horizontal_dvd_secant
#print axioms horizontal_height
#print axioms weighted_height
#print axioms cutoff
#print axioms normalized_height
#print axioms low_credit_profile

end OMA.SemiMagicCubes.WholeSquareTransversalSpread
