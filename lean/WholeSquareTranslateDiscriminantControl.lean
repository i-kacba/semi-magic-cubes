import WholeSquareOuterNormEight
import OneGapSiegel

/-! Primitive two-row strips with an arbitrarily large common part of
their normalized discriminants and the signed cube translation. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslateDiscriminantControl

open WholeSquareOuterNormEight (strip)
open SlopeQuarticReverse (smallSlopes small_slopes_finite)

def disc (a b c : ℤ) : ℤ := ((b-a)*(c-a)*(c-b))^2

private theorem disc_dvd {L a b c : ℤ} (h : L∣b-a) :
    L^2∣disc a b c := by
  apply pow_dvd_pow_of_dvd _ 2
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

private theorem coprime_num (t : ℚ) : IsCoprime t.num (t.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using t.reduced)

private theorem inherit_coprime {a b r : ℤ} (h : IsCoprime a b) (d : r∣a) :
    IsCoprime r b := by
  obtain ⟨x,y,e⟩ := h
  obtain ⟨q,hq⟩ := d
  refine ⟨x*q,y,?_⟩
  rw [hq] at e
  linear_combination e

/-- The normalized row on the 9,12 side only loses a factor of three.
The shared denominator still divides the gap of its first two roots. -/
theorem normalized_step {u v : ℚ} (e : v^3-u^3=(728:ℤ)) {r : ℤ}
    (rp : 0<r) (d0 : r∣9*(u.den:ℤ)) (d1 : r∣12*(u.den:ℤ)) (dn : r∣v.num) :
    r∣3 ∧ (u.den:ℤ) ∣ (12*(u.den:ℤ))/r-(9*(u.den:ℤ))/r := by
  let L : ℤ := u.den
  have den := (OneGapSiegel.common_den e).1
  have cop : IsCoprime v.num L := by simpa only [L,←den] using coprime_num v
  have cp : IsCoprime r L := inherit_coprime cop dn
  have e3 : r∣L*3 := by
    rw [show L*3=12*L-9*L by ring]
    exact dvd_sub d1 d0
  have dr : r∣(3:ℤ) := cp.dvd_of_dvd_mul_left e3
  refine ⟨dr,⟨3/r,?_⟩⟩
  apply mul_left_cancel₀ rp.ne'
  rw [mul_sub,Int.mul_ediv_cancel' d1,Int.mul_ediv_cancel' d0,
    show r*(L*(3/r))=L*(r*(3/r)) by ring,Int.mul_ediv_cancel' dr]
  ring

/-- Two complete rows have the same pair of cube gaps before content
normalization. The common square depth survives their row contents. -/
theorem normalized_discriminants {u v : ℚ} (e : v^3-u^3=(728:ℤ)) {r : ℤ}
    (rp : 0<r) (d0 : r∣9*(u.den:ℤ)) (d1 : r∣12*(u.den:ℤ)) (dn : r∣v.num) :
    let L : ℤ := u.den
    v.num^3-u.num^3=728*L^3 ∧
    (9*L)^3-L^3=728*L^3 ∧ (12*L)^3-(10*L)^3=728*L^3 ∧
    L^2 ∣ (Int.gcd
      (Int.gcd (disc L (10*L) u.num) (disc (9*L/r) (12*L/r) (v.num/r)) : ℤ)
      (728*L^3) : ℤ) := by
  dsimp only
  let L : ℤ := u.den
  have first : L^2∣disc L (10*L) u.num :=
    disc_dvd ⟨9,by ring⟩
  have second : L^2∣disc (9*L/r) (12*L/r) (v.num/r) :=
    disc_dvd (normalized_step e rp d0 d1 dn).2
  have translation : L^2∣728*L^3 := ⟨728*L,by ring⟩
  exact ⟨(OneGapSiegel.common_den e).2,by ring,by ring,
    Int.dvd_coe_gcd (Int.dvd_coe_gcd first second) translation⟩

private theorem offset_coprime (t : ℚ) (k : ℤ) :
    IsCoprime (t.num-k*(t.den:ℤ)) (t.den:ℤ) := by
  obtain ⟨x,y,h⟩ := coprime_num t
  refine ⟨x,y+x*k,?_⟩
  linear_combination h

private theorem fixed_step_after_division {L U k r : ℤ} (rp : 0<r)
    (cop : IsCoprime U L) (step : r∣k*L) (other : r∣U) : L ∣ (k*L)/r := by
  have cp : IsCoprime r L := inherit_coprime cop other
  have rk : r∣k := cp.dvd_of_dvd_mul_right step
  refine ⟨k/r,?_⟩
  apply mul_left_cancel₀ rp.ne'
  rw [Int.mul_ediv_cancel' step, show r*(L*(k/r))=L*(r*(k/r)) by ring,
    Int.mul_ediv_cancel' rk,mul_comm L k]

/-- The same large square survives division by the gcd of each row's
ordinary steps, rather than division by the gcd of its entries. -/
theorem step_discriminants {u v : ℚ} (e : v^3-u^3=(728:ℤ))
    {r s : ℤ} (rp : 0<r) (sp : 0<s)
    (r₁ : r∣9*(u.den:ℤ)) (r₂ : r∣u.num-(u.den:ℤ))
    (s₁ : s∣3*(u.den:ℤ)) (s₂ : s∣v.num-9*(u.den:ℤ)) :
    let L : ℤ := u.den
    L^2 ∣ (Int.gcd
      (Int.gcd (disc 0 (9*L/r) ((u.num-L)/r))
        (disc 0 (3*L/s) ((v.num-9*L)/s)) : ℤ) (728*L^3) : ℤ) := by
  dsimp only
  let L : ℤ := u.den
  have du := fixed_step_after_division rp (offset_coprime u 1) r₁ (by simpa using r₂)
  have den := (OneGapSiegel.common_den e).1
  have vc : IsCoprime (v.num-9*L) L := by
    simpa only [L,den] using offset_coprime v 9
  have dv := fixed_step_after_division sp vc s₁ s₂
  have dx : L^2∣disc 0 (9*L/r) ((u.num-L)/r) := disc_dvd (by simpa only [sub_zero] using du)
  have dy : L^2∣disc 0 (3*L/s) ((v.num-9*L)/s) := disc_dvd (by simpa only [sub_zero] using dv)
  exact Int.dvd_coe_gcd (Int.dvd_coe_gcd dx dy) ⟨728*L,by ring⟩

/-- An upper divisor of the same quadratic size for the control. -/
theorem normalized_gcd_upper (u : ℚ) (d : ℤ) :
    let L : ℤ := u.den
    (Int.gcd (Int.gcd (disc L (10*L) u.num) d : ℤ) (728*L^3) : ℤ) ∣ 58968*L^2 := by
  dsimp only
  let L : ℤ := u.den
  let D : ℤ := Int.gcd (Int.gcd (disc L (10*L) u.num) d : ℤ) (728*L^3)
  let R := (u.num-L)^2*(u.num-10*L)^2
  have h : IsCoprime R L :=
    ((show IsCoprime (u.num-L) L by simpa [L] using offset_coprime u 1).pow_left).mul_left
      ((offset_coprime u 10).pow_left)
  have e : disc L (10*L) u.num = 81*L^2*R := by unfold disc; dsimp [R]; ring
  have f : D∣disc L (10*L) u.num := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have g : D∣728*L^3 := Int.gcd_dvd_right _ _
  obtain ⟨a,b,z⟩ := h
  change D∣58968*L^2
  rw [show (58968:ℤ)*L^2 = (disc L (10*L) u.num)*(728*a)+(728*L^3)*(81*b) by
    rw [e]
    linear_combination -58968*L^2*z]
  exact dvd_add (f.mul_right _) (g.mul_right _)

/-- Finiteness of bounded denominators on a bounded positive arc.
The infinite supply on this arc is an external elliptic input. -/
theorem large_denominator (B : ℕ) (inf : (strip 728 13 14).Infinite) :
    ∃ p ∈ strip 728 13 14, B<p.1.den := by
  let f (p : ℚ × ℚ) := p.1-13
  let S := {p ∈ strip 728 13 14 | p.1.den≤B}
  have T : S.Finite := by
    apply Set.Finite.of_injOn (f := f) (ht := small_slopes_finite B)
    · intro p hp
      have u := hp.1.1
      have v := hp.1.2.1
      exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith,
        by simpa only [f, show (13:ℚ)=(13:ℤ) by norm_num,Rat.sub_intCast_den] using hp.2⟩
    · intro p hp q hq h
      have pe : p.1=q.1 := by dsimp [f] at h; linarith only [h]
      have qe : p.2^3=q.2^3 := by
        have u := hp.1.2.2.2
        have v := hq.1.2.2.2
        rw [pe] at u
        linarith only [u,v]
      exact Prod.ext pe ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective qe)
  obtain ⟨p,hp⟩ := (inf.sdiff T).nonempty
  exact ⟨p,hp.1,lt_of_not_ge (fun e => hp.2 ⟨hp.1,e⟩)⟩

/-- The example has no common gap content. Even the horizontal
common content divides 999 and is coprime to the clearing scale. -/
theorem gap_content {d u : ℤ} (h : IsCoprime u d) :
    (Int.gcd (999*d^3) (u^3-d^3) : ℤ) ∣ 999 ∧
      Int.gcd (Int.gcd (999*d^3) (728*d^3) : ℤ) (u^3-d^3)=1 := by
  have hc : IsCoprime (u^3) (d^3) := h.pow_left.pow_right
  have cp : IsCoprime (u^3-d^3) (d^3) := by
    obtain ⟨a,b,e⟩ := hc
    exact ⟨a,a+b,by linear_combination e⟩
  have d₀ : (Int.gcd (999*d^3) (728*d^3) : ℤ) ∣ d^3 := by
    have e := dvd_sub ((Int.gcd_dvd_right (999*d^3) (728*d^3)).mul_left 188)
      ((Int.gcd_dvd_left (999*d^3) (728*d^3)).mul_left 137)
    rwa [show 188*(728*d^3)-137*(999*d^3)=d^3 by ring] at e
  exact ⟨(inherit_coprime cp (Int.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
      (Int.gcd_dvd_left _ _), Int.isCoprime_iff_gcd_eq_one.mp (inherit_coprime cp.symm d₀)⟩

/-- The discriminant control uses genuinely distinct positive integer
roots, with the smallest represented gap growing as the cube of the scale. -/
theorem ordered_control (B : ℕ) (inf : (strip 728 13 14).Infinite) :
    ∃ L U V : ℤ, (B:ℤ)<L ∧ 0<L ∧ IsCoprime U L ∧
      12*L<U ∧ U<V ∧ V<16*L ∧
      V^3-U^3=728*L^3 ∧ (9*L)^3-L^3=728*L^3 ∧ (12*L)^3-(10*L)^3=728*L^3 ∧
      728*L^3<U^3-(10*L)^3 ∧
      Int.gcd (Int.gcd (999*L^3) (728*L^3) : ℤ) (U^3-L^3)=1 ∧
      ∀ r : ℤ, 0<r → r∣9*L → r∣12*L → r∣V →
        let G : ℤ := Int.gcd (Int.gcd (disc L (10*L) U)
          (disc (9*L/r) (12*L/r) (V/r)) : ℤ) (728*L^3)
        L^2∣G ∧ G∣58968*L^2 := by
  obtain ⟨⟨u,v⟩,hp,large⟩ := large_denominator B inf
  let L : ℤ := u.den
  let U := u.num
  let V := v.num
  have lp : 0<L := by
    change (0:ℤ)<(u.den:ℤ)
    exact_mod_cast u.den_pos
  have lpq : (0:ℚ)<L := by exact_mod_cast lp
  have e : v^3-u^3=(728:ℤ) := by simpa using hp.2.2.2
  obtain ⟨den,cubeGap⟩ := OneGapSiegel.common_den e
  have ueq : (U:ℚ)=(L:ℚ)*u := by
    simpa only [U,L,Int.cast_natCast,mul_comm] using (Rat.mul_den_eq_num u).symm
  have veq : (V:ℚ)=(L:ℚ)*v := by
    simpa only [V,L,Int.cast_natCast,den,mul_comm] using (Rat.mul_den_eq_num v).symm
  have lo : 13*L<U := by
    have d : 13*(L:ℚ)<U := by rw [ueq,mul_comm 13]; exact mul_lt_mul_of_pos_left hp.1 lpq
    exact_mod_cast d
  have qv : v<16 := by
    have m := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have cu : u^3<(14:ℚ)^3 := m hp.2.1
    have eq := e
    norm_num at eq
    have cv : v^3<(16:ℚ)^3 := by linarith only [cu,eq]
    exact m.lt_iff_lt.mp cv
  have top : V<16*L := by
    have d : (V:ℚ)<16*(L:ℚ) := by rw [veq,mul_comm 16]; exact mul_lt_mul_of_pos_left qv lpq
    exact_mod_cast d
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have gap : V^3-U^3=728*L^3 := cubeGap
  have uv : U<V := mono.lt_iff_lt.mp (by
    linarith only [gap,pow_pos lp 3])
  have wide : 728*L^3<U^3-(10*L)^3 := by
    have h : (13*L)^3<U^3 := mono lo
    nlinarith only [h,pow_pos lp 3]
  have hl : (B:ℤ)<L := by
    change (B:ℤ)<(u.den:ℤ)
    exact_mod_cast (show B<u.den from large)
  refine ⟨L,U,V,hl,lp,coprime_num u,by linarith,uv,top,
    gap,by ring,by ring,wide,(gap_content (coprime_num u)).2,?_⟩
  intro r rp d0 d1 dn
  exact ⟨(normalized_discriminants e rp d0 d1 dn).2.2.2, normalized_gcd_upper u _⟩

#print axioms OneGapSiegel.common_den
#print axioms normalized_step
#print axioms normalized_discriminants
#print axioms step_discriminants
#print axioms normalized_gcd_upper
#print axioms large_denominator
#print axioms gap_content
#print axioms ordered_control

end OMA.SemiMagicCubes.WholeSquareTranslateDiscriminantControl
