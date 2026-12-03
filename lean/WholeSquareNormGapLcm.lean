import WholeSquareReverseLineNorm
import WholeSquareCenterSlopeFilter
import WholeSquarePellStrip
import ThreeRationalTranslates

/-! Synchronize the exact line norms with the lcm of the primitive gap contents. -/
namespace OMA.SemiMagicCubes.WholeSquareNormGapLcm

open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareOneLineHeight WholeSquarePhysicalScale
open WholeSquareReverseRowHeight WholeSquareReverseRowConjugate WholeSquareReverseLineNorm

/-- Two factors of a common gap give complementary gcd and lcm data. -/
theorem two_gap_contents {H a b A B : ℕ} (ap : 0 < a) (bp : 0 < b)
    (ea : a^3*A=H) (eb : b^3*B=H) :
    (Nat.gcd a b)^3*Nat.lcm A B=H := by
  have ha : a^3 ∣ H := ⟨A,ea.symm⟩
  have hb : b^3 ∣ H := ⟨B,eb.symm⟩
  have eA : H/a^3=A := by rw [←ea,Nat.mul_div_cancel_left _ (pow_pos ap _)]
  have eB : H/b^3=B := by rw [←eb,Nat.mul_div_cancel_left _ (pow_pos bp _)]
  rw [←eA,←eB,Nat.div_lcm_eq_div_gcd ha hb,Nat.pow_gcd_pow]
  exact Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) 3 |>.trans ha)

/-- For three line contents with gcd one the lcm recovers the raw gap
content exactly, even when the pairwise gcds are large. -/
theorem three_gap_contents {H a b c A B C : ℕ} (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ea : a^3*A=H) (eb : b^3*B=H) (ec : c^3*C=H) (prim : a.gcd (b.gcd c)=1) :
    A.lcm (B.lcm C)=H := by
  have e := two_gap_contents ap (Nat.gcd_pos_of_pos_left _ bp) ea (two_gap_contents bp cp eb ec)
  simpa only [prim,one_pow,one_mul] using e

/-- Exact overshoot in the lcm after multiplying each primitive gap
content by the integer left over from its norm divisor. -/
theorem norm_ceiling_lcm {h a b c A B C : ℕ} (u v w : ℕ)
    (ea : a^3*A=h) (eb : b^3*B=h) (ec : c^3*C=h)
    (base : A.lcm (B.lcm C)=h) :
    (A*u).lcm ((B*v).lcm (C*w)) =
      h*(u/(a^3).gcd u).lcm ((v/(b^3).gcd v).lcm (w/(c^3).gcd w)) := by
  have one {d E k : ℕ} (e : d^3*E=h) :
      h.lcm (E*k)=h*(k/(d^3).gcd k) := by
    rw [←e,mul_comm (d^3) E,Nat.lcm_mul_left,Nat.lcm_eq_mul_div,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    ring
  have join (p x y : ℕ) : (p.lcm x).lcm (p.lcm y)=p.lcm (x.lcm y) := by
    calc
      _ = p.lcm (x.lcm (p.lcm y)) := Nat.lcm_assoc ..
      _ = p.lcm (p.lcm (x.lcm y)) := by
        rw [←Nat.lcm_assoc x p y,Nat.lcm_comm x p,Nat.lcm_assoc]
      _ = _ := by rw [←Nat.lcm_assoc p p,Nat.lcm_self]
  have dh : h ∣ (A*u).lcm ((B*v).lcm (C*w)) := by
    rw [←base]
    apply Nat.lcm_dvd
    · exact (dvd_mul_right A u).trans (Nat.dvd_lcm_left ..)
    · apply Nat.lcm_dvd
      · exact (dvd_mul_right B v).trans ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..))
      · exact (dvd_mul_right C w).trans ((Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_right ..))
  calc
    _ = h.lcm ((A*u).lcm ((B*v).lcm (C*w))) := (Nat.lcm_eq_right dh).symm
    _ = (h.lcm (A*u)).lcm ((h.lcm (B*v)).lcm (h.lcm (C*w))) := by
      rw [join h (B*v) (C*w),join]
    _ = _ := by rw [one ea,one eb,one ec,Nat.lcm_mul_left,Nat.lcm_mul_left]

/-- Quotient in the content-cube divisibility. It is the normalized gap
content with exactly the cube of the other lines' common factor removed. -/
theorem other_gap_quotient {H a b c A B C : ℕ} (bp : 0<b) (cp : 0<c)
    (ea : a^3*A=H) (eb : b^3*B=H) (ec : c^3*C=H) (prim : a.gcd (b.gcd c)=1) :
    ∃ s : ℕ, A=(b.gcd c)^3*s ∧ B.lcm C=a^3*s := by
  let d := b.gcd c
  have dpos : 0<d := Nat.gcd_pos_of_pos_left _ bp
  have e := two_gap_contents bp cp eb ec
  change d^3*(B.lcm C)=H at e
  have co : Nat.Coprime (d^3) (a^3) :=
    (show Nat.Coprime a d from prim).symm.pow 3 3
  have dv : d^3 ∣ A :=
    co.dvd_of_dvd_mul_left (ea.symm ▸ (show d^3 ∣ H from ⟨_,e.symm⟩))
  obtain ⟨s,hs⟩ := dv
  refine ⟨s,hs,?_⟩
  have f : d^3*(B.lcm C)=d^3*(a^3*s) := calc
    _ = H := e
    _ = _ := by rw [←ea,hs]; ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos dpos 3) f

/-- In a full grid every normalized two-gap gcd rescales to the same raw
gcd, since the two reduced cube-gap coordinates are coprime. -/
theorem gap_content_scale {g : Grid ℤ} (hg : SortedRootGrid g) (T : Line g)
    {h K L : ℤ} (ratio : Horizontal g h L K) (co : IsCoprime L K) :
    T.d.natAbs^3 * gapContent T=h.natAbs := by
  have a : T.d^3 * normalizedGap T 1 = h*L := by
    have r := AxialSearch.rectangle hg T.r 2 1 0
    rw [T.eq 1,T.eq 0] at r
    unfold normalizedGap
    linear_combination r+ratio.1
  have b : T.d^3 * normalizedGap T 2 = h*K := by
    have r := AxialSearch.rectangle hg T.r 2 2 0
    rw [T.eq 2,T.eq 0] at r
    unfold normalizedGap
    linear_combination r+ratio.2
  rw [←Int.natAbs_pow, gapContent,←Int.gcd_mul_left,a,b,Int.gcd_mul_left,
    Int.isCoprime_iff_gcd_eq_one.mp co,mul_one]

private theorem three_contents_primitive {g : Grid ℤ} (prim : Primitive g)
    (T : I → Line g) (rows : ∀ i, (T i).r=i) :
    (T 0).d.natAbs.gcd ((T 1).d.natAbs.gcd (T 2).d.natAbs)=1 := by
  by_contra e
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd e
  apply prim p hp
  have a := pd.trans (Nat.gcd_dvd_left ..)
  have bc := pd.trans (Nat.gcd_dvd_right ..)
  have b := bc.trans (Nat.gcd_dvd_left ..)
  have c := bc.trans (Nat.gcd_dvd_right ..)
  have d (i : I) : p ∣ (T i).d.natAbs := by fin_cases i <;> assumption
  intro i j
  have eq := (T i).eq j
  rw [rows i] at eq
  exact eq ▸ (Int.ofNat_dvd_left.mpr (d i)).mul_right _

theorem grid_gap_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (T : I → Line g) (rows : ∀ i, (T i).r=i)
    {h K L : ℤ} (ratio : Horizontal g h L K) (co : IsCoprime L K) :
    (gapContent (T 0)).lcm ((gapContent (T 1)).lcm (gapContent (T 2)))=h.natAbs ∧
    ∃ s : ℕ, gapContent (T 2)=((T 0).d.natAbs.gcd (T 1).d.natAbs)^3*s ∧
      (gapContent (T 0)).lcm (gapContent (T 1))=(T 2).d.natAbs^3*s := by
  have p (i : I) : 0 < (T i).d.natAbs := Int.natAbs_pos.mpr (T i).pos.ne'
  have e (i : I) := gap_content_scale hg (T i) ratio co
  have u := three_contents_primitive prim T rows
  refine ⟨three_gap_contents (p 0) (p 1) (p 2) (e 0) (e 1) (e 2) u,?_⟩
  have v : (T 2).d.natAbs.gcd ((T 0).d.natAbs.gcd (T 1).d.natAbs)=1 := by
    rw [Nat.gcd_comm (T 2).d.natAbs, Nat.gcd_assoc]
    exact u
  exact other_gap_quotient (p 0) (p 1) (e 2) (e 0) (e 1) v

/-- The norm equations identify the entire normalized gap content.
The residual multiplier is an integer and records exactly the use of
the bound d | 3Q. -/
theorem line_gap_norm {x y z t m n K L H : ℤ} (xp : 0 < x) (tp : 0 < t)
    (mp : 0 < m) (mn : m < n) (kp : 0 < K) (co : IsCoprime z t)
    (left : y=x+t*m) (right : z=x+t*n) (first : y^3-x^3=H*L) (outer : z^3-x^3=H*K) :
    let G := coefficientContent K L m n
    let d : ℤ := Int.gcd (x+y+z) (z*n+x*(n-m))
    let Q := m^2-m*n+n^2
    0 < G ∧ z^2*G < 3*K*m*(n-m)*d ∧
    H*G=3*t*m*n*(n-m)*d ∧
    ∃ k : ℤ, 0<k ∧ 3*Q=d*k ∧ (H*G)*k=9*t*m*n*(n-m)*Q := by
  let G := coefficientContent K L m n
  let d : ℤ := Int.gcd (x+y+z) (z*n+x*(n-m))
  let Q := m^2-m*n+n^2
  have ratio : K*(y^3-x^3)=L*(z^3-x^3) := by rw [first,outer]; ring
  have q := line_norms xp tp mp mn kp co left right ratio
  have c : G*(z^2+x*z+x^2)=3*K*m*(n-m)*d := q.1
  have gp : 0<G := q.2.2.2.2.1
  have np := mp.trans mn
  have zp : 0<z := by rw [right]; positivity
  have strict : z^2*G < 3*K*m*(n-m)*d := by
    rw [←c,mul_comm (z^2)]
    exact mul_lt_mul_of_pos_left (by nlinarith only [mul_pos xp zp,sq_nonneg x]) gp
  have factor : z^3-x^3=t*n*(z^2+x*z+x^2) := by rw [right]; ring
  have identity : H*G=3*t*m*n*(n-m)*d := by
    apply mul_left_cancel₀ kp.ne'
    linear_combination -G*outer + G*factor + (t*n)*c
  have fv := conjugate_factor xp tp mp mn kp co left right ratio
  have vd : d ∣ 3*Q := by
    have sq : n^2-n*(n-m)+(n-m)^2=Q := by dsimp [Q]; ring
    rw [←sq]
    exact fv.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k,hk⟩ := vd
  have dp : 0<d := by
    dsimp [d]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (show x+y+z≠0 by
      have yp : 0<y := by rw [left]; positivity
      exact (by positivity : 0<x+y+z).ne')
  have lp : 0<n-m := sub_pos.mpr mn
  have qp : 0<Q := by dsimp [Q]; rw [show m^2-m*n+n^2=m^2+n*(n-m) by ring]; positivity
  have kp' : 0<k := pos_of_mul_pos_right (hk ▸ mul_pos (by decide : (0:ℤ)<3) qp) dp.le
  refine ⟨gp,strict,identity,k,kp',hk,?_⟩
  rw [identity]
  linear_combination -(3*t*m*n*(n-m))*hk

/-- The first two norm identities together with the gap-content identity
recover both cube gaps. The third norm follows from their difference. -/
theorem recover_gaps {x y z t m n K L H G d : ℤ} (gp : 0<G)
    (left : y=x+t*m) (right : z=x+t*n)
    (hn₁ : G*(y^2+x*y+x^2)=3*L*n*(n-m)*d)
    (hn₂ : G*(z^2+x*z+x^2)=3*K*m*(n-m)*d)
    (gap : H*G=3*t*m*n*(n-m)*d) :
    y^3-x^3=H*L ∧ z^3-x^3=H*K := by
  have a : y^3-x^3=(t*m)*(y^2+x*y+x^2) := by rw [left]; ring
  have b : z^3-x^3=(t*n)*(z^2+x*z+x^2) := by rw [right]; ring
  constructor
  · apply mul_left_cancel₀ gp.ne'
    linear_combination G*a+(t*m)*hn₁-L*gap
  · apply mul_left_cancel₀ gp.ne'
    linear_combination G*b+(t*n)*hn₂-K*gap

private theorem scale_den {q : ℚ} {w : ℕ} (wp : 0<w) {a : ℤ}
    (eq : (w:ℚ)*q=(a:ℚ)) : q.den∣w := by
  exact ⟨_,(WholeSquareCenterSlopeFilter.scale_content wp eq).symm⟩

/-- All reduced widths on a parallel primitive line agree. Their exact
value is the reduced denominator of the ratio of the two line contents. -/
theorem width_exact {g : Grid ℤ} (hg : SortedRootGrid g) (A B : Line g)
    (cop : ∃ u v w : ℤ, u*B.a 0+v*B.a 1+w*B.a 2=1) :
    width g A.d B.r=A.d.natAbs/Int.gcd A.d B.d := by
  let q : ℚ := (B.d:ℚ)/(A.d:ℚ)
  let W := width g A.d B.r
  have eq (j : I) : root g A.d B.r j = q*(B.a j:ℤ) := by
    unfold root q
    rw [B.eq]
    push_cast
    ring
  have qden : q.den=A.d.natAbs/Int.gcd A.d B.d := by
    dsimp [q]
    rw [←Rat.divInt_eq_div,Rat.den_divInt,if_neg A.pos.ne',Int.gcd_comm]
  change W=_
  rw [←qden]
  have dvd₁ : W∣q.den := by
    have d : (W:ℤ) ∣ (q.den:ℤ) := by
      unfold W width
      rw [eq]
      have r : q*(B.a 0:ℤ)=((q.num*B.a 0:ℤ):ℚ)/(q.den:ℚ) := by
        calc
          _ = ((q.num:ℚ)/(q.den:ℚ))*(B.a 0:ℤ) := by rw [q.num_div_den]
          _ = _ := by push_cast; ring
      rw [r]
      simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd (q.num*B.a 0) (q.den:ℤ)
    exact_mod_cast d
  have wpos : 0<W := (root g A.d B.r 0).den_pos
  obtain ⟨u,v,w,h⟩ := cop
  have lifts (j : I) :
      (W:ℚ)*(q*(B.a j:ℤ))=((root g A.d B.r j).num:ℚ) := by
    rw [←eq]
    change (width g A.d B.r:ℚ)*root g A.d B.r j=_
    rw [←same_width hg A B.r j,mul_comm]
    exact Rat.mul_den_eq_num _
  have s : (W:ℚ)*q =
      ((u*(root g A.d B.r 0).num+v*(root g A.d B.r 1).num+
        w*(root g A.d B.r 2).num:ℤ):ℚ) := by
    have hq := congrArg (fun a : ℤ => (a:ℚ)) h
    push_cast at hq ⊢
    linear_combination -(W:ℚ)*q*hq + (u:ℚ)*lifts 0+(v:ℚ)*lifts 1+(w:ℚ)*lifts 2
  exact Nat.dvd_antisymm dvd₁ (scale_den wpos s)

/-- Cubing the width transmits exactly the quotient of one normalized
gap content by the gcd of the two normalized gap contents. -/
theorem width_gap_factor {H a b A B : ℕ} (ap : 0<a)
    (ea : a^3*A=H) (eb : b^3*B=H) :
    (a/a.gcd b)^3 * A.gcd B=B := by
  let d := a.gcd b
  let u := a/d
  let v := b/d
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ ap
  have eu : u*d=a := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have ev : v*d=b := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd dp
  have cross : u^3*A=v^3*B := by
    have e := ea.trans eb.symm
    rw [←eu,←ev,mul_pow,mul_pow] at e
    apply Nat.eq_of_mul_eq_mul_left (pow_pos dp 3)
    calc
      _ = (u^3*d^3)*A := by ring
      _ = (v^3*d^3)*B := e
      _ = _ := by ring
  have dt : u^3∣B := (uv.pow 3 3).dvd_of_dvd_mul_left ⟨A,cross.symm⟩
  obtain ⟨s,e⟩ := dt
  have up : 0<u := Nat.div_gcd_pos_of_pos_left _ ap
  have f : A=v^3*s := by
    rw [e] at cross
    apply Nat.eq_of_mul_eq_mul_left (pow_pos up 3)
    calc _ = _ := cross
         _ = _ := by ring
  change u^3*A.gcd B=B
  rw [f,e,Nat.gcd_mul_right,(uv.symm.pow 3 3).gcd_eq_one,one_mul]

/-- At the far line the exact weighted height is recovered from the
primitive gap ratios, with the original width gcd retained. -/
theorem weighted_height_gap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A B C : Line g) (far : A.r=2) (hb : B.r=leftCol A.r) (hc : C.r=rightCol A.r)
    (bprim : ∃ u v w : ℤ, u*B.a 0+v*B.a 1+w*B.a 2=1)
    (cprim : ∃ u v w : ℤ, u*C.a 0+v*C.a 1+w*C.a 2=1)
    {h K L : ℤ} (ratio : Horizontal g h L K) (co : IsCoprime L K) :
    let w := (width g A.d B.r).gcd (width g A.d C.r)
    (g 2 2*(w:ℤ))^3 * ((gapContent A).gcd (gapContent B):ℤ) *
        ((gapContent A).gcd (gapContent C):ℤ)=
      (A.a 2)^3*(gapContent B:ℤ)*(gapContent C:ℤ) ∧
    g 2 2*(w:ℤ) < A.a 2*B.a 2*C.a 2 := by
  let u := width g A.d B.r
  let v := width g A.d C.r
  have wB : u^3*(gapContent A).gcd (gapContent B)=gapContent B := by
    dsimp [u]
    rw [width_exact hg A B bprim]
    exact width_gap_factor (Int.natAbs_pos.mpr A.pos.ne')
      (gap_content_scale hg A ratio co) (gap_content_scale hg B ratio co)
  have wC : v^3*(gapContent A).gcd (gapContent C)=gapContent C := by
    dsimp [v]
    rw [width_exact hg A C cprim]
    exact width_gap_factor (Int.natAbs_pos.mpr A.pos.ne')
      (gap_content_scale hg A ratio co) (gap_content_scale hg C ratio co)
  have wBi : (u:ℤ)^3*((gapContent A).gcd (gapContent B):ℤ)=gapContent B := by exact_mod_cast wB
  have wCi : (v:ℤ)^3*((gapContent A).gcd (gapContent C):ℤ)=gapContent C := by exact_mod_cast wC
  have dl : A.d=(u.lcm v:ℤ) := by
    dsimp [u,v]
    rw [hb,hc]
    exact scale_eq_lcm hg A prim
  have zi : g 2 2=A.d*A.a 2 := by simpa only [far] using A.eq 2
  have id : A.d*(u.gcd v:ℤ)=(u:ℤ)*(v:ℤ) := by
    rw [dl]
    exact_mod_cast Nat.lcm_mul_gcd u v
  have height : g 2 2*(u.gcd v:ℤ)=A.a 2*((u:ℤ)*(v:ℤ)) := by
    calc _ = (A.d*(u.gcd v:ℤ))*A.a 2 := by rw [zi]; ring
         _ = _ := by rw [id]; ring
  refine ⟨?_,height_with_width_gcd hg prim A B C far hb hc⟩
  change (g 2 2*(u.gcd v:ℤ))^3*((gapContent A).gcd (gapContent B):ℤ)*
      ((gapContent A).gcd (gapContent C):ℤ) = _
  rw [height]
  calc
    _ = (A.a 2)^3*(((u:ℤ)^3*((gapContent A).gcd (gapContent B):ℤ))*
        ((v:ℤ)^3*((gapContent A).gcd (gapContent C):ℤ))) := by ring
    _ = _ := by rw [wBi,wCi]; ring

/-- Use all three exact norm bounds with the retained gcd of widths. -/
theorem three_norm_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A B C : Line g) (far : A.r=2) (hb : B.r=leftCol A.r) (hc : C.r=rightCol A.r)
    {G₀ G₁ G₂ U₀ U₁ U₂ : ℤ} (g₀ : 0<G₀) (g₁ : 0<G₁) (g₂ : 0<G₂)
    (a : (A.a 2)^2*G₀<U₀) (b : (B.a 2)^2*G₁<U₁) (c : (C.a 2)^2*G₂<U₂) :
    let w := (width g A.d B.r).gcd (width g A.d C.r)
    (g 2 2*(w:ℤ))^2*(G₀*G₁*G₂)<U₀*U₁*U₂ := by
  let w := (width g A.d B.r).gcd (width g A.d C.r)
  have ht := height_with_width_gcd hg prim A B C far hb hc
  change g 2 2*(w:ℤ) < _ at ht
  have p : 0≤g 2 2*(w:ℤ) := mul_nonneg (hg.2.1 2 2).le (by positivity)
  have s := pow_lt_pow_left₀ ht p (by decide : (2:ℕ)≠0)
  have low := mul_lt_mul_of_pos_right s (mul_pos (mul_pos g₀ g₁) g₂)
  have ap : 0≤(A.a 2)^2*G₀ := mul_nonneg (sq_nonneg _) g₀.le
  have bp : 0≤(B.a 2)^2*G₁ := mul_nonneg (sq_nonneg _) g₁.le
  have cp : 0≤(C.a 2)^2*G₂ := mul_nonneg (sq_nonneg _) g₂.le
  have m := mul_lt_mul'' (mul_lt_mul'' a b ap bp) c (mul_nonneg ap bp) cp
  calc
    _ < (A.a 2*B.a 2*C.a 2)^2*(G₀*G₁*G₂) := low
    _ = ((A.a 2)^2*G₀*((B.a 2)^2*G₁))*((C.a 2)^2*G₂) := by ring
    _ < _ := m

/-- An exact primitive row with unbounded gap content and norm multiplier.
Repeating it on the three positions satisfies all synchronization
identities with unit widths. Strict progression of the starts is absent. -/
theorem repetition_control {r : ℤ} (rp : 0<r) :
    let x := r^2
    let y := r*(r+1)
    let z := (r+1)^2
    let m := r
    let n := 2*r+1
    let K := r^3+(r+1)^3
    let L := r^3
    let H := 3*r^2+3*r+1
    let d : ℤ := Int.gcd (x+y+z) (z*n+x*(n-m))
    let G := coefficientContent K L m n
    IsCoprime x z ∧ IsCoprime L K ∧ x<y ∧ y<z ∧
    y^3-x^3=H*L ∧ z^3-x^3=H*K ∧
    G*(z^2+x*z+x^2)=3*K*m*(n-m)*d ∧
    G*(y^2+x*y+x^2)=3*L*n*(n-m)*d ∧
    G*(z^2+y*z+y^2)=3*(K-L)*m*n*d ∧
    d=H ∧ H*G=3*m*n*(n-m)*d ∧ r<z ∧ r<H := by
  dsimp only
  have rr : IsCoprime r (r+1) := ⟨-1,1,by ring⟩
  have co : IsCoprime (r^3) ((r+1)^3) := rr.pow_left.pow_right
  have l : r*(r+1)=r^2+1*r := by ring
  have o : (r+1)^2=r^2+1*(2*r+1) := by ring
  have a : (r*(r+1))^3-(r^2)^3=(3*r^2+3*r+1)*r^3 := by ring
  have b : ((r+1)^2)^3-(r^2)^3=(3*r^2+3*r+1)*(r^3+(r+1)^3) := by ring
  have step : r<2*r+1 := by omega
  have hK : 0<r^3+(r+1)^3 := by positivity
  have rel : (r^3+(r+1)^3)*((r*(r+1))^3-(r^2)^3)=r^3*(((r+1)^2)^3-(r^2)^3) := by
    rw [a,b]
    ring
  have norms := line_norms (pow_pos rp 2) (by decide : (0:ℤ)<1)
    rp step hK (show IsCoprime ((r+1)^2) 1 from ⟨0,1,by ring⟩) l o rel
  have line := line_gap_norm (pow_pos rp 2) (by decide : (0:ℤ)<1)
    rp step hK (show IsCoprime ((r+1)^2) 1 from ⟨0,1,by ring⟩) l o a b
  have den : (Int.gcd (r^2+r*(r+1)+(r+1)^2)
      ((r+1)^2*(2*r+1)+r^2*(2*r+1-r)):ℤ)=3*r^2+3*r+1 := by
    have d : r^2+r*(r+1)+(r+1)^2 ∣ (r+1)^2*(2*r+1)+r^2*(2*r+1-r) :=
      ⟨r+1,by ring⟩
    rw [Int.gcd_eq_left_iff_dvd (by positivity) |>.mpr d]
    ring
  have co' : IsCoprime (r^3) (r^3+(r+1)^3) := by
    obtain ⟨u,v,e⟩ := co
    exact ⟨u-v,v,by linear_combination e⟩
  refine ⟨rr.pow_left.pow_right,co',by linarith only [l,rp],by linarith only [l,o,rp],
    a,b,norms.1,norms.2.1,norms.2.2.1,den,?_,?_,?_⟩
  · simpa only [mul_one] using line.2.2.1
  · nlinarith only [sq_nonneg r,rp]
  · nlinarith only [sq_nonneg r,rp]

/-- Three distinct starts with the synchronized norm equations already
supply an official square. No vertical norm equations need to be added
to turn the synchronized line problem into the original problem. -/
theorem square_of_aligned_norms (x y z c t m n G D H : I → ℤ)
    {h K L : ℤ} (hp : 0<h) (lp : 0<L) (lk : L<K)
    (xp : ∀ i, 0<x i) (cp : ∀ i, 0<c i) (gp : ∀ i, 0<G i)
    (left : ∀ i, y i=x i+t i*m i) (right : ∀ i, z i=x i+t i*n i)
    (hn₁ : ∀ i, G i*((y i)^2+x i*y i+(x i)^2)=3*L*n i*(n i-m i)*D i)
    (hn₂ : ∀ i, G i*((z i)^2+x i*z i+(x i)^2)=3*K*m i*(n i-m i)*D i)
    (gap : ∀ i, H i*G i=3*t i*m i*n i*(n i-m i)*D i)
    (sync : ∀ i, (c i)^3*H i=h)
    (starts : Function.Injective (fun i => c i*x i)) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  let a (i : I) : ℚ := ((c i*x i:ℤ):ℚ)^3
  apply ThreeRationalTranslates.official_iff_three_starts.mpr
  refine ⟨(h*L:ℤ),(h*K:ℤ),by exact_mod_cast mul_pos hp lp,
    by exact_mod_cast mul_lt_mul_of_pos_left lk hp,a,?_,?_⟩
  · intro i j e
    apply starts
    have d := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective e
    exact_mod_cast d
  · intro i
    obtain ⟨e,f⟩ := recover_gaps (gp i) (left i) (right i) (hn₁ i) (hn₂ i) (gap i)
    have one : (c i*y i)^3=(c i*x i)^3+h*L := by
      rw [mul_pow,mul_pow,←sync i]
      linear_combination (c i)^3*e
    have two : (c i*z i)^3=(c i*x i)^3+h*K := by
      rw [mul_pow,mul_pow,←sync i]
      linear_combination (c i)^3*f
    have p : 0<a i := by
      exact pow_pos (by exact_mod_cast mul_pos (cp i) (xp i)) 3
    refine ⟨p,⟨(c i*x i:ℤ),rfl⟩,⟨(c i*y i:ℤ),?_⟩,⟨(c i*z i:ℤ),?_⟩⟩
    · dsimp only [a]
      exact_mod_cast one
    · dsimp only [a]
      exact_mod_cast two

/-- Two distinct starts can remain exact at unbounded height, while the
third start repeats the second. Both cube gaps are constant on the three positions. -/
theorem two_started_control (C : ℤ) :
    ∃ g : Grid ℤ, Primitive g ∧ (∀ i j, 0<g i j) ∧ (∀ i, StrictMono (g i)) ∧
      g 0 0<g 1 0 ∧ g 1=g 2 ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧ C<g 2 2 := by
  obtain ⟨s,hs,pr,large,_⟩ := WholeSquarePellStrip.arbitrarily_large_gaps (C^3)
  let f : I → Fin 2 := ![0,1,1]
  let g : Grid ℤ := fun i j => s j (f i)
  have p : Primitive g := by
    intro q hq h
    apply pr q hq
    intro i j
    fin_cases j
    · exact h 0 i
    · exact h 1 i
  have height : C^3<s 2 1^3 := by
    have h := large _ (WholeSquarePellStrip.vertical_axial hs 1 (by decide : (0:I)<2))
    exact h.trans (sub_lt_self _ (pow_pos (hs.2.1 0 1) 3))
  refine ⟨g,p,fun i j => hs.2.1 j _,fun i => hs.2.2.2.1 (f i),
    hs.2.2.1 0 (by decide),rfl,?_,?_⟩
  · intro i j
    change s j (f i)^3+s 0 0^3=s 0 (f i)^3+s j 0^3
    exact (hs.2.2.2.2 j (f i)).trans (add_comm _ _)
  · exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp height

#print axioms two_gap_contents
#print axioms three_gap_contents
#print axioms norm_ceiling_lcm
#print axioms other_gap_quotient
#print axioms gap_content_scale
#print axioms grid_gap_lcm
#print axioms line_gap_norm
#print axioms recover_gaps
#print axioms width_exact
#print axioms width_gap_factor
#print axioms weighted_height_gap
#print axioms three_norm_height
#print axioms repetition_control
#print axioms square_of_aligned_norms
#print axioms two_started_control

end OMA.SemiMagicCubes.WholeSquareNormGapLcm
