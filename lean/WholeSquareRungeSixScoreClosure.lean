import WholeSquareRungeSixScoreCenter

/-! Any extra finite precision on the central cubic preserves the independence
of the exterior score pairs. Two sufficiently precise gcd tests simultaneously
fix the scores of the middle anchors. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.SixScore

private theorem combine (M N a b : ℤ) (cop : IsCoprime M N) :
    ∃ t : ℤ,M∣t-a ∧ N∣t-b := by
  obtain ⟨i,j,e⟩ := cop
  refine ⟨b*i*M+a*j*N,⟨(b-a)*i,?_⟩,⟨(a-b)*j,?_⟩⟩
  · linear_combination a*e
  · linear_combination b*e

private theorem cube_mod {t a K T : ℤ} (h : K∣t-a) (eq : K∣a^3-T) : K∣t^3-T := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := eq
  refine ⟨i*(t^2+t*a+a^2)+j,?_⟩
  linear_combination (t^2+t*a+a^2)*hi+hj

/-- Two candidates passing the same finite cubic test can be glued,
preserving each chosen pair of complete normalized scores AND that test. -/
theorem four_score_gluing_with_cube (r₀ r₂ c₀ c₂ : Seed) {x z y w K T a b : ℤ}
    (h : x<z) (v : y<w) (cop : IsCoprime (r₀.d*r₂.d) (c₀.d*c₂.d)) (kp : 0<K)
    (ac : K∣a^3-T) (bc : K∣b^3-T) :
    ∃ t : ℤ, K∣t^3-T ∧
      r₀.atCenter x z t=r₀.atCenter x z a ∧ r₂.atCenter x z t=r₂.atCenter x z a ∧
      c₀.atCenter y w t=c₀.atCenter y w b ∧ c₂.atCenter y w t=c₂.atCenter y w b := by
  let H := r₀.d*r₂.d
  let V := c₀.d*c₂.d
  obtain ⟨m,hm⟩ := axis_period r₀ r₂ h
  obtain ⟨n,hn⟩ := axis_period c₀ c₂ v
  obtain ⟨A,C,j,eq,ad,cp⟩ := supported_width H (w:=K.toNat) (by omega)
  rw [Int.toNat_of_nonneg kp.le] at eq
  have full : IsCoprime (H^(m+j)) (V^n*C) :=
    ((show IsCoprime H (V^n) from cop.pow_right).mul_right cp).pow_left
  obtain ⟨t,th,tv⟩ := combine _ _ a b full
  have ma : H^m∣t-a := (pow_dvd_pow _ (show m ≤ m+j by omega)).trans th
  have mb : V^n∣t-b := (dvd_mul_right _ _).trans tv
  have aa : A∣t-a := (ad.trans (pow_dvd_pow _ (show j ≤ m+j by omega))).trans th
  have cb : C∣t-b := (dvd_mul_left _ _).trans tv
  have ab : IsCoprime A C := (show IsCoprime (H^j) C from cp.pow_left).of_isCoprime_of_dvd_left ad
  have tc : K∣t^3-T := eq ▸ ab.mul_dvd
    (cube_mod aa ((dvd_mul_right A C).trans (eq ▸ ac)))
    (cube_mod cb ((dvd_mul_left C A).trans (eq ▸ bc)))
  exact ⟨t,tc,(hm t a ma).1,(hm t a ma).2,(hn t b mb).1,(hn t b mb).2⟩

/-- Knowing the middle cube modulo the cube of the two outer roots'
gcd fixes the entire line content, including partial valuations. -/
theorem middle_content {t u G : ℤ} (h : G^3∣t^3-u^3) :
    Int.gcd G t=Int.gcd G u := by
  have one (a b : ℤ) (hc : G^3∣a^3-b^3) : Int.gcd G a∣Int.gcd G b := by
    let d : ℤ := Int.gcd G a
    have dd : d∣G := Int.gcd_dvd_left _ _
    have da : d∣a := Int.gcd_dvd_right _ _
    have db : d^3∣b^3 := by
      simpa only [sub_sub_cancel] using dvd_sub (pow_dvd_pow_of_dvd da 3)
        ((pow_dvd_pow_of_dvd dd 3).trans hc)
    exact Int.dvd_gcd dd ((Int.pow_dvd_pow_iff (by decide : 3≠0)).mp db)
  exact Nat.dvd_antisymm (one t u h) (one u t (by simpa only [neg_sub] using dvd_neg.mpr h))

/-- The two middle contents and the four varying scores can be preserved
jointly under an arbitrary further finite cubic test. The opposite middle
anchor in each orientation compares two fixed exterior lines. -/
theorem six_score_gluing (r₀ r₂ c₀ c₂ : Seed) {x z y w K T a b G J : ℤ}
    (h : x<z) (v : y<w) (cop : IsCoprime (r₀.d*r₂.d) (c₀.d*c₂.d)) (kp : 0<K)
    (gm : G^3∣K) (jm : J^3∣K) (ac : K∣a^3-T) (bc : K∣b^3-T) :
    ∃ t : ℤ, K∣t^3-T ∧ Int.gcd G t=Int.gcd G a ∧ Int.gcd J t=Int.gcd J b ∧
      r₀.atCenter x z t=r₀.atCenter x z a ∧ r₂.atCenter x z t=r₂.atCenter x z a ∧
      c₀.atCenter y w t=c₀.atCenter y w b ∧ c₂.atCenter y w t=c₂.atCenter y w b := by
  obtain ⟨t,tc,profiles⟩ := four_score_gluing_with_cube r₀ r₂ c₀ c₂ h v cop kp ac bc
  have gg := middle_content (G:=G) (t:=t) (u:=a)
  have jj := middle_content (G:=J) (t:=t) (u:=b)
  exact ⟨t,tc,gg (gm.trans (by simpa using dvd_sub tc ac)),
    jj (jm.trans (by simpa using dvd_sub tc bc)),profiles⟩

/-- Above the exact-cube threshold, the CRT period used to preserve
the whole input class is already longer than the ordinary root window. -/
theorem forcing_period {L U K P : ℚ} (base : 1≤L) (window : L<U)
    (cube : U^3-L^3≤K) (spacing : K≤P) :
    3*L^2*(U-L)≤P ∧ U-L<P := by
  have lp : 0<L := by linarith
  have gap := sub_pos.mpr window
  have e : 3*L^2*(U-L)≤U^3-L^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (U-L)) (show 0≤U+2*L by linarith)]
  have l := (e.trans cube).trans spacing
  have factor : 0<3*L^2-1 := by nlinarith only [sq_nonneg (L-1),base]
  refine ⟨l,?_⟩
  nlinarith only [mul_pos factor gap,l]

private theorem coordinate_bounds {a b : ℤ} (ha : 0≤a) (hb : 0<b) :
    let P := fraction a b
    0≤P.x ∧ 0≤P.y ∧ P.x≤a ∧ P.y≤b := by
  let P := fraction a b
  have yp : 0<P.y := by
    change 0<((((a:ℚ)/b).den):ℤ)
    exact_mod_cast Rat.den_pos _
  have div : P.y∣b := by
    change (((a:ℚ)/b).den:ℤ)∣b
    simpa only [Rat.divInt_eq_div] using Rat.den_dvd a b
  have yb : P.y≤b := Int.le_of_dvd hb div
  have eq := fraction_eq a b hb.ne'
  change b*P.x=a*P.y at eq
  have xp : 0≤P.x := nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg ha yp.le) hb
  have xb : P.x≤a := (mul_le_mul_iff_right₀ hb).mp
    (by nlinarith only [eq,mul_le_mul_of_nonneg_left yb ha])
  exact ⟨xp,yp.le,xb,yb⟩

/-- Uniform numerator and denominator boxes for both minors require
only two ordered integral triples with entries in [0,Z]. -/
theorem ordered_boxes {x t z y u w Z d : ℤ} (xp : 0≤x) (xt : x<t) (tz : t<z)
    (zZ : z≤Z) (yp : 0≤y) (yu : y<u) (uw : u<w) (wZ : w≤Z) (dp : 0<d) :
    |minor (fraction (t-x) (z-x)) (fraction (u-y) (w-y))|≤Z^2 ∧
    |minor (fraction (productAt x z t) (d^3)) (fraction (productAt y w u) (d^3))|≤Z^3*d^3 := by
  have one {a b c : ℤ} (ap : 0≤a) (ab : a<b) (bc : b<c) (cZ : c≤Z) :
      0≤productAt a c b ∧ productAt a c b≤Z^3 := by
    have s := sub_pos.mpr ab
    have e := sub_pos.mpr bc
    have w := sub_pos.mpr (ab.trans bc)
    have zp : 0≤Z := by omega
    unfold productAt
    refine ⟨mul_nonneg (mul_nonneg s.le w.le) e.le,?_⟩
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (by omega : b-a≤Z) (by omega) w.le zp)
      (by omega) e.le (mul_nonneg zp zp)
  have ss := coordinate_bounds (sub_pos.mpr xt).le (sub_pos.mpr (xt.trans tz))
  have se := coordinate_bounds (sub_pos.mpr yu).le (sub_pos.mpr (yu.trans uw))
  have ps := one xp xt tz zZ
  have pe := one yp yu uw wZ
  have vs := coordinate_bounds ps.1 (pow_pos dp 3)
  have ve := coordinate_bounds pe.1 (pow_pos dp 3)
  constructor
  · rw [pow_two]
    exact minor_box ss.1 se.1 ss.2.1 se.2.1 (ss.2.2.1.trans (by omega))
      (se.2.2.1.trans (by omega)) (ss.2.2.2.trans (by omega)) (se.2.2.2.trans (by omega))
  · exact minor_box vs.1 ve.1 vs.2.1 ve.2.1 (vs.2.2.1.trans ps.2)
      (ve.2.2.1.trans pe.2) vs.2.2.2 ve.2.2.2

/-- For a fixed integer target a single target-dependent finite modulus
detects existence of an integer cube root, irrespective of the window. -/
theorem square_test (T : ℤ) :
    (∃ t : ℤ,T^2∣t^3-T) ↔ ∃ z : ℤ,z^3=T := by
  constructor
  · rintro ⟨t,k,h⟩
    have cp : IsCoprime T (1+T*k) := ⟨-k,1,by ring⟩
    have e : T*(1+T*k)=t^3 := by linear_combination -h
    obtain ⟨z,hz⟩ := Int.eq_pow_of_mul_eq_pow_odd_left cp (by decide : Odd 3) e
    exact ⟨z,by first | exact hz | exact hz.symm⟩
  · rintro ⟨z,h⟩
    exact ⟨z,by rw [h];simp⟩

#print axioms square_test

/-- After multiplying two projective coordinates by a and reducing both
pairs, their old minor divides a times their new minor. -/
theorem rescale_cost {a j k old new : ℤ} (an : a≠0) (ja : j∣a) (ka : k∣a)
    (eq : a*old=j*k*new) : old∣a*new := by
  obtain ⟨i,hi⟩ := ja
  obtain ⟨l,hl⟩ := ka
  refine ⟨i*l,?_⟩
  apply mul_left_cancel₀ an
  have prod : a*a=(j*k)*(i*l) := by
    calc a*a=(j*i)*(k*l) := congrArg₂ (·*·) hi hl
         _=_ := by ring
  linear_combination new*prod-i*l*eq

/-- Transferring both exterior-anchor value credits to a common scale
bounds their joint divisor by a perimeter-only integer. -/
theorem rescaled_triangle (P M Q : Point) {k a b : ℤ}
    (l : k∣a*minor P M) (r : k∣b*minor M Q) : k∣a*b*minor P Q := by
  obtain ⟨i,j,e⟩ := M.primitive
  obtain ⟨m,hm⟩ := l
  obtain ⟨n,hn⟩ := r
  refine ⟨b*(i*Q.x+j*Q.y)*m+a*(i*P.x+j*P.y)*n,?_⟩
  unfold minor at *
  linear_combination b*(i*Q.x+j*Q.y)*hm+a*(i*P.x+j*P.y)*hn-a*b*(P.x*Q.y-Q.x*P.y)*e

#print axioms rescale_cost
#print axioms rescaled_triangle

#print axioms ordered_boxes
#print axioms forcing_period

#print axioms four_score_gluing_with_cube
#print axioms middle_content
#print axioms six_score_gluing
end OMA.SemiMagicCubes.WholeSquareRunge.SixScore

