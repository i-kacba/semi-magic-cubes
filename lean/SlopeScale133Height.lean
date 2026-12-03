import SlopeIntegralParts
import ThirdRowProductHeight

/-! A bound on the reduced root-step slope at the common scale of the two known rows. -/

namespace OMA.SemiMagicCubes.SlopeScale133Height

open RowLabelDenominators RowSlopeSquare SlopeIntegralParts ThirdRowDenominator

private theorem known_slope {q x d : ℚ} (hd : 0<d)
    (b : (x+q*d)^3=x^3+152551) (c : (x+d)^3=x^3+8727992)
    (known : x^3/133=13824/133 ∨ x^3/133=1520875/3591) : q=1/8 ∨ q=31/182 := by
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  rcases known with eq|eq
  · have a : x^3=(24:ℚ)^3 := by linarith only [eq]
    have y : (x+q*d)^3=(55:ℚ)^3 := by linarith only [a,b]
    have z : (x+d)^3=(206:ℚ)^3 := by linarith only [a,c]
    have ax := inj a; have by' := inj y; have cz := inj z
    right; apply mul_right_cancel₀ hd.ne'; linear_combination by' - (31/182:ℚ)*cz - (151/182:ℚ)*ax
  · have a : x^3=(115/3:ℚ)^3 := by linarith only [eq]
    have y : (x+q*d)^3=(178/3:ℚ)^3 := by linarith only [a,b]
    have z : (x+d)^3=(619/3:ℚ)^3 := by linarith only [a,c]
    have ax := inj a; have by' := inj y; have cz := inj z
    left; apply mul_right_cancel₀ hd.ne'; linear_combination by' - (1/8:ℚ)*cz - (7/8:ℚ)*ax

/-- A third normalized slope lifts to a primitive row with four nonintegral labels. -/
theorem third_row {q : ℚ} (row : HasRow 152551 8727992 q 1) (u : q≠1/8) (v : q≠31/182) :
    ∃ r : Row, r.H=152551 ∧ r.K=8727992 ∧ q.num.natAbs=r.differences.q ∧
      q.den=r.differences.v ∧ ∀ i, 1 < r.rootDen i := by
  obtain ⟨x,d,hx,hd,b,c⟩ := row
  rw [one_mul] at c
  let T := x^3/133
  have tt : 133*T=x^3 := by unfold T; ring
  have comp : Compatible T := by
    apply (PrimitiveRowFibers.scaled_row (by decide : Nat.Coprime 1147 65624) (by norm_num : (0:ℚ)<133)).mp
    rw [tt]
    exact ⟨pow_pos hx _,⟨x,rfl⟩,⟨x+q*d,by norm_num; exact b⟩,⟨x+d,by norm_num; exact c⟩⟩
  have avoid : ¬ (T=13824/133 ∨ T=1520875/3591) := fun h => (known_slope hd b c h).elim u v
  obtain ⟨r,hH,hK,ha,hw,fr,_⟩ := ThirdRowExclusivePatterns.third_row_patterns comp
    (fun h => avoid (.inl h)) (fun h => avoid (.inr h))
  have num : (T.num.natAbs:ℚ)=T*T.den := by
    rw [Rat.mul_den_eq_num]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
      (Int.natAbs_of_nonneg (Rat.num_pos.mpr comp.1.1).le)
  rw [ha,hw] at num
  push_cast at num
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  have ac : (r.a:ℚ)^3=(x*r.w)^3 := by linear_combination num - (r.w:ℚ)^3*tt
  have bc : (r.b:ℚ)^3=r.a^3+152551*(r.w:ℚ)^3 := by exact_mod_cast hH ▸ r.hb
  have cc : (r.c:ℚ)^3=r.a^3+8727992*(r.w:ℚ)^3 := by exact_mod_cast hK ▸ r.hc
  have lift {z y g : ℚ} (gap : z^3=(r.a:ℚ)^3+g*(r.w:ℚ)^3) (eq : y^3=x^3+g) :
      z=y*r.w := by
    apply inj
    linear_combination gap+ac-(r.w:ℚ)^3*eq
  have ratio := reduced_of_ratio r (q:=q) (by rw [inj ac,lift cc c,lift bc b]; ring)
  refine ⟨r,hH,hK,ratio.1,ratio.2,fun i => ?_⟩
  have pos := r.rootDen_pos i
  by_contra! h
  exact fr i (by rw [r.label_den,show r.rootDen i=1 by omega,one_pow])

/-- The three coprime slope parts include the product of the three distinct exclusive cubes. -/
theorem volume_lower {q : ℚ} (row : HasRow 152551 8727992 q 1) (u : q≠1/8) (v : q≠31/182) :
    56*100000001^3 ≤ q.num.natAbs*(q.den-q.num.natAbs)*q.den := by
  obtain ⟨r,hH,hK,m,n,lo⟩ := third_row row u v
  let s := r.differences
  rw [m,n,show r.differences.v-r.differences.q=s.t by
    simp [s,Row.Differences.v]]
  have cert : ∀ t ∈ ExclusiveDiagonalSignature.seven, 56 ≤ t.1*t.2.1*t.2.2 := by decide +kernel
  have coeff := cert _ (ExclusiveDiagonalSignatureRow.row_seven r hH hK)
  have prod := ThirdRowProduct.product_lower r hH hK lo
  have factor : s.q*s.t*s.v =
      (s.twist 0*s.twist 1*s.twist 2)*(r.rootDen 0*r.rootDen 1*r.rootDen 2)^3 := by
    calc s.q*s.t*s.v = (s.twist 0*r.rootDen 0^3)*(s.twist 1*r.rootDen 1^3)*
          (s.twist 2*r.rootDen 2^3) := by
            exact congrArg₂ (·*·) (congrArg₂ (·*·) (s.step_eq_twist 0) (s.step_eq_twist 1)) (s.step_eq_twist 2)
      _ = _ := by ring
  rw [factor]
  exact Nat.mul_le_mul coeff (Nat.pow_le_pow_left (by omega) _)

/-- Bound the height using the positive real window q<13/50 and the product bound. -/
theorem third_den_lower {q : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow 152551 8727992 q 1)
    (u : q≠1/8) (v : q≠31/182) : 662716308 ≤ q.den := by
  have bound := volume_lower row u v
  obtain ⟨x,d,hx,hd,b,c⟩ := row
  have upper := (slope_window hq hq1 hx hd b c).2
  have lt : q^3 < (13/50:ℚ)^3 := by linarith only [upper]
  have qt := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp lt
  have num : (q.num.natAbs:ℚ)=q*q.den := by
    rw [Rat.mul_den_eq_num]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
      (Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le)
  have win : 50*q.num.natAbs < 13*q.den := by
    have prod := mul_lt_mul_of_pos_right qt (show (0:ℚ)<q.den by exact_mod_cast q.den_pos)
    exact_mod_cast (show 50*(q.num.natAbs:ℚ)<13*q.den by rw [num]; linarith only [prod])
  let m := q.num.natAbs
  let n := q.den
  let l := n-m
  change 50*m<13*n at win
  change 56*100000001^3 ≤ m*l*n at bound
  have e : l+m=n := Nat.sub_add_cancel (by omega)
  have rect : 2500*(m*l) ≤ 481*n^2 := by
    zify at win e ⊢
    nlinarith only [e, mul_nonneg (by linarith only [win] : 0≤13*(n:ℤ)-50*m)
      (by omega : 0≤37*(n:ℤ)-50*m),congrArg (fun z : ℤ => (m:ℤ)*z) e]
  have cub : 140000*100000001^3 ≤ 481*n^3 := by
    calc 140000*100000001^3 = 2500*(56*100000001^3) := by decide
         _ ≤ 2500*(m*l*n) := Nat.mul_le_mul_left _ bound
         _ = (2500*(m*l))*n := by ring
         _ ≤ (481*n^2)*n := Nat.mul_le_mul_right _ rect
         _ = _ := by ring
  by_contra! h
  have le : n≤662716307 := by omega
  have small := Nat.pow_le_pow_left le 3
  omega

/-- Exact possibilities in the entire initial interval of reduced denominators. -/
theorem small_den_iff {q : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow 152551 8727992 q 1) :
    q.den < 662716308 ↔ q=1/8 ∨ q=31/182 := by
  constructor
  · intro h
    by_contra! bad
    exact h.not_ge (third_den_lower hq hq1 row bad.1 bad.2)
  · rintro (rfl|rfl) <;> decide +kernel

theorem attained : HasRow 152551 8727992 (1/8) 1 ∧ HasRow 152551 8727992 (31/182) 1 := by
  constructor
  · exact ⟨115/3,168,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨24,182,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- The outer step has one of five possible cofactors. Its exclusive cube root
is at least 103 and every prime dividing it splits modulo three. -/
theorem third_den_factor {q : ℚ} (row : HasRow 152551 8727992 q 1) (u : q≠1/8) (v : q≠31/182) :
    ∃ C P : ℕ, C ∈ [8,26,38,182,65624] ∧ C=q.den.gcd (3*8727992) ∧ 103≤P ∧
      (∀ p : ℕ, p.Prime → p∣P → p%3=1) ∧ q.den=C*P^3 := by
  obtain ⟨r,hH,hK,_,n,lo⟩ := third_row row u v
  have classset : ∀ t ∈ ExclusiveDiagonalSignature.seven, t.2.2 ∈ [8,26,38,182,65624] := by decide +kernel
  have gt := (ThirdRowOnePart.three_large r hH hK lo).2.2
  obtain ⟨h3,h2⟩ := ExclusiveDiagonalSieveRow.rootDen_mod r 2
  refine ⟨r.differences.twist 2,r.rootDen 2,classset _ (ExclusiveDiagonalSignatureRow.row_seven r hH hK),
    ?_,by omega,fun p hp pd => ((r.prime_dvd_rootDen_iff hp _).mp pd).2.1,?_⟩
  · rw [r.differences.twist_eq_gcd,n,←hK]
    rfl
  · rw [n]
    exact r.differences.step_eq_twist 2

#print axioms third_den_factor
#print axioms known_slope
#print axioms third_row
#print axioms volume_lower
#print axioms third_den_lower
#print axioms small_den_iff
#print axioms attained

end OMA.SemiMagicCubes.SlopeScale133Height
