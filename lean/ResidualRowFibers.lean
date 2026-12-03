import ResidualRowThree
import ThreeRationalTranslates

/-! An integer factorization criterion for three positive starts at arbitrary gaps. -/

namespace OMA.SemiMagicCubes.ResidualRowFibers

open RowLabelDenominators ThreeRationalTranslates ResidualRowNorms

/-- The first and outer cube gaps are each represented by their linear and quadratic factors.
`R * D` is the common denominator of the three roots. -/
structure Factors (H K : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  R : ℕ
  D : ℕ
  P : ℕ
  Q : ℕ
  A : ℕ
  C : ℕ
  e : ℕ
  ha : 0 < a
  ab : a < b
  bc : b < c
  hr : 0 < R
  hd : 0 < D
  cop : a.Coprime (R*D)
  pd : P∣D
  qd : Q∣D
  pq : P.Coprime Q
  split : ∀ p : ℕ, p.Prime → p∣D → p%3=1
  ed : e ∣ 3*H.gcd K
  three : ¬3∣H.gcd K → (3∣e ↔ ¬3∣R*D)
  ratio : 3∣R*D → H*C ≡ K*A [MOD 9]
  first_step : 3*(b-a) = e*A*(R*P)^3
  outer_step : 3*(c-a) = e*C*(R*Q)^3
  first_norm : 3*H*(D/P)^3 = e*A*ResidualRowNorms.norm a b
  outer_norm : 3*K*(D/Q)^3 = e*C*ResidualRowNorms.norm a c

def values (H K : ℕ) : Set ℚ := {t | ∃ f : Factors H K, t=((f.a : ℚ)/(f.R*f.D))^3}

private theorem factor_gap {a y R D p A e g : ℕ} (le : a≤y) (pd : p∣D)
    (diff : 3*(y-a)=e*A*(R*p)^3) (normeq : 3*g*(D/p)^3=e*A*ResidualRowNorms.norm a y) :
    y^3=a^3+g*(R*D)^3 := by
  have fact : y^3=a^3+(y-a)*ResidualRowNorms.norm a y := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [Nat.add_sub_cancel_left,ResidualRowNorms.norm]; ring
  have eq : 3*((y-a)*ResidualRowNorms.norm a y)=3*(g*(R*D)^3) := by
    calc 3*((y-a)*ResidualRowNorms.norm a y) = (R*p)^3*(e*A*ResidualRowNorms.norm a y) := by
           rw [←mul_assoc,diff]; ring
      _ = 3*g*(R*(D/p*p))^3 := by rw [←normeq]; ring
      _ = 3*(g*(R*D)^3) := by rw [Nat.div_mul_cancel pd]; ring
  rw [fact,Nat.eq_of_mul_eq_mul_left (by decide : 0<3) eq]

theorem start_of_factors {H K : ℕ} {t : ℚ} (ht : t∈values H K) : t∈starts H K := by
  obtain ⟨f,rfl⟩ := ht
  have d : 0<(f.R : ℚ)*f.D := by exact_mod_cast Nat.mul_pos f.hr f.hd
  have gap {y g : ℕ} (h : y^3=f.a^3+g*(f.R*f.D)^3) :
      ((y:ℚ)/(f.R*f.D))^3 = ((f.a:ℚ)/(f.R*f.D))^3+g := by
    have h' : (y:ℚ)^3=f.a^3+g*((f.R:ℚ)*f.D)^3 := by exact_mod_cast h
    rw [div_pow,div_pow,h',add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ d.ne')]
  refine ⟨pow_pos (div_pos (by exact_mod_cast f.ha) d) _,⟨_,rfl⟩,⟨_,gap (y:=f.b) ?_⟩,⟨_,gap (y:=f.c) ?_⟩⟩
  · exact factor_gap f.ab.le f.pd f.first_step f.first_norm
  · exact factor_gap (f.ab.trans f.bc).le f.qd f.outer_step f.outer_norm

theorem factors_of_row (r : Row) : ((r.a:ℚ)/r.w)^3 ∈ values r.H r.K := by
  let s := r.differences
  let D := ∏ i : Fin 4, r.rootDen i
  let R := r.w/D
  have pd (i : Fin 4) : r.rootDen i∣D := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have dp : 0<D := Finset.prod_pos fun i _ => r.rootDen_pos i
  have rp : 0<R := Nat.div_pos (Nat.le_of_dvd r.hw r.product_dvd) dp
  have rd : R*D=r.w := Nat.div_mul_cancel r.product_dvd
  obtain ⟨e,ed,he⟩ := ResidualRowDenominator.residual_multiplier r s
  obtain ⟨n0,_,n2⟩ := norm_equations r s he
  have step (i : Fin 3) : 3*(s.step i*s.h)=e*s.twist i*(R*r.rootDen i.castSucc)^3 := by
    rw [s.step_eq_twist,show 3*(s.twist i*r.rootDen i.castSucc^3*s.h)=
      (3*s.h)*(s.twist i*r.rootDen i.castSucc^3) by ring,he]; dsimp only [R,D]; ring
  refine ⟨⟨r.a,r.b,r.c,R,D,r.rootDen 0,r.rootDen 2,s.twist 0,s.twist 2,e,
    r.ha,r.ab,r.bc,rp,dp,rd.symm ▸ r.cop,pd 0,pd 2,r.rootDen_coprime (by decide),
    ?_,ed,?_,?_,?_,?_,n0,n2⟩,?_⟩
  · intro p hp h
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff r.rootDen).mp h
    exact ((r.prime_dvd_rootDen_iff hp i).mp hi).2.1
  · rw [rd]; exact three_dvd_multiplier_iff r s he
  · rw [rd]; exact ResidualRowThree.outer_ratio r s
  · rw [s.b_eq,Nat.add_sub_cancel_left]; exact step 0
  · rw [s.c_eq_a,Nat.add_sub_cancel_left]; exact step 2
  · simp only [←Nat.cast_mul,rd]

theorem factors_of_start {H K : ℕ} (hH : 0<H) (hK : H<K) {t : ℚ} (ht : t∈starts H K) :
    t∈values H K := by
  obtain ⟨tp,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := ht
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have xp : 0<x := mono.lt_iff_lt.mp (by simpa [hx] using tp)
  have xy : x<y := mono.lt_iff_lt.mp (by rw [hx,hy]; exact lt_add_of_pos_right _ (by exact_mod_cast hH))
  have yz : y<z := mono.lt_iff_lt.mp (by rw [hy,hz]; exact add_lt_add_right (by exact_mod_cast hK) _)
  let w := x.den
  have wp : 0 < (w:ℚ) := by exact_mod_cast x.den_pos
  have same {v : ℚ} {g : ℕ} (eq : v^3=t+g) : v.den=w := by
    have d := congrArg Rat.den eq
    rw [←hx,Rat.add_natCast_den,Rat.den_pow,Rat.den_pow] at d
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) d
  have num (v : ℚ) (p : 0<v) (eq : v.den=w) : (v.num.natAbs:ℚ)=v*w := by
    have z : ((v.num.natAbs:ℕ):ℤ)=v.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr p).le
    rw [←eq,Rat.mul_den_eq_num]
    exact (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z:ℚ)) z)
  have ax := num x xp rfl
  have by' := num y (xp.trans xy) (same hy)
  have cz := num z (xp.trans (xy.trans yz)) (same hz)
  let r : Row := ⟨x.num.natAbs,y.num.natAbs,z.num.natAbs,w,H,K,
    Int.natAbs_pos.mpr (Rat.num_pos.mpr xp).ne',
    by exact_mod_cast (show (x.num.natAbs:ℚ)<y.num.natAbs by rw [ax,by']; exact mul_lt_mul_of_pos_right xy wp),
    by exact_mod_cast (show (y.num.natAbs:ℚ)<z.num.natAbs by rw [by',cz]; exact mul_lt_mul_of_pos_right yz wp),
    x.den_pos,x.reduced,
    by exact_mod_cast (show (y.num.natAbs:ℚ)^3=x.num.natAbs^3+H*(w:ℚ)^3 by rw [ax,by',mul_pow,mul_pow,hy,hx];ring),
    by exact_mod_cast (show (z.num.natAbs:ℚ)^3=x.num.natAbs^3+K*(w:ℚ)^3 by rw [ax,cz,mul_pow,mul_pow,hz,hx];ring)⟩
  have original := factors_of_row r
  change ((x.num.natAbs:ℚ)/w)^3∈values H K at original
  rwa [ax,mul_div_cancel_right₀ _ wp.ne',hx] at original

theorem values_eq_starts {H K : ℕ} (hH : 0<H) (hK : H<K) : values H K=starts H K :=
  Set.ext fun _ => ⟨start_of_factors,factors_of_start hH hK⟩

/-- Exactly the remaining uniform two-value bound in these integer variables. -/
theorem no_official_iff_two : (¬ (type_of% @MagicSquares.exists_semi_magic_square_cubes)) ↔
    ∀ m n k : ℕ, 0 < m → m < n → m.Coprime n → 0 < k → CubeFree k →
      (values (k*m) (k*n)).encard ≤ 2 := by
  rw [no_official_iff_integer_twists]
  apply forall_congr' ; intro m; apply forall_congr'; intro n; apply forall_congr'; intro k
  constructor <;> intro H hm hmn cop hk hf <;> specialize H hm hmn cop hk hf
  all_goals simpa only [values_eq_starts (Nat.mul_pos hk hm) (Nat.mul_lt_mul_of_pos_left hmn hk),
    Nat.cast_mul] using H

#print axioms start_of_factors
#print axioms factors_of_row
#print axioms factors_of_start
#print axioms values_eq_starts
#print axioms no_official_iff_two

end OMA.SemiMagicCubes.ResidualRowFibers
