import Mathlib.NumberTheory.FLT.Three

/-! The integer part of the descent for `a³+b³=4c³`. -/
namespace OMA.SemiMagicCubes.WholeSquareFourCubeInteger

private theorem cube_mono : StrictMono (fun a : ℤ => a^3) :=
  Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)

private theorem cube_left {a b c : ℤ} (cop : IsCoprime a b) (h : a*b=c^3) :
    ∃ t : ℤ, a=t^3 := by
  obtain ⟨d,u,hd⟩ := exists_associated_pow_of_mul_eq_pow' cop h
  rcases Int.isUnit_eq_one_or u.isUnit with eu|eu
  · exact ⟨d,by simpa [eu] using hd.symm⟩
  · exact ⟨-d,by rw [←hd,eu]; ring⟩

private theorem not_dvd_left {p a b : ℤ} (pp : Prime p) (cop : IsCoprime a b)
    (sum : p ∣ a^3+b^3) : ¬ p∣a := by
  intro da
  have db : p∣b := pp.dvd_of_dvd_pow (by simpa only [add_sub_cancel_left] using dvd_sub sum (da.pow (by decide : (3:ℕ)≠0)) : p∣b^3)
  exact pp.not_isUnit (cop.isUnit_of_dvd' da db)

private theorem cast_cubes_three : ∀ a : ZMod 3, a^3=a := by decide

private theorem mod_nine : ∀ a b c : ZMod 9, a^3+b^3=4*c^3 → 3*c=0 := by decide

/-- The two relatively prime factors of a primitive solution are respectively
`36` and `3` times cubes. The first cube root has strictly smaller magnitude. -/
theorem primitive_factors {a b c : ℤ} (cop : IsCoprime a b) (cn : c≠0)
    (eq : a^3+b^3=4*c^3) :
    ∃ u v : ℤ, a+b=36*u^3 ∧ a^2-a*b+b^2=3*v^3 ∧
      u.natAbs<c.natAbs ∧ ¬(3:ℤ)∣a ∧ ¬(3:ℤ)∣b := by
  have e9 := congrArg (Int.cast : ℤ→ZMod 9) eq
  push_cast at e9
  have v9 : ((3*c:ℤ):ZMod 9)=0 := by push_cast; exact mod_nine _ _ _ e9
  obtain ⟨w, hw⟩ : (3:ℤ)∣c := by
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*c) 9).mp v9
    exact ⟨j,by omega⟩
  have h3 : (3:ℤ)∣a^3+b^3 := by rw [eq,hw]; exact ⟨36*w^3,by ring⟩
  have h2 : (2:ℤ)∣a^3+b^3 := eq ▸ ⟨2*c^3,by ring⟩
  have a3 := not_dvd_left Int.prime_three cop h3
  have b3 := not_dvd_left Int.prime_three cop.symm (by simpa only [add_comm] using h3)
  have a2 := not_dvd_left Int.prime_two cop h2
  have b2 := not_dvd_left Int.prime_two cop.symm (by simpa only [add_comm] using h2)
  have s3 : (3:ℤ) ∣ a+b := by
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^3+b^3) 3).mpr h3
    push_cast at v
    rw [cast_cubes_three,cast_cubes_three] at v
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 3).mp
    push_cast
    exact v
  obtain ⟨t,ht⟩ := s3
  let D := 3*t^2-a*b
  have factor : 3*D=a^2-a*b+b^2 := by dsimp [D]; linear_combination -(a+b+3*t)*ht
  have n3 : ¬ (3:ℤ)∣D := by
    intro e
    have p : (3:ℤ)∣a*b := by
      have id : a*b=3*t^2-D := by dsimp [D]; ring
      rw [id]
      exact dvd_sub (dvd_mul_right 3 _) e
    exact (Int.prime_three.dvd_or_dvd p).elim a3 b3
  have n2 : ¬ (2:ℤ)∣D := by
    have residue : ∀ a : ZMod 2, a≠0 → a=1 := by decide
    have ea := residue (a:ZMod 2) (fun z => a2 ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp z))
    have eb := residue (b:ZMod 2) (fun z => b2 ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp z))
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd D 2).mpr h
    have f := congrArg (Int.cast : ℤ→ZMod 2) factor
    push_cast at f
    rw [d,ea,eb] at f
    norm_num at f
  have dn : D≠0 := by intro h; exact n3 (h ▸ dvd_zero 3)
  have copSD : IsCoprime (a+b) D := by
    apply isCoprime_of_prime_dvd (fun h => dn h.2)
    intro p pp ps pd
    have mid : p∣3*(a*b) := by
      have id : 3*(a*b)=(a+b)^2-3*D := by linear_combination factor
      rw [id]
      exact dvd_sub (ps.trans (dvd_pow_self _ (by decide))) (pd.mul_left _)
    rcases pp.dvd_or_dvd mid with pp3|pab
    · exact n3 ((Associated.dvd_iff_dvd_left (pp.associated_of_dvd Int.prime_three pp3)).mp pd)
    · rcases pp.dvd_or_dvd pab with pa|pb
      · exact pp.not_isUnit (cop.isUnit_of_dvd' pa (by simpa only [add_sub_cancel_left] using dvd_sub ps pa))
      · exact pp.not_isUnit (cop.isUnit_of_dvd' (by simpa only [add_sub_cancel_right] using dvd_sub ps pb) pb)
  have cop36 : IsCoprime (36:ℤ) D := by
    have c2 := Int.prime_two.coprime_iff_not_dvd.mpr n2
    have c3 := Int.prime_three.coprime_iff_not_dvd.mpr n3
    simpa using (c2.pow_left (m:=2)).mul_left (c3.pow_left (m:=2))
  have product : (a+b)*D=36*w^3 := by
    apply mul_left_cancel₀ (a:=(3:ℤ)) (by decide)
    rw [hw] at eq
    linear_combination eq+(a+b)*factor
  obtain ⟨s,hs⟩ := cop36.dvd_of_dvd_mul_right (show (36:ℤ)∣(a+b)*D from ⟨_,product⟩)
  have co : IsCoprime s D := copSD.of_isCoprime_of_dvd_left ⟨36,by rw [hs]; ring⟩
  have prod : s*D=w^3 := by
    apply mul_left_cancel₀ (a:=(36:ℤ)) (by decide)
    rw [hs] at product
    simpa only [mul_assoc] using product
  obtain ⟨u,eu⟩ := cube_left co prod
  obtain ⟨v,ev⟩ := cube_left co.symm (by simpa only [mul_comm] using prod)
  have ec : c=3*u*v := by
    apply cube_mono.injective
    rw [eu,ev] at prod
    rw [hw]
    linear_combination -(27:ℤ)*prod
  have un : u≠0 := by intro h; simp [h] at ec; exact cn ec
  have vn : v≠0 := by intro h; simp [h] at ec; exact cn ec
  have decrease : u.natAbs<c.natAbs := by
    rw [ec,Int.natAbs_mul,Int.natAbs_mul]
    norm_num
    have up : 0<u.natAbs := Int.natAbs_pos.mpr un
    have vp : 0<v.natAbs := Int.natAbs_pos.mpr vn
    have low : u.natAbs≤u.natAbs*v.natAbs := Nat.le_mul_of_pos_right _ vp
    calc
      _ ≤ u.natAbs*v.natAbs := low
      _ < 3*(u.natAbs*v.natAbs) := lt_mul_of_one_lt_left (Nat.mul_pos up vp) (by decide)
      _ = _ := by ring
  exact ⟨u,v,by rw [hs,eu],by rw [←factor,ev],decrease,a3,b3⟩

private theorem coprime_diff {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime a (a-b) ∧ IsCoprime b (a-b) := by
  constructor
  · simpa using (IsCoprime.mul_sub_left_right_iff (x:=a) (y:=b) (z:=1)).mpr h
  · simpa using (IsCoprime.sub_mul_left_right_iff (x:=b) (y:=a) (z:=1)).mpr h.symm

private theorem odd_factors {a b m : ℤ} (cop : IsCoprime a b) (mn : m≠0)
    (a2 : ¬(2:ℤ)∣a) (b2 : ¬(2:ℤ)∣b) (eq : a*b*(a-b)=4*m^3) :
    ∃ x y z : ℤ, x≠0 ∧ y≠0 ∧ z≠0 ∧ x^3+y^3=4*z^3 ∧ z.natAbs≤m.natAbs := by
  have co2 := (Int.prime_two.coprime_iff_not_dvd.mpr a2).mul_right
    (Int.prime_two.coprime_iff_not_dvd.mpr b2)
  have co4 : IsCoprime (4:ℤ) (a*b) := by simpa using co2.pow_left (m:=2)
  obtain ⟨d,hd⟩ := co4.dvd_of_dvd_mul_left (show (4:ℤ)∣a*b*(a-b) from ⟨_,eq⟩)
  obtain ⟨cad,cbd⟩ := coprime_diff cop
  have dvd : d∣a-b := ⟨4,by rw [hd]; ring⟩
  have ca := cad.of_isCoprime_of_dvd_right dvd
  have cb := cbd.of_isCoprime_of_dvd_right dvd
  have prod : a*b*d=m^3 := by
    apply mul_left_cancel₀ (a:=(4:ℤ)) (by decide)
    rw [hd] at eq
    linear_combination eq
  obtain ⟨x,ex⟩ := cube_left (cop.mul_right ca) (by simpa only [mul_assoc] using prod)
  have prodB : b*(a*d)=m^3 := by linear_combination prod
  have prodD : d*(a*b)=m^3 := by linear_combination prod
  obtain ⟨y,ey⟩ := cube_left (cop.symm.mul_right cb) prodB
  obtain ⟨z,ez⟩ := cube_left (ca.symm.mul_right cb.symm) prodD
  have me : m=x*y*z := by
    apply cube_mono.injective
    rw [ex,ey,ez] at prod
    linear_combination -prod
  have xn : x≠0 := by intro h; exact mn (by simp [me,h])
  have yn : y≠0 := by intro h; exact mn (by simp [me,h])
  have zn : z≠0 := by intro h; exact mn (by simp [me,h])
  refine ⟨x,-y,z,xn,neg_ne_zero.mpr yn,zn,?_,?_⟩
  · rw [ex,ey,ez] at hd
    linear_combination hd
  · exact Int.natAbs_le_of_dvd_ne_zero ⟨x*y,by rw [me]; ring⟩ mn

/-- Rotate the three pairwise coprime factors so the even one is the
difference. Extract the smaller solution over the integers. -/
theorem smaller_of_factors {a b m : ℤ} (cop : IsCoprime a b)
    (mn : m≠0) (eq : a*b*(a-b)=4*m^3) :
    ∃ x y z : ℤ, x≠0 ∧ y≠0 ∧ z≠0 ∧ x^3+y^3=4*z^3 ∧ z.natAbs≤m.natAbs := by
  by_cases a2 : (2:ℤ)∣a
  · have b2 : ¬(2:ℤ)∣b := fun h => Int.prime_two.not_isUnit (cop.isUnit_of_dvd' a2 h)
    have bsub : ¬(2:ℤ)∣b-a := by
      intro h
      exact b2 (by simpa only [sub_add_cancel] using dvd_add h a2)
    have r := odd_factors (m:= -m) (coprime_diff cop.symm).1 (neg_ne_zero.mpr mn) b2 bsub
      (by linear_combination -eq)
    simpa only [Int.natAbs_neg] using r
  · by_cases b2 : (2:ℤ)∣b
    · have asub : ¬(2:ℤ)∣a-b := by
        intro h
        exact a2 (by simpa only [sub_add_cancel] using dvd_add h b2)
      exact odd_factors (coprime_diff cop).1 mn a2 asub (by linear_combination eq)
    · exact odd_factors cop mn a2 b2 eq

private theorem smaller_of_common_prime {a b c p : ℤ} (pp : Prime p)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (h : a^3+b^3=4*c^3) (pa : p∣a) (pb : p∣b) :
    ∃ x y z : ℤ, x≠0 ∧ y≠0 ∧ z≠0 ∧ x^3+y^3=4*z^3 ∧ z.natAbs<c.natAbs := by
  have hp3 : p^3∣4*c^3 := h ▸ dvd_add (pow_dvd_pow_of_dvd pa 3) (pow_dvd_pow_of_dvd pb 3)
  have big : 1<p.natAbs := (Int.prime_iff_natAbs_prime.mp pp).one_lt
  have pc : p∣c := by
    by_contra n
    have co := (((pp.coprime_iff_not_dvd.mpr n).pow_left (m:=3)).pow_right (n:=3))
    have d : p^3∣(4:ℤ) := co.dvd_of_dvd_mul_right hp3
    have b := Int.natAbs_le_of_dvd_ne_zero d (by decide)
    rw [Int.natAbs_pow] at b
    norm_num at b
    have lo : (2:ℕ)^3≤p.natAbs^3 := Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨x,hx⟩ := pa
  obtain ⟨y,hy⟩ := pb
  obtain ⟨z,hz⟩ := pc
  have zn : z≠0 := by intro r; exact cn (by simp [hz,r])
  refine ⟨x,y,z,?_,?_,zn,?_,?_⟩
  · intro r; exact an (by simp [hx,r])
  · intro r; exact bn (by simp [hy,r])
  · apply mul_left_cancel₀ (a:=p^3) (pow_ne_zero _ pp.ne_zero)
    rw [hx,hy,hz] at h
    linear_combination h
  · rw [hz,Int.natAbs_mul]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr zn) big

/-- A strict descent on the primitive solutions suffices for all integer
solutions. Common prime factors are divided out at the same measure. -/
theorem no_four_from_step
    (step : ∀ {a b c : ℤ}, IsCoprime a b → a≠0 → b≠0 → c≠0 → a^3+b^3=4*c^3 →
      ∃ x y z : ℤ, x≠0 ∧ y≠0 ∧ z≠0 ∧ x^3+y^3=4*z^3 ∧ z.natAbs<c.natAbs)
    {a b c : ℤ} (an : a≠0) (bn : b≠0) (cn : c≠0) : a^3+b^3≠4*c^3 := by
  intro eq
  generalize he : c.natAbs=m
  induction m using Nat.strong_induction_on generalizing a b c with
  | h m ih =>
    have use (h : ∃ x y z : ℤ, x≠0 ∧ y≠0 ∧ z≠0 ∧ x^3+y^3=4*z^3 ∧ z.natAbs<c.natAbs) : False := by
      obtain ⟨x,y,z,xn,yn,zn,r,lt⟩ := h
      exact ih z.natAbs (he ▸ lt) xn yn zn r rfl
    by_cases cop : IsCoprime a b
    · exact use (step cop an bn cn eq)
    · apply cop
      apply isCoprime_of_prime_dvd (fun h => an h.1)
      intro p pp pa pb
      exact use (smaller_of_common_prime pp an bn cn eq pa pb)

/-- Clear all three rational denominators at one common scale. -/
theorem rational_of_integer
    (noInt : ∀ {a b c : ℤ}, a≠0 → b≠0 → c≠0 → a^3+b^3≠4*c^3)
    (a b c : ℚ) (an : a≠0) (bn : b≠0) (cn : c≠0) : a^3+b^3≠4*c^3 := by
  intro h
  let A : ℤ := a.num*b.den*c.den
  let B : ℤ := a.den*b.num*c.den
  let C : ℤ := a.den*b.den*c.num
  let D : ℚ := a.den*b.den*c.den
  have dn : D≠0 := by dsimp [D]; positivity
  have eA : (A:ℚ)=D*a := by dsimp [A,D]; push_cast; rw [←Rat.mul_den_eq_num]; ring
  have eB : (B:ℚ)=D*b := by dsimp [B,D]; push_cast; rw [←Rat.mul_den_eq_num]; ring
  have eC : (C:ℚ)=D*c := by dsimp [C,D]; push_cast; rw [←Rat.mul_den_eq_num]; ring
  have A0 : A≠0 := by exact_mod_cast (show (A:ℚ)≠0 by rw [eA]; exact mul_ne_zero dn an)
  have B0 : B≠0 := by exact_mod_cast (show (B:ℚ)≠0 by rw [eB]; exact mul_ne_zero dn bn)
  have C0 : C≠0 := by exact_mod_cast (show (C:ℚ)≠0 by rw [eC]; exact mul_ne_zero dn cn)
  apply noInt A0 B0 C0
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [eA,eB,eC]
  linear_combination D^3*h

#print axioms primitive_factors
#print axioms smaller_of_factors
#print axioms no_four_from_step
#print axioms rational_of_integer

end OMA.SemiMagicCubes.WholeSquareFourCubeInteger
