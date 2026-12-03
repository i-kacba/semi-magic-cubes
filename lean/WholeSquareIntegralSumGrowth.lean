import WholeSquareIntegralSumDescent

/-! An elementary rational-point certificate for the discriminant model at s=5.
The 2-adic measure increases under the rational doubling formula. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralSumGrowth
open WholeSquareIntegralSumDescent

local notation "v₂" => padicValRat 2

def Close (n : ℤ) (x : ℚ) : Prop := x=0 ∨ n≤v₂ x

private theorem close_add {n : ℤ} {a b : ℚ} (ha : Close n a) (hb : Close n b) :
    Close n (a+b) := by
  rcases ha with rfl|ha
  · simpa only [zero_add] using hb
  rcases hb with rfl|hb
  · exact Or.inr (by simpa only [add_zero] using ha)
  by_cases z : a+b=0
  · exact Or.inl z
  exact Or.inr ((le_min ha hb).trans (padicValRat.min_le_padicValRat_add z))

private theorem shift_val {n : ℤ} {a b : ℚ} (ha : Close n a) (bn : b≠0)
    (lt : v₂ b<n) : a+b≠0 ∧ v₂ (a+b)=v₂ b := by
  rcases ha with rfl|ha
  · simpa only [zero_add] using And.intro bn (show v₂ b=v₂ b from rfl)
  by_cases an : a=0
  · simpa only [an,zero_add] using And.intro bn (show v₂ b=v₂ b from rfl)
  simpa only [add_comm] using val_add_lt bn an (lt.trans_le ha)

private theorem times_unit {n : ℤ} {a b : ℚ} (ha : Close n a) (bn : b≠0)
    (bv : v₂ b=0) : Close n (a*b) := by
  rcases ha with rfl|ha
  · exact Or.inl (zero_mul b)
  by_cases an : a=0
  · exact Or.inl (by simp [an])
  exact Or.inr (by rwa [padicValRat.mul an bn,bv,add_zero])

private theorem values :
    v₂ (-343)=0 ∧ v₂ (-26)=1 ∧ v₂ (-12)=2 ∧ v₂ (-76)=2 ∧
    v₂ (-512)=9 ∧ v₂ (-6272)=7 ∧ v₂ 344=3 ∧ v₂ 56=3 ∧
    v₂ (-48)=4 ∧ v₂ 8=3 ∧ v₂ (-8)=3 ∧ v₂ (-7)=0 ∧ v₂ 343=0 := by decide +kernel

private theorem square_unit {x : ℚ} (xn : x≠0) (vx : v₂ x=0) : Close 3 (x^2-1) := by
  have xd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have va : padicValInt 2 x.num=padicValNat 2 x.den := by
    rw [padicValRat_def] at vx
    omega
  have hb : padicValNat 2 x.den=0 := by
    by_contra hb
    have d := (dvd_iff_padicValNat_ne_zero x.den_ne_zero).2 hb
    have dn : (2:ℤ)∣x.num := by
      have vv : ((↑(padicValNat 2 x.den) : ℤ) ≥ 1) := by omega
      exact (by simpa only [pow_one,Nat.cast_ofNat] using
        (padicValInt_dvd_iff (p:=2) 1 x.num).2 (Or.inr (by omega)) : (2:ℤ)∣x.num)
    have cp : IsCoprime x.num (x.den:ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
    exact (by decide +kernel : ¬IsUnit (2:ℤ)) (cp.isUnit_of_dvd' dn (Int.natCast_dvd_natCast.mpr d))
  have ha : padicValInt 2 x.num=0 := by omega
  have an : ¬(2:ℤ)∣x.num := by
    intro h
    have hh := (padicValInt_dvd_iff (p:=2) 1 x.num).1 (by simpa only [pow_one,Nat.cast_ofNat] using h)
    rcases hh with e|e
    · exact (Rat.num_ne_zero.mpr xn) e
    · omega
  have bn : ¬(2:ℤ)∣(x.den:ℤ) := by
    intro h
    exact (dvd_iff_padicValNat_ne_zero x.den_ne_zero).1 (Int.natCast_dvd_natCast.mp h) hb
  have oddResidue (z : ℤ) (h : ¬(2:ℤ)∣z) : (z:ZMod 8).val%2=1 := by
    have hz := ZMod.val_intCast (n:=8) z
    omega
  have table : ∀ a b : ZMod 8, a.val%2=1 → b.val%2=1 → a^2-b^2=0 := by decide +kernel
  let N := x.num^2-(x.den:ℤ)^2
  have dvd : (2:ℤ)^3∣N := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd N 8).1
    dsimp [N]
    push_cast
    exact table _ _ (oddResidue _ an) (oddResidue _ bn)
  have ex : x^2-1=(N:ℚ)/(x.den:ℚ)^2 := by
    conv_lhs => rw [←x.num_div_den]
    dsimp [N]
    push_cast
    field_simp [xd]
  rcases (padicValInt_dvd_iff (p:=2) 3 N).1 dvd with z|dz
  · exact Or.inl (by simp [ex,z])
  · right
    have nn : N≠0 := by intro z; rw [z] at dz; simp at dz
    rw [ex,padicValRat.div (by exact_mod_cast nn) (pow_ne_zero _ xd),padicValRat.of_int,padicValRat.pow,padicValRat.of_nat,hb]
    omega

private theorem unit_close {x t : ℚ} (xn : x≠0) (h : E x t) (u : v₂ x=0) :
    Close 3 (x-1) := by
  obtain ⟨r,hr|hr⟩ := e_classes xn h
  · have rn : r≠0 := by rintro rfl; simp [hr] at xn
    rw [hr,padicValRat.pow] at u
    exact hr ▸ square_unit rn (by omega)
  · have rn : r≠0 := by rintro rfl; simp [hr] at xn
    have vn : v₂ (-7)=0 := by decide +kernel
    rw [hr,padicValRat.mul (by norm_num) (pow_ne_zero _ rn),padicValRat.pow,vn] at u
    have clos := square_unit rn (by omega)
    rw [hr,show -7*r^2-1=(r^2-1)*(-7)+(-8) by ring]
    exact close_add (times_unit clos (by norm_num) vn) (Or.inr (by decide +kernel))

private theorem close_factors {x t : ℚ} (xn : x≠0) (h : E x t) (u : v₂ x=0) :
    Close 3 (x-49) ∧ Close 3 (x+7) := by
  have c := unit_close xn h u
  rw [show x-49=(x-1)+(-48) by ring,show x+7=(x-1)+8 by ring]
  exact ⟨close_add c (Or.inr (by decide +kernel)),close_add c (Or.inr (by decide +kernel))⟩

def measure (x : ℚ) : ℤ :=
  if v₂ x=0 then v₂ (x-49)+v₂ (x+7) else max (v₂ x) (-v₂ x)

private theorem measure_nonneg {x t : ℚ} (xn : x≠0) (h : E x t) : 0 ≤ measure x := by
  unfold measure
  split
  · have c := close_factors xn h ‹v₂ x=0›
    rcases c with ⟨r|a,s|b⟩ <;> (try simp_all only [padicValRat.zero]) <;> omega
  · omega

private theorem measure_translate {x : ℚ} (xn : x≠0) (a : x≠49) (b : x≠ -7) :
    measure (translateX x)=measure x := by
  have vt : v₂ (translateX x)= -v₂ x := by
    unfold translateX
    rw [padicValRat.div (by norm_num) xn,show v₂ (-343)=0 by decide +kernel,zero_sub]
  by_cases u : v₂ x=0
  · have ut : v₂ (translateX x)=0 := by rw [vt,u,neg_zero]
    have eq : (translateX x-49)*(translateX x+7)=
        -343*((x-49)*(x+7))/x^2 := by unfold translateX; field_simp [xn]; ring
    have zn : (x-49)*(x+7)≠0 := mul_ne_zero (sub_ne_zero.mpr a) (by intro e; apply b; linarith)
    have nn : (translateX x-49)*(translateX x+7)≠0 := eq ▸ div_ne_zero (mul_ne_zero (by norm_num) zn) (pow_ne_zero _ xn)
    have vv := congrArg v₂ eq
    rw [padicValRat.mul (mul_ne_zero_iff.mp nn).1 (mul_ne_zero_iff.mp nn).2,
      padicValRat.div (mul_ne_zero (by norm_num) zn) (pow_ne_zero _ xn),
      padicValRat.mul (by norm_num : (-343:ℚ)≠0) zn,
      padicValRat.mul (mul_ne_zero_iff.mp zn).1 (mul_ne_zero_iff.mp zn).2,
      padicValRat.pow,u,show v₂ (-343)=0 by decide +kernel] at vv
    simpa [measure,u,ut] using vv
  · simp [measure,vt,u,max_comm]

private theorem measure_double_unit {x t : ℚ} (xn : x≠0) (a : x≠49) (b : x≠ -7)
    (h : E x t) (u : v₂ x=0) : measure (doubleX x)=measure x+1 := by
  have c := unit_close xn h u
  have k13 : x-13≠0 ∧ v₂ (x-13)=2 := by
    rw [show x-13=(x-1)+(-12) by ring]
    simpa only [show v₂ (-12)=2 by decide +kernel] using
      shift_val (b:=(-12)) c (by norm_num) (by decide +kernel)
  have k77 : x-77≠0 ∧ v₂ (x-77)=2 := by
    rw [show x-77=(x-1)+(-76) by ring]
    simpa only [show v₂ (-76)=2 by decide +kernel] using
      shift_val (b:=(-76)) c (by norm_num) (by decide +kernel)
  have k1 : x+1≠0 ∧ v₂ (x+1)=1 := by
    rw [show x+1=(x-1)+2 by ring]
    simpa only [val_two] using shift_val (b:=2) c (by norm_num) (by decide +kernel)
  have pclose : Close 4 ((x-1)*(x+1)) := by
    rcases c with r|l
    · exact Or.inl (by simp [r])
    by_cases nx : x=1
    · exact Or.inl (by simp [nx])
    exact Or.inr (by rw [padicValRat.mul (sub_ne_zero.mpr nx) k1.1,k1.2]; omega)
  have pval : x^2+343≠0 ∧ v₂ (x^2+343)=3 := by
    rw [show x^2+343=(x-1)*(x+1)+344 by ring]
    simpa only [show v₂ 344=3 by decide +kernel] using
      shift_val (b:=344) pclose (by norm_num) (by decide +kernel)
  have quad : x^2-26*x-343≠0 ∧ v₂ (x^2-26*x-343)=4 := by
    rw [show x^2-26*x-343=(x-13)^2+(-512) by ring]
    have h := val_add_lt (p:=2) (b:=(-512)) (pow_ne_zero 2 k13.1) (by norm_num)
      (by rw [padicValRat.pow,k13.2]; decide +kernel)
    exact ⟨h.1,by rw [h.2,padicValRat.pow,k13.2] <;> norm_num⟩
  have rem : x^2-154*x-343≠0 ∧ v₂ (x^2-154*x-343)=4 := by
    rw [show x^2-154*x-343=(x-77)^2+(-6272) by ring]
    have h := val_add_lt (p:=2) (b:=(-6272)) (pow_ne_zero 2 k77.1) (by norm_num)
      (by rw [padicValRat.pow,k77.2]; decide +kernel)
    exact ⟨h.1,by rw [h.2,padicValRat.pow,k77.2] <;> norm_num⟩
  have d0 := mul_ne_zero (mul_ne_zero (by norm_num : (4:ℚ)≠0) xn) quad.1
  have vd : v₂ (4*x*(x^2-26*x-343))=6 := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) xn) quad.1,padicValRat.mul (by norm_num) xn,
      u,quad.2,show v₂ 4=2 by decide +kernel]
    norm_num
  have zd : v₂ (doubleX x)=0 := by
    unfold doubleX
    rw [padicValRat.div (pow_ne_zero 2 pval.1) d0,padicValRat.pow,pval.2,vd]
    decide +kernel
  have eq : doubleX x-49=(x-49)*(x+7)*(x^2-154*x-343)/(4*x*(x^2-26*x-343)) := by
    unfold doubleX
    rw [div_sub' d0]
    congr 1
    ring
  have x49 := sub_ne_zero.mpr a
  have x7 : x+7≠0 := by intro e; apply b; linarith
  have nz : doubleX x-49≠0 := eq ▸ div_ne_zero (mul_ne_zero (mul_ne_zero x49 x7) rem.1) d0
  have vd49 : v₂ (doubleX x-49)=v₂ (x-49)+v₂ (x+7)-2 := by
    rw [eq,padicValRat.div (mul_ne_zero (mul_ne_zero x49 x7) rem.1) d0,
      padicValRat.mul (mul_ne_zero x49 x7) rem.1,padicValRat.mul x49 x7,rem.2,vd]
    omega
  have ⟨c49,c7⟩ := close_factors xn h u
  have low : 3<v₂ (doubleX x-49) := by
    have a := c49.resolve_left x49
    have b := c7.resolve_left x7
    omega
  have vd7 : v₂ (doubleX x+7)=3 := by
    rw [show doubleX x+7=56+(doubleX x-49) by ring]
    exact (val_add_lt (a:=56) (by norm_num) nz (by simpa only [show v₂ 56=3 by decide +kernel] using low)).2.trans (by decide +kernel)
  simp only [measure,if_pos u,if_pos zd,vd49,vd7]
  omega

private theorem measure_double_nonunit {x : ℚ} (xn : x≠0) (u : v₂ x≠0) :
    measure x+2=measure (doubleX x) := by
  have ppos : 0<x^2+343 := by positivity
  have qn := e_q_ne x
  have dn := mul_ne_zero (mul_ne_zero (by norm_num : (4:ℚ)≠0) xn) qn
  have val4 : v₂ 4=2 := by decide +kernel
  have valA : v₂ (-26)=1 := values.2.1
  have valB : v₂ (-343)=0 := values.1
  have valC : v₂ 343=0 := by decide +kernel
  have eq : x^2-26*x-343=x^2+(-26)*x+(-343) := by ring
  have vax := padicValRat.mul (p:=2) (by norm_num : (-26:ℚ)≠0) xn
  rcases lt_or_gt_of_ne u with l|g
  · have pp := val_add_lt (p:=2) (pow_ne_zero 2 xn) (by norm_num : (343:ℚ)≠0)
      (by rw [padicValRat.pow,valC]; push_cast; omega)
    have q1 := val_add_lt (p:=2) (pow_ne_zero 2 xn) (mul_ne_zero (by norm_num : (-26:ℚ)≠0) xn)
      (by rw [padicValRat.pow,vax,valA]; push_cast; omega)
    have q2 := val_add_lt (p:=2) q1.1 (by norm_num : (-343:ℚ)≠0)
      (by rw [q1.2,padicValRat.pow,valB]; push_cast; omega)
    have d : v₂ (doubleX x)=v₂ x-2 := by
      unfold doubleX
      rw [padicValRat.div (pow_ne_zero _ ppos.ne') dn,padicValRat.pow,pp.2,
        padicValRat.mul (mul_ne_zero (by norm_num) xn) qn,padicValRat.mul (by norm_num) xn,val4,
        eq,q2.2,q1.2,padicValRat.pow]
      push_cast
      omega
    unfold measure
    simp only [d,if_neg u,if_neg (show v₂ x-2≠0 by omega)]
    omega
  · have pp := val_add_lt (p:=2) (by norm_num : (343:ℚ)≠0) (pow_ne_zero 2 xn)
      (by rw [padicValRat.pow,valC]; push_cast; omega)
    have qv : v₂ (x^2-26*x-343)=0 := by
      rw [eq]
      by_cases q0 : x^2+(-26)*x=0
      · rw [q0,zero_add,valB]
      · have ge := padicValRat.min_le_padicValRat_add (p:=2) q0
        rw [padicValRat.pow,vax,valA] at ge
        have ll : v₂ (-343)<v₂ (x^2+(-26)*x) := by rw [valB]; push_cast at ge; omega
        rw [add_comm]
        exact (val_add_lt (by norm_num) q0 ll).2.trans valB
    have d : v₂ (doubleX x)= -v₂ x-2 := by
      unfold doubleX
      rw [padicValRat.div (pow_ne_zero _ ppos.ne') dn,padicValRat.pow,
        show v₂ (x^2+343)=0 by simpa only [add_comm,valC] using pp.2,
        padicValRat.mul (mul_ne_zero (by norm_num) xn) qn,padicValRat.mul (by norm_num) xn,val4,qv]
      push_cast
      omega
    unfold measure
    simp only [d,if_neg u,if_neg (show -v₂ x-2≠0 by omega)]
    omega

private theorem measure_double {x t : ℚ} (xn : x≠0) (a : x≠49) (b : x≠ -7) (h : E x t) :
    measure x+1 ≤ measure (doubleX x) := by
  by_cases z : v₂ x=0
  · rw [measure_double_unit xn a b h z]
  · have g := measure_double_nonunit xn z
    omega

private theorem every_measure (n : ℕ) : ∀ {x t : ℚ}, x≠0 → x≠49 → x≠ -7 → E x t →
    (n:ℤ) ≤ measure x := by
  induction n with
  | zero => intro x t xn _ _ h; simpa using measure_nonneg xn h
  | succ n ih =>
    intro x t xn a b h
    obtain ⟨w,s,wn,wh,hh⟩ := half xn h
    have ne : doubleX w≠49 := by
      intro e
      rcases hh with eq|eq
      · exact a (eq.symm.trans e)
      · have ex := (div_eq_iff xn).mp (eq.symm.trans e : translateX x=49)
        apply b
        linarith
    have wa : w≠49 := by rintro rfl; exact ne (by norm_num [doubleX])
    have wb : w≠ -7 := by rintro rfl; exact ne (by norm_num [doubleX])
    have g := measure_double wn wa wb wh
    have low := ih wn wa wb wh
    rcases hh with eq|eq
    · rw [eq] at g; omega
    · rw [eq,measure_translate xn a b] at g; omega

/-- All rational abscissae of the nonidentity affine discriminant model at (s=5). -/
theorem abscissae {x y : ℚ} (h : y^2=x*(x^2-26*x-343)) :
    x=0 ∨ x=49 ∨ x= -7 := by
  by_contra! hne
  have e : E x (y/x) := by
    unfold E On
    field_simp [hne.1]
    linear_combination -h
  have h := every_measure ((measure x).toNat+1) hne.1 hne.2.1 hne.2.2 e
  omega

#print axioms abscissae
end OMA.SemiMagicCubes.WholeSquareIntegralSumGrowth
