import WholeSquareCrossNormDepth

/-! Exact shared-minor credit with arbitrary root content. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormCoupling

open WholeSquareBlackboard (padicValInt_pow)

private theorem depth_le {p : ℕ} [Fact p.Prime] {a : ℤ} {s : ℕ} (a0 : a ≠ 0)
    (div : (p : ℤ)^s ∣ a) : s ≤ padicValInt p a :=
  ((padicValInt_dvd_iff s a).mp div).resolve_left a0

private theorem depth_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {s : ℕ}
    (h : s ≤ padicValInt p a) : (p : ℤ)^s ∣ a :=
  (padicValInt_dvd_iff s a).mpr (Or.inr h)

theorem equal_depth_of_step {p : ℕ} [Fact p.Prime] {a b : ℤ} {s : ℕ}
    (a0 : a ≠ 0) (b0 : b ≠ 0) (sa : min (padicValInt p a) (padicValInt p b) < s)
    (diff : (p : ℤ)^s ∣ b-a) : padicValInt p a = padicValInt p b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have av : padicValInt p a+1 ≤ s := by omega
    have d := (pow_dvd_pow (p:ℤ) av).trans diff
    have db : (p:ℤ)^(padicValInt p a+1) ∣ b := depth_dvd h
    have h' := depth_le a0 (show (p:ℤ)^(padicValInt p a+1) ∣ a from
      by simpa only [sub_sub_cancel] using dvd_sub db d)
    omega
  · have bv : padicValInt p b+1 ≤ s := by omega
    have d := (pow_dvd_pow (p:ℤ) bv).trans diff
    have da : (p:ℤ)^(padicValInt p b+1) ∣ a := depth_dvd h
    have h' := depth_le b0 (show (p:ℤ)^(padicValInt p b+1) ∣ b from
      by simpa only [sub_add_cancel] using dvd_add d da)
    omega

theorem p_int_ne_zero {p : ℕ} [h : Fact p.Prime] : (p:ℤ) ≠ 0 := by
  exact_mod_cast h.out.ne_zero

theorem normalized_factor {p : ℕ} [Fact p.Prime] {z : ℤ}
    (z0 : z ≠ 0) {k : ℕ} (h : k ≤ padicValInt p z) :
    ∃ a : ℤ, z=(p:ℤ)^k*a ∧ a ≠ 0 ∧ padicValInt p z=k+padicValInt p a := by
  obtain ⟨a,e⟩ := depth_dvd h
  have a0 : a ≠ 0 := by intro az; simp [az] at e; exact z0 e
  have vp : padicValInt p ((p:ℤ)^k) = k := by
    rw [padicValInt_pow p_int_ne_zero,padicValInt_self,mul_one]
  refine ⟨a,e,a0,?_⟩
  rw [e,padicValInt.mul (pow_ne_zero _ p_int_ne_zero) a0,vp]

theorem coprime_unit {p : ℕ} [Fact p.Prime] {a : ℤ}
    (a0 : a ≠ 0) (d : padicValInt p a=0) : ¬ (p:ℤ) ∣ a := by
  intro h
  have h' := depth_le (s:=1) a0 (by simpa only [pow_one] using h : (p:ℤ)^1 ∣ a)
  omega

private theorem Qval_three {a b : ℤ} (au : ¬ (3:ℤ) ∣ a) (diff : (3:ℤ) ∣ b-a) :
    padicValInt 3 (Q a b)=1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨d,e⟩ := diff
  have exp : Q a b=3*(a^2+3*(a*d+d^2)) := by
    unfold Q
    linear_combination (b+2*a+3*d)*e
  have neu : ¬ (3:ℤ) ∣ a^2+3*(a*d+d^2) := by
    intro h
    have h' := dvd_sub h (dvd_mul_right (3:ℤ) (a*d+d^2))
    rw [add_sub_cancel_right] at h'
    exact au ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h')
  have z : a^2+3*(a*d+d^2) ≠ 0 := fun h => neu (h ▸ dvd_zero _)
  rw [exp,padicValInt.mul (by decide : (3:ℤ) ≠ 0) z,(show padicValInt 3 (3:ℤ)=1 from padicValInt_self (p:=3)),
    padicValInt.eq_zero_of_not_dvd neu,add_zero]

private def ramification (p : ℕ) := if p=3 then 1 else 0

/-- At repeated unit residues, the quadratic cofactor costs just one
power of three at the ramified prime and nothing elsewhere. -/
theorem repeated_unit_Qval {p : ℕ} [h : Fact p.Prime] {a b : ℤ}
    (au : ¬ (p:ℤ) ∣ a) (diff : (p:ℤ) ∣ b-a) :
    padicValInt p (Q a b)=ramification p := by
  by_cases e : p=3
  · subst p
    simpa [ramification] using Qval_three au diff
  · have three : ¬ (p:ℤ) ∣ 3 := by
      intro div
      have pn : p ∣ 3 := Int.ofNat_dvd.mp div
      exact e ((Nat.dvd_prime Nat.prime_three).mp pn |>.resolve_left h.out.ne_one)
    rw [ramification,if_neg e]
    exact padicValInt.eq_zero_of_not_dvd (unit_quad three au (dvd_neg.mp (by simpa only [neg_sub] using diff)))

theorem Q_nz {a b : ℤ} (az : a ≠ 0) : Q a b ≠ 0 := by
  have h := sq_pos_of_ne_zero az
  unfold Q
  nlinarith only [h, sq_nonneg b, sq_nonneg (a+b)]

private theorem depth_cube_gap {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (a0 : a ≠ 0) (diff : b-a ≠ 0) :
    padicValInt p (b^3-a^3)=padicValInt p (b-a)+padicValInt p (Q a b) := by
  rw [show b^3-a^3=(b-a)*Q a b by unfold Q; ring,padicValInt.mul diff (Q_nz a0)]

set_option maxHeartbeats 1200000 in
theorem common_step_credit {p : ℕ} [Fact p.Prime] {a b c d : ℤ} {h v : ℕ}
    (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (X0 : X a b c d ≠ 0) (ab0 : b-a ≠ 0) (ac0 : c-a ≠ 0) (e : a^3+d^3=b^3+c^3)
    (hab : (p:ℤ)^h ∣ b-a) (hcd : (p:ℤ)^h ∣ d-c)
    (vac : (p:ℤ)^v ∣ c-a) (vbd : (p:ℤ)^v ∣ d-b) :
    h+v ≤ padicValInt p (X a b c d) := by
  by_cases side : h ≤ max (min (padicValInt p a) (padicValInt p b)) (min (padicValInt p c) (padicValInt p d))
  · have base := perpendicular_depth X0 vac vbd
    omega
  have swap : X a c b d = X a b c d := by unfold X; ring
  by_cases trans : v ≤ max (min (padicValInt p a) (padicValInt p c)) (min (padicValInt p b) (padicValInt p d))
  · have base := perpendicular_depth (show X a c b d ≠ 0 from swap ▸ X0) hab hcd
    rw [swap] at base
    omega
  have eqb := equal_depth_of_step a0 b0 (show min (padicValInt p a) (padicValInt p b)<h by omega) hab
  have eqc := equal_depth_of_step a0 c0 (show min (padicValInt p a) (padicValInt p c)<v by omega) vac
  have eqd := equal_depth_of_step c0 d0 (show min (padicValInt p c) (padicValInt p d)<h by omega) hcd
  let f := padicValInt p a
  obtain ⟨A,EA,AZ,VA⟩ := normalized_factor a0 (show f ≤ padicValInt p a by rfl)
  obtain ⟨B,EB,_,_⟩ := normalized_factor b0 (show f ≤ padicValInt p b by omega)
  obtain ⟨C,EC,_,_⟩ := normalized_factor c0 (show f ≤ padicValInt p c by omega)
  obtain ⟨D,ED,_,_⟩ := normalized_factor d0 (show f ≤ padicValInt p d by omega)
  have fz : (p:ℤ)^f ≠ 0 := pow_ne_zero _ p_int_ne_zero
  have au : ¬ (p:ℤ) ∣ A := coprime_unit AZ (by omega)
  have eN : A^3+D^3=B^3+C^3 := by
    rw [EA,EB,EC,ED,mul_pow,mul_pow,mul_pow,mul_pow,← mul_add,← mul_add] at e
    exact mul_left_cancel₀ (pow_ne_zero _ fz) e
  have diff {z : ℤ} {s : ℕ} (hs : f ≤ s) (hz : (p:ℤ)^s ∣ (p:ℤ)^f*z) :
      (p:ℤ)^(s-f) ∣ z := by
    rw [show s=f+(s-f) by omega,pow_add,mul_dvd_mul_iff_left fz] at hz
    exact hz
  have HH := diff (s:=h) (by omega) (by simpa only [EA,EB,mul_sub] using hab : (p:ℤ)^h ∣ (p:ℤ)^f*(B-A))
  have VV := diff (s:=v) (by omega) (by simpa only [EA,EC,mul_sub] using vac : (p:ℤ)^v ∣ (p:ℤ)^f*(C-A))
  have DD := diff (s:=h) (by omega) (by simpa only [EC,ED,mul_sub] using hcd : (p:ℤ)^h ∣ (p:ℤ)^f*(D-C))
  have one {s : ℕ} (hs : f<s) : (p:ℤ) ∣ (p:ℤ)^(s-f) := by
    simpa only [pow_one] using pow_dvd_pow (p:ℤ) (show 1 ≤ s-f by omega)
  have bh := (one (s:=h) (by omega)).trans HH
  have cv := (one (s:=v) (by omega)).trans VV
  have dc := (one (s:=h) (by omega)).trans DD
  have dp : (p:ℤ) ∣ D-A := by
    simpa only [sub_add_sub_cancel] using dvd_add dc cv
  have xu : ¬ (p:ℤ) ∣ A*D := (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_mul au
    (by intro h; exact au (by simpa only [sub_sub_cancel] using dvd_sub h dp))
  have db : (p:ℤ) ∣ D-B := by
    have d := dvd_sub dp bh
    rwa [sub_sub_sub_cancel_right] at d
  have xd : (p:ℤ) ∣ B*C-A*D := by
    rw [show B*C-A*D=B*(C-A)-A*(D-B) by ring]
    exact dvd_sub (cv.mul_left _) (db.mul_left _)
  have HX : X a b c d = ((p:ℤ)^f)^2*X A B C D := by rw [EA,EB,EC,ED]; unfold X; ring
  have xn : X A B C D ≠ 0 := by
    intro z
    exact X0 (by rw [HX,z,mul_zero])
  have dab : B-A ≠ 0 := by
    intro z
    apply ab0
    rw [EA,EB,← mul_sub,z,mul_zero]
  have dac : C-A ≠ 0 := by
    intro z
    apply ac0
    rw [EA,EC,← mul_sub,z,mul_zero]
  have bn := depth_le dab HH
  have cn := depth_le dac VV
  have lh := depth_cube_gap (p:=p) AZ dab
  have lv := depth_cube_gap (p:=p) AZ dac
  rw [repeated_unit_Qval au bh] at lh
  rw [repeated_unit_Qval au cv] at lv
  have cx := congrArg (padicValInt p) (cube_identities eN).1
  have ph : B^3-A^3 ≠ 0 := by
    rw [show B^3-A^3=(B-A)*Q A B by unfold Q; ring]
    exact mul_ne_zero dab (Q_nz AZ)
  have pv : C^3-A^3 ≠ 0 := by
    rw [show C^3-A^3=(C-A)*Q A C by unfold Q; ring]
    exact mul_ne_zero dac (Q_nz AZ)
  have vneg (z : ℤ) : padicValInt p (-z)=padicValInt p z := by simp only [padicValInt,Int.natAbs_neg]
  rw [padicValInt.mul xn (Q_nz (mul_ne_zero AZ (by
      intro hz; exact xu (by rw [hz,mul_zero]; exact dvd_zero _)))),
    repeated_unit_Qval xu xd,neg_mul,vneg,padicValInt.mul ph pv,lh,lv] at cx
  rw [HX,padicValInt.mul (pow_ne_zero _ fz) xn,padicValInt_pow fz,padicValInt_pow p_int_ne_zero,
    padicValInt_self,mul_one]
  omega

#print axioms normalized_factor
#print axioms repeated_unit_Qval
#print axioms common_step_credit

end OMA.SemiMagicCubes.WholeSquareCrossNormCoupling
