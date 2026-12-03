import WholeSquareCrossNormRectangle

/-! A common quadratic norm adds credit to three crossed boxes of a gap. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormCoupling

open WholeSquareBlackboard (padicValInt_pow)
open SixGapSharpness (indexPair)

private theorem depth_le {p : ℕ} [Fact p.Prime] {a : ℤ} {s : ℕ} (a0 : a ≠ 0)
    (div : (p : ℤ)^s ∣ a) : s ≤ padicValInt p a :=
  ((padicValInt_dvd_iff s a).mp div).resolve_left a0

private theorem scale_cancel {p : ℕ} [Fact p.Prime] {n t : ℕ} {a : ℤ}
    (h : t ≤ n) (div : (p:ℤ)^n ∣ (p:ℤ)^t*a) : (p:ℤ)^(n-t) ∣ a := by
  rwa [show n=t+(n-t) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ p_int_ne_zero)] at div

private theorem scale_Q (z a b : ℤ) : Q (z*a) (z*b)=z^2*Q a b := by unfold Q; ring

private theorem scale_X (v w a b c d : ℤ) :
    X (v*a) (v*b) (w*c) (w*d)=(v*w)*X a b c d := by unfold X; ring

private theorem norm_depth_under_step {p : ℕ} [Fact p.Prime] {a b : ℤ} {u n : ℕ}
    (away : p ≠ 3) (a0 : a ≠ 0) (b0 : b ≠ 0) (hn : 2*u < n)
    (step : (p:ℤ)^u ∣ b-a) (norm : (p:ℤ)^n ∣ Q a b) :
    u ≤ min (padicValInt p a) (padicValInt p b) := by
  by_contra! h
  let f := min (padicValInt p a) (padicValInt p b)
  have he := equal_depth_of_step a0 b0 h step
  obtain ⟨A,EA,AZ,VA⟩ := normalized_factor a0 (min_le_left (padicValInt p a) (padicValInt p b))
  obtain ⟨B,EB,_,VB⟩ := normalized_factor b0 (min_le_right (padicValInt p a) (padicValInt p b))
  change f < u at h
  change _ = f + _ at VA VB
  change a=(p:ℤ)^f*A at EA
  change b=(p:ℤ)^f*B at EB
  have au : ¬ (p:ℤ) ∣ A := coprime_unit AZ (by dsimp [f] at *; omega)
  have s : (p:ℤ)^(u-f) ∣ B-A := scale_cancel (by omega)
    (by rwa [mul_sub,← EA,← EB])
  have one : (p:ℤ) ∣ (p:ℤ)^(u-f) := by
    simpa only [pow_one] using pow_dvd_pow (p:ℤ) (show 1≤u-f by omega)
  have nA := repeated_unit_Qval au (one.trans s)
  change padicValInt p (Q A B) = (if p=3 then 1 else 0) at nA
  rw [if_neg away] at nA
  have nn := depth_le (Q_nz a0) norm
  have qe := congrArg₂ Q EA EB
  rw [scale_Q] at qe
  rw [qe,padicValInt.mul (pow_ne_zero _ (pow_ne_zero _ p_int_ne_zero)) (Q_nz AZ),
    padicValInt_pow (pow_ne_zero _ p_int_ne_zero),padicValInt_pow p_int_ne_zero,
    padicValInt_self,mul_one,nA,add_zero] at nn
  omega

private theorem norm_unit_pair {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (hit : (p:ℤ) ∣ Q a b) (unit : ¬ (p:ℤ) ∣ a ∨ ¬ (p:ℤ) ∣ b) :
    ¬ (p:ℤ) ∣ a ∧ ¬ (p:ℤ) ∣ b := by
  constructor
  · intro a'
    have hh : (p:ℤ) ∣ b^2 := by
      unfold Q at hit
      have e := dvd_sub hit (dvd_add (dvd_pow a' (by decide : 2≠0)) (a'.mul_right b))
      rwa [add_sub_cancel_left] at e
    exact unit.elim (fun h => h a') (fun h => h ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hh))
  · intro b'
    have hh : (p:ℤ) ∣ a^2 := by
      unfold Q at hit
      have e := dvd_sub hit (dvd_add (b'.mul_left a) (dvd_pow b' (by decide : 2≠0)))
      rw [show a^2+a*b+b^2-(a*b+b^2)=a^2 by ring] at e
      exact e
    exact unit.elim (fun h => h ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hh)) (fun h => h b')

private theorem scale_pair_unit_depth {p : ℕ} [Fact p.Prime] {a : ℤ} {f : ℕ}
    (a0 : a ≠ 0) (au : ¬ (p:ℤ) ∣ a) :
    padicValInt p ((p:ℤ)^f*a)=f := by
  rw [padicValInt.mul (pow_ne_zero _ p_int_ne_zero) a0,padicValInt_pow p_int_ne_zero,padicValInt_self,
    padicValInt.eq_zero_of_not_dvd au,mul_one,add_zero]

set_option maxHeartbeats 900000 in
private theorem chosen_box {p : ℕ} [hp : Fact p.Prime] {a b c d A B C D : ℤ} {f k s n : ℕ}
    (three : ¬ (p:ℤ) ∣ 3) (a0 : a≠0) (c0 : c≠0) (X0 : X a b c d≠0)
    (ea : a=(p:ℤ)^f*A) (eb : b=(p:ℤ)^f*B) (ec : c=(p:ℤ)^k*C) (ed : d=(p:ℤ)^k*D)
    (au : ¬ (p:ℤ)∣A) (cu : ¬ (p:ℤ)∣C) (du : ¬ (p:ℤ)∣D)
    (pab : (p:ℤ)^(n-2*max f k) ∣ Q A B)
    (rep : (p:ℤ)^(n-2*max f k) ∣ X A B C D) (nn : 2*max f k < n)
    (e : a^3+d^3=b^3+c^3) (vac : (p:ℤ)^s∣c-a) :
    s+n ≤ padicValInt p (X a b c d) + max f k := by
  have fz : (p:ℤ)^f ≠ 0 := pow_ne_zero _ p_int_ne_zero
  have kz : (p:ℤ)^k ≠ 0 := pow_ne_zero _ p_int_ne_zero
  have A0 : A ≠ 0 := fun h => au (h ▸ dvd_zero _)
  have C0 : C ≠ 0 := fun h => cu (h ▸ dvd_zero _)
  have vx : X a b c d=((p:ℤ)^f*(p:ℤ)^k)*X A B C D := by rw [ea,eb,ec,ed,scale_X]
  have nx : X A B C D≠0 := fun h => X0 (by rw [vx,h,mul_zero])
  have valX := congrArg (padicValInt p) vx
  rw [padicValInt.mul (mul_ne_zero fz kz) nx,padicValInt.mul fz kz,
    padicValInt_pow p_int_ne_zero,padicValInt_pow p_int_ne_zero,padicValInt_self,mul_one,mul_one] at valX
  by_cases ss : s ≤ min f k
  · have m := depth_le nx rep
    omega
  have va : padicValInt p a=f := by rw [ea,scale_pair_unit_depth A0 au]
  have vc : padicValInt p c=k := by rw [ec,scale_pair_unit_depth C0 cu]
  have eq := equal_depth_of_step a0 c0 (by rw [va,vc]; omega) vac
  rw [va,vc] at eq
  clear va vc
  subst k
  have eN : A^3+D^3=B^3+C^3 := by
    rw [ea,eb,ec,ed,mul_pow,mul_pow,mul_pow,mul_pow,← mul_add,← mul_add] at e
    exact mul_left_cancel₀ (pow_ne_zero _ fz) e
  have hit : (p:ℤ)∣X A B C D := by
    refine (show (p:ℤ) ∣ (p:ℤ)^(n-2*max f f) from ?_).trans rep
    simpa only [pow_one] using pow_dvd_pow (p:ℤ) (show 1≤n-2*max f f by omega)
  have gap₁ : (p:ℤ)^(n-2*max f f) ∣ B^3-A^3 := by
    rw [show B^3-A^3=Q A B*(B-A) by unfold Q; ring]
    exact pab.mul_right _
  have gap₂ : (p:ℤ)^(s-f) ∣ C^3-A^3 := by
    rw [show C^3-A^3=(C-A)*Q A C by unfold Q; ring]
    exact (scale_cancel (by omega) (by rwa [mul_sub,← ea,← ec])).mul_right _
  have d := shared_channel three ((Nat.prime_iff_prime_int.mp hp.out).not_dvd_mul au du) eN hit gap₁ gap₂
  have d' := depth_le nx d
  omega

private abbrev I := Fin 3

set_option maxHeartbeats 1500000 in
/-- Each gap's reduced norm depth is paid by the surpluses in its three rectangles. -/
theorem reduced_line_credit {p : ℕ} [hp : Fact p.Prime] (away : p≠3)
    (a b : I → ℤ) (u n : ℕ) (s : I → ℕ)
    (a0 : ∀ j, a j≠0) (b0 : ∀ j, b j≠0)
    (step : ∀ j, (p:ℤ)^u ∣ b j-a j) (norm : ∀ j, (p:ℤ)^n ∣ Q (a j) (b j))
    (nz : ∀ i, X (a (indexPair i).1) (b (indexPair i).1) (a (indexPair i).2) (b (indexPair i).2)≠0)
    (cubes : ∀ i, a (indexPair i).1 ^ 3+b (indexPair i).2 ^ 3=b (indexPair i).1 ^ 3+a (indexPair i).2 ^ 3)
    (ac : ∀ i, (p:ℤ)^(s i) ∣ a (indexPair i).2-a (indexPair i).1)
    (bd : ∀ i, (p:ℤ)^(s i) ∣ b (indexPair i).2-b (indexPair i).1) :
    n-2*u ≤ ∑ i, (padicValInt p (X (a (indexPair i).1) (b (indexPair i).1)
      (a (indexPair i).2) (b (indexPair i).2))-u-s i) := by
  by_cases nu : n≤2*u
  · simp [Nat.sub_eq_zero_of_le nu]
  have three : ¬ (p:ℤ) ∣ 3 := by
    intro div
    exact away ((Nat.dvd_prime Nat.prime_three).mp (Int.ofNat_dvd.mp div) |>.resolve_left hp.out.ne_one)
  let f (j : I) := min (padicValInt p (a j)) (padicValInt p (b j))
  let t (j : I) := f j-u
  let c (i : I) := padicValInt p (X (a (indexPair i).1) (b (indexPair i).1)
    (a (indexPair i).2) (b (indexPair i).2))-u-s i
  have fu (j : I) : u≤f j := norm_depth_under_step away (a0 j) (b0 j) (by omega) (step j) (norm j)
  have base (i : I) : max (t (indexPair i).1) (t (indexPair i).2) ≤ c i := by
    have d := perpendicular_depth (nz i) (ac i) (bd i)
    unfold c t f at *
    omega
  change n-2*u ≤ ∑ i, c i
  rw [Fin.sum_univ_three]
  apply line_surplus (c 0) (c 1) (c 2) (t 0) (t 1) (t 2) (n-2*u)
    (base 0) (base 1) (base 2)
  intro small
  have small' (j : I) : 2*t j<n-2*u := by
    have hh := small j
    fin_cases j <;> exact hh
  have fsmall (j : I) : 2*f j<n := by
    have h := small' j
    have h' := fu j
    dsimp [t] at h
    omega
  have ex (j : I) : ∃ A B : ℤ,
      a j=(p:ℤ)^(f j)*A ∧ b j=(p:ℤ)^(f j)*B ∧
      (¬ (p:ℤ)∣A) ∧ (¬ (p:ℤ)∣B) ∧ (p:ℤ)^(n-2*f j) ∣ Q A B := by
    obtain ⟨A,ea,az,va⟩ := normalized_factor (a0 j) (min_le_left (padicValInt p (a j)) (padicValInt p (b j)))
    obtain ⟨B,eb,bz,vb⟩ := normalized_factor (b0 j) (min_le_right (padicValInt p (a j)) (padicValInt p (b j)))
    change _ = f j + _ at va vb
    change a j=(p:ℤ)^(f j)*A at ea
    change b j=(p:ℤ)^(f j)*B at eb
    have nQ : (p:ℤ)^(n-2*f j) ∣ Q A B := by
      apply scale_cancel (fsmall j).le
      have qe := congrArg₂ Q ea eb
      rw [scale_Q, ← pow_mul, Nat.mul_comm (f j) 2] at qe
      rw [← qe]
      exact norm j
    have pQ : (p:ℤ)∣Q A B := by
      refine (show (p:ℤ) ∣ (p:ℤ)^(n-2*f j) from ?_).trans nQ
      simpa only [pow_one] using pow_dvd_pow (p:ℤ) (show 1≤n-2*f j by have := fsmall j; omega)
    have unit : ¬ (p:ℤ)∣A ∨ ¬ (p:ℤ)∣B := by
      rcases le_total (padicValInt p (a j)) (padicValInt p (b j)) with h|h
      · left; apply coprime_unit az; simpa only [f,min_eq_left h,left_eq_add] using va
      · right; apply coprime_unit bz; simpa only [f,min_eq_right h,left_eq_add] using vb
    exact ⟨A,B,ea,eb,(norm_unit_pair pQ unit).1,(norm_unit_pair pQ unit).2,nQ⟩
  choose A B ea eb Au Bu nQ using ex
  have pQ (j : I) : (p:ℤ)∣Q (A j) (B j) := by
    refine (show (p:ℤ) ∣ (p:ℤ)^(n-2*f j) from ?_).trans (nQ j)
    simpa only [pow_one] using pow_dvd_pow (p:ℤ) (show 1≤n-2*f j by have := fsmall j; omega)
  have extra (i : I) (hit : (p:ℤ) ∣ X (A (indexPair i).1) (B (indexPair i).1)
      (A (indexPair i).2) (B (indexPair i).2)) :
      n-2*u ≤ c i+max (t (indexPair i).1) (t (indexPair i).2) := by
    let j := (indexPair i).1
    let k := (indexPair i).2
    have nn : 2*max (f j) (f k)<n := by have := fsmall j; have := fsmall k; omega
    have qj := (pow_dvd_pow (p:ℤ) (show n-2*max (f j) (f k)≤n-2*f j by omega)).trans (nQ j)
    have qk := (pow_dvd_pow (p:ℤ) (show n-2*max (f j) (f k)≤n-2*f k by omega)).trans (nQ k)
    have hit' := repeated_phase_depth three (Au j) (Au k) qj qk (by omega) hit
    have h := chosen_box three (a0 j) (a0 k) (nz i) (ea j) (eb j) (ea k) (eb k) (Au j) (Au k)
      (Bu k) qj hit' nn (cubes i) (ac i)
    change s i+n ≤ padicValInt p (X (a j) (b j) (a k) (b k)) + max (f j) (f k) at h
    change n-2*u ≤ c i + max (t j) (t k)
    have a1 := fu j
    have a2 := fu k
    unfold c t
    change n-2*u ≤
      padicValInt p (X (a j) (b j) (a k) (b k))-u-s i+max (f j-u) (f k-u)
    omega
  rcases one_repeated_phase A B pQ with H|H|H
  · exact Or.inl (extra 0 H)
  · exact Or.inr (Or.inl (extra 1 H))
  · exact Or.inr (Or.inr (extra 2 H))

#print axioms reduced_line_credit

end OMA.SemiMagicCubes.WholeSquareCrossNormCoupling
