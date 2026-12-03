import NonunitGapDeterminant
import PrimitiveRootGrid

/-! Gluing ordinary increment discriminants and tracking their inert content. -/
namespace OMA.SemiMagicCubes.WholeSquareIncrementDiscriminants

def defect (f : ℤ → ℤ) (a b c d : ℤ) : ℤ := f b + f c - f a - f d

/-- The cleared discriminant before dividing out the two step contents. -/
theorem raw_square {a b c d : ℤ} (cube : a^3+d^3=b^3+c^3) :
    3*defect (fun x => x^2) a b c d ^ 2 =
      12*(b-a)*(d-c)*(c-a)*(d-b)-defect id a b c d ^ 4 := by
  unfold defect
  dsimp
  linear_combination (-4*(b+c-a-d))*cube

/-- Both mixed defects telescope under a cut through the rectangle. -/
theorem defect_add (f : ℤ → ℤ) (a b c d e g : ℤ) :
    defect f a b c d + defect f b e d g = defect f a e c g := by
  unfold defect
  ring

/-- Restore the two gcd weights before gluing the signed normalized roots across the grid. -/
theorem weighted_glue (x : Fin 3 → Fin 3 → ℤ) (g w : Fin 2 → Fin 2 → ℤ)
    (h : ∀ i j : Fin 2, g i j*w i j =
      defect (fun z => z^2) (x i.castSucc j.castSucc) (x i.castSucc 2)
        (x 2 j.castSucc) (x 2 2)) :
    g 0 0*w 0 0 + g 1 1*w 1 1 = g 0 1*w 0 1 + g 1 0*w 1 0 +
      defect (fun z => z^2) (x 0 0) (x 0 1) (x 1 0) (x 1 1) := by
  rw [h,h,h,h]
  simp [defect, Fin.castSucc]
  ring

/-- A rational normalized radical is integral. -/
theorem integral_radical {C : ℤ} {w : ℚ} (h : 3*w^2=(C:ℚ)) :
    ∃ n : ℤ, w = (n:ℚ) := by
  have e : IsSquare ((3:ℤ)*C) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨3*w,?_⟩
    push_cast
    linear_combination -3*h
  obtain ⟨u,hu⟩ := e
  have p3 : Prime (3:ℤ) := by exact Nat.prime_iff_prime_int.mp Nat.prime_three
  have du : (3:ℤ) ∣ u := (p3.dvd_or_dvd (hu ▸ dvd_mul_right (3:ℤ) C)).elim id id
  obtain ⟨n,hn⟩ := du
  rw [hn] at hu
  have eq : C=3*n^2 := by linarith only [show 3*C=9*n^2 by linear_combination hu]
  rw [eq] at h
  push_cast at h
  have zero : (w-(n:ℚ))*(w+(n:ℚ))=0 := by linear_combination h/3
  rcases mul_eq_zero.mp zero with l | r
  · exact ⟨n, sub_eq_zero.mp l⟩
  · exact ⟨-n, by push_cast; linarith only [r]⟩

/-- The normalized radical times the step contents is the mixed defect of the squares. -/
theorem normalized_square {a b c d gh gv M N P T : ℤ}
    (cube : a^3+d^3=b^3+c^3) (gh0 : gh ≠ 0) (gv0 : gv ≠ 0)
    (hM : b-a=gh*M) (hN : d-c=gh*N) (hP : c-a=gv*P) (hT : d-b=gv*T) :
    ∃ w : ℤ, defect (fun x => x^2) a b c d = gh*gv*w ∧
      3*w^2=12*M*N*P*T-(M-N)^2*(P-T)^2 := by
  have dh : defect id a b c d = gh*(M-N) := by
    unfold defect
    dsimp
    linear_combination hM-hN
  have dv : defect id a b c d = gv*(P-T) := by
    unfold defect
    dsimp
    linear_combination hP-hT
  have e : defect id a b c d ^ 4 = (gh*gv)^2*((M-N)^2*(P-T)^2) := by
    calc
      _ = defect id a b c d ^ 2 * defect id a b c d ^ 2 := by ring
      _ = (gh*(M-N))^2*(gv*(P-T))^2 :=
        congrArg₂ (· * ·) (congrArg (· ^ 2) dh) (congrArg (· ^ 2) dv)
      _ = _ := by ring
  have raw := raw_square cube
  rw [hM,hN,hP,hT,e] at raw
  let w : ℚ := (defect (fun x => x^2) a b c d : ℚ)/((gh:ℚ)*gv)
  have hq : (gh:ℚ) ≠ 0 := by exact_mod_cast gh0
  have vq : (gv:ℚ) ≠ 0 := by exact_mod_cast gv0
  have hr : 3*w^2=((12*M*N*P*T-(M-N)^2*(P-T)^2 : ℤ):ℚ) := by
    have r : ((3*defect (fun x => x^2) a b c d ^ 2 : ℤ):ℚ) =
        ((12*(gh*M)*(gh*N)*(gv*P)*(gv*T)-(gh*gv)^2*((M-N)^2*(P-T)^2) : ℤ):ℚ) := by
      exact_mod_cast raw
    dsimp [w]
    push_cast at r ⊢
    field_simp [hq,vq]
    linear_combination r
  obtain ⟨n,hn⟩ := integral_radical hr
  refine ⟨n,?_,?_⟩
  · dsimp [w] at hn
    have eq := (div_eq_iff (mul_ne_zero hq vq)).mp hn
    exact_mod_cast (show (defect (fun x => x^2) a b c d : ℚ) = (gh:ℚ)*gv*n by
      simpa only [mul_comm (n:ℚ)] using eq)
  · rw [hn] at hr
    exact_mod_cast hr

private theorem val_sub_of_ne {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : padicValInt p a ≠ padicValInt p b) :
    padicValInt p (b-a) = min (padicValInt p a) (padicValInt p b) := by
  have hba : b ≠ a := fun e => hne (e ▸ rfl)
  have an : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have bn : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have dn : (b:ℚ)+(-(a:ℚ)) ≠ 0 := by
    rw [←sub_eq_add_neg]
    exact_mod_cast sub_ne_zero.mpr hba
  have diff : padicValRat p (b:ℚ) ≠ padicValRat p (-(a:ℚ)) := by
    rw [padicValRat.neg, padicValRat.of_int, padicValRat.of_int]
    exact_mod_cast hne.symm
  have e := padicValRat.add_eq_min dn bn (neg_ne_zero.mpr an) diff
  rw [←sub_eq_add_neg, ←Int.cast_sub, padicValRat.neg, padicValRat.of_int,
    padicValRat.of_int, padicValRat.of_int, min_comm] at e
  exact_mod_cast e

/-- The positive part of the parallel step depth difference uses just three corners.
This identity includes the prime two. -/
theorem inert_step_difference {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2)
    {a b c d : ℤ} (a0 : 0 < a) (c0 : 0 < c) (ab : a < b) (cd : c < d)
    (cube : a^3+d^3=b^3+c^3) :
    padicValInt p (b-a) - padicValInt p (d-c) =
      2*(min (padicValInt p c) (padicValInt p d) - padicValInt p b) := by
  have b0 := a0.trans ab
  have d0 := c0.trans cd
  have top := NonunitGapDeterminant.diff_val hi a0.ne' b0.ne' ab.ne
  have bot := NonunitGapDeterminant.diff_val hi c0.ne' d0.ne' cd.ne
  rw [show b^3-a^3=d^3-c^3 by linear_combination -cube] at top
  by_cases eq : padicValInt p a = padicValInt p b
  · rw [eq, min_self] at top
    omega
  · have step := val_sub_of_ne a0.ne' b0.ne' eq
    have lower := NonunitGapDeterminant.min_le_diff (p:=p) cd.ne
    omega

/-- A reduced numerator takes the positive part of the step depth difference. -/
theorem numerator_depth {p : ℕ} [Fact p.Prime] {A B g M N : ℤ}
    (g0 : g ≠ 0) (M0 : M ≠ 0) (N0 : N ≠ 0)
    (hA : A=g*M) (hB : B=g*N) (red : ¬((p:ℤ)∣M ∧ (p:ℤ)∣N)) :
    padicValInt p M = padicValInt p A - padicValInt p B := by
  rw [hA,hB,padicValInt.mul g0 M0,padicValInt.mul g0 N0]
  by_cases m : (p:ℤ)∣M
  · have n := padicValInt.eq_zero_of_not_dvd (fun hn => red ⟨m,hn⟩)
    omega
  · have e := padicValInt.eq_zero_of_not_dvd m
    omega

/-- The product of the two inert numerator contributions on one rectangle measures
the distance between the two arm depths capped at the southeast depth. -/
theorem arm_distance {a b z : ℕ} :
    2*(min b z-a) + 2*(min a z-b) = 2*(min a z-min b z + (min b z-min a z)) := by
  omega

/-- The two reduced numerator depths on a rectangle add to twice the capped arm distance. -/
theorem inert_rectangle_depth {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2)
    {a b c d gh gv M N P T : ℤ}
    (a0 : 0 < a) (ab : a < b) (ac : a < c) (bd : b < d) (cd : c < d)
    (cube : a^3+d^3=b^3+c^3) (gh0 : gh ≠ 0) (gv0 : gv ≠ 0)
    (M0 : M ≠ 0) (N0 : N ≠ 0) (P0 : P ≠ 0) (T0 : T ≠ 0)
    (hM : b-a=gh*M) (hN : d-c=gh*N) (hP : c-a=gv*P) (hT : d-b=gv*T)
    (redH : ¬((p:ℤ)∣M ∧ (p:ℤ)∣N)) (redV : ¬((p:ℤ)∣P ∧ (p:ℤ)∣T)) :
    let u := min (padicValInt p b) (padicValInt p d)
    let v := min (padicValInt p c) (padicValInt p d)
    padicValInt p (M*P)=2*(u-v+(v-u)) := by
  rw [padicValInt.mul M0 P0, numerator_depth gh0 M0 N0 hM hN redH,
    numerator_depth gv0 P0 T0 hP hT redV, inert_step_difference hi a0 (a0.trans ac) ab cd cube,
    inert_step_difference hi a0 (a0.trans ab) ac bd (by simpa only [add_comm (b^3) (c^3)] using cube)]
  exact arm_distance

/-- The reduced numerator's inert part is paid for by twice the step-content depth. -/
theorem inert_numerator_credit {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2)
    {a b c d g M N : ℤ} (a0 : 0 < a) (c0 : 0 < c) (ab : a < b) (cd : c < d)
    (cube : a^3+d^3=b^3+c^3) (g0 : g ≠ 0) (M0 : M ≠ 0) (N0 : N ≠ 0)
    (hM : b-a=g*M) (hN : d-c=g*N) (red : ¬((p:ℤ)∣M ∧ (p:ℤ)∣N)) :
    padicValInt p M ≤ 2*padicValInt p g := by
  by_cases hm : (p:ℤ)∣M
  · have hn := padicValInt.eq_zero_of_not_dvd (fun h => red ⟨hm,h⟩)
    have v := numerator_depth g0 M0 N0 hM hN red
    rw [inert_step_difference hi a0 c0 ab cd cube] at v
    have lower := NonunitGapDeterminant.min_le_diff (p:=p) cd.ne
    rw [hN,padicValInt.mul g0 N0,hn,add_zero] at lower
    omega
  · rw [padicValInt.eq_zero_of_not_dvd hm]
    exact Nat.zero_le _

/-- A prime dividing all five southeast frame roots divides the entire additive grid. -/
theorem primitive_frame {x : ResearchClaims.Grid ℤ} (hx : ResearchClaims.SortedRootGrid x)
    (prim : PrimitiveRoots.Primitive x) {p : ℕ} (hp : p.Prime) :
    ¬ ((∀ i, (p:ℤ)∣x i 2) ∧ (∀ j, (p:ℤ)∣x 2 j)) := by
  rintro ⟨col,row⟩
  apply prim p hp
  intro i j
  have e : x i j ^ 3 = x 2 j ^ 3 + x i 2 ^ 3 - x 2 2 ^ 3 := by
    linarith only [AxialSearch.rectangle hx i 2 j 2]
  have pp := Nat.prime_iff_prime_int.mp hp
  apply pp.dvd_of_dvd_pow (n := 3)
  rw [e]
  exact dvd_sub (dvd_add (dvd_pow (row j) (by decide)) (dvd_pow (col i) (by decide)))
    (dvd_pow (row 2) (by decide))

/-- The sum over both matchings is at least twice the range of the four arm depths. -/
theorem matching_range (a b c d : ℕ) :
    let dist := fun x y : ℕ => x-y+(y-x)
    2*(max (max a b) (max c d)-min (min a b) (min c d)) ≤
      dist a c + dist b d + dist a d + dist b c := by
  dsimp only
  omega

/-- Combining the two credited bounds gives a bound for the smaller product. -/
theorem adaptive_bound {U V A B L Z : ℝ} (u : 0 < U) (v : 0 < V)
    (a : 0 < A) (b : 0 < B) (hU : U*A < Z^4) (hV : V*B < Z^4) (hL : L^2 ≤ A*B) :
    L*min U V < Z^4 := by
  by_cases h : L ≤ A
  · calc
      L*min U V ≤ A*min U V := mul_le_mul_of_nonneg_right h (lt_min u v).le
      _ ≤ A*U := mul_le_mul_of_nonneg_left (min_le_left _ _) a.le
      _ < Z^4 := by simpa only [mul_comm A U] using hU
  · have h' : L ≤ B := by
      by_contra! hB
      have e₁ : A*B < L*B := mul_lt_mul_of_pos_right (lt_of_not_ge h) b
      have e₂ : L*B < L*L := mul_lt_mul_of_pos_left hB (b.trans hB)
      nlinarith only [hL,e₁.trans e₂]
    calc
      L*min U V ≤ B*min U V := mul_le_mul_of_nonneg_right h' (lt_min u v).le
      _ ≤ B*V := mul_le_mul_of_nonneg_left (min_le_right _ _) b.le
      _ < Z^4 := by simpa only [mul_comm B V] using hV

#print axioms raw_square
#print axioms defect_add
#print axioms weighted_glue
#print axioms integral_radical
#print axioms normalized_square
#print axioms inert_step_difference
#print axioms numerator_depth
#print axioms arm_distance
#print axioms inert_rectangle_depth
#print axioms inert_numerator_credit
#print axioms primitive_frame
#print axioms matching_range
#print axioms adaptive_bound

end OMA.SemiMagicCubes.WholeSquareIncrementDiscriminants
