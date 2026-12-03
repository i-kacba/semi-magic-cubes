import WholeSquareMarkedGridDescentRational

/-! Polynomial maps and the decrease of the 3-adic valuation after division by 3. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedGridDescent

open RectangleQuotientRankDual
open WholeSquareQTwoDescent (cube₀ cube₁ primitive_rat smul3)

private def dualCoordinates (γ : ℤ × ℤ) (j : Fin 2) :=
  zsmul ((-1)^(j : ℕ)*znorm γ) (zmul (sqrt3pow j) γ)

private def dualEquation (f g w : ℚ) : Prop :=
  (f+g+3*w)*(2*f-g-3*w)*(f-2*g+3*w) = -64*w^3

private theorem norm_dual {t v w : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hc : (v-3*w,t+v) = zmul (sqrt3pow j) (zcube γ)) :
    let f := (dualCoordinates γ j).1
    let g := (dualCoordinates γ j).2
    WholeSquareQTwoDescent.norm f g = WholeSquareQTwoDescent.norm (v-3*w) (t+v) ∧
      cube₀ f g = WholeSquareQTwoDescent.norm f g*(v-3*w) ∧ cube₁ f g = WholeSquareQTwoDescent.norm f g*(t+v) := by
  have h₁ := congrArg Prod.fst hc
  have h₂ := congrArg Prod.snd hc
  change v-3*w = _ at h₁
  change t+v = _ at h₂
  rcases γ with ⟨a,b⟩
  dsimp only [dualCoordinates]
  rw [h₁,h₂]
  fin_cases j <;> simp only [WholeSquareQTwoDescent.norm,cube₀,cube₁,znorm,zsmul,zmul,zcube,sqrt3pow,
    Nat.cast_zero, Nat.cast_one, pow_zero, pow_one]
  all_goals exact ⟨by ring, by ring, by ring⟩

theorem dual_map {t v w : ℤ} {γ : ℤ × ℤ} {j : Fin 2} (hh : Hesse t v w)
    (hc : (v-3*w,t+v) = zmul (sqrt3pow j) (zcube γ)) :
    let f := (dualCoordinates γ j).1
    let g := (dualCoordinates γ j).2
    dualEquation (f : ℚ) (g : ℚ) (w : ℚ) ∧
      phi (f : ℚ) (g : ℚ) (w : ℚ) = smul3 ((WholeSquareQTwoDescent.norm f g : ℤ) : ℚ) ((t : ℚ),(v : ℚ),(w : ℚ)) := by
  obtain ⟨hN,h₀,h₁⟩ := norm_dual hc
  dsimp only at hN h₀ h₁ ⊢
  let f := (dualCoordinates γ j).1
  let g := (dualCoordinates γ j).2
  have rel : (t-v-3*w)*WholeSquareQTwoDescent.norm f g = 37*w^3 := by
    rw [hN]
    exact fourier hh
  have eqD : (f+g+3*w)*(2*f-g-3*w)*(f-2*g+3*w) = -64*w^3 := by
    simp only [cube₀,cube₁,WholeSquareQTwoDescent.norm] at h₀ h₁ rel
    linear_combination -h₁ + 2*h₀ - rel
  refine ⟨?_,?_⟩
  · unfold dualEquation
    exact_mod_cast eqD
  · have pair : phi f g w = smul3 (WholeSquareQTwoDescent.norm f g) (t,v,w) := by
      simp only [phi,smul3,Prod.mk.injEq]
      exact ⟨by linear_combination h₁-h₀, by linear_combination h₀, trivial⟩
    simp only [phi,smul3,WholeSquareQTwoDescent.norm,cube₀,cube₁,Prod.mk.injEq] at pair ⊢
    exact ⟨by exact_mod_cast pair.1, by exact_mod_cast pair.2.1, by push_cast; rfl⟩

theorem tate_of_dual {f g w : ℚ} (hd : dualEquation f g w) (hw : w ≠ 0) :
    ∃ x a b s : ℚ, Tate x a b ∧ x ≠ 0 ∧ tatePhi x a b = smul3 s (phi f g w) := by
  let l := f-2*g+3*w
  unfold dualEquation at hd
  have hl : l ≠ 0 := by
    intro e
    change f-2*g+3*w=0 at e
    rw [e,mul_zero] at hd
    exact (mul_ne_zero (by norm_num : (-64 : ℚ) ≠ 0) (pow_ne_zero 3 hw)) hd.symm
  let x := -64*w/l
  let a := -64*(f+g+3*w)/l
  let b := -64*(2*f-g-3*w)/l
  let k := -192/l
  have ha : l*a = -64*(f+g+3*w) := by dsimp [a]; field_simp
  have hb : l*b = -64*(2*f-g-3*w) := by dsimp [b]; field_simp
  have hx : l*x = -64*w := by dsimp [x]; field_simp
  have hk : l*k = -192 := by dsimp [k]; field_simp
  refine ⟨x,a,b,k^3,⟨?_,?_⟩,div_ne_zero (mul_ne_zero (by norm_num) hw) hl,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 hl)
    have e : l^3*(a*b) = (l*a)*(l*b)*l := by ring
    rw [e, ← mul_pow,ha,hb,hx]
    dsimp [l]
    linear_combination 4096*hd
  · apply mul_left_cancel₀ hl
    dsimp only [l] at ha hb hx ⊢
    linear_combination ha-hb-9*hx
  · unfold tatePhi
    rw [← phi_scale]
    congr 1
    · apply mul_left_cancel₀ hl
      linear_combination ha+hb-f*hk
    · apply mul_left_cancel₀ hl
      dsimp only [l] at ha hk ⊢
      linear_combination ha-g*hk
    · apply mul_left_cancel₀ hl
      linear_combination 3*hx - w*hk

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem val_zero {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) : padicValInt 3 n = 0 :=
  padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)

private theorem val_three : padicValInt 3 (3 : ℤ) = 1 := by
  simpa using padicValInt.self (p := 3) (by norm_num)

private theorem val_one {n : ℤ} (h3 : (3 : ℤ) ∣ n) (h9 : ¬ (9 : ℤ) ∣ n) :
    n ≠ 0 ∧ padicValInt 3 n = 1 := by
  have hn : n ≠ 0 := fun h => h9 (h ▸ dvd_zero 9)
  obtain ⟨m, rfl⟩ := h3
  have hm : ¬ (3 : ℤ) ∣ m := fun ⟨k, hk⟩ => h9 ⟨k, by rw [hk]; ring⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 3)
  exact ⟨hn, by rw [padicValInt.mul (by norm_num) hm0, val_zero hm, add_zero, val_three]⟩

theorem integral_of_scale {t v w : ℚ} {T V W : ℤ} {k : ℚ}
    (h : Hesse t v w) (ht : (T : ℚ)=k*t) (hv : (V : ℚ)=k*v) (hw : (W : ℚ)=k*w) :
    Hesse T V W := by
  change T^3-V^3-9*T*V*W=64*W^3
  have e : ((T^3-V^3-9*T*V*W : ℤ) : ℚ)=((64*W^3 : ℤ) : ℚ) := by
    push_cast
    rw [ht,hv,hw]
    unfold Hesse at h
    linear_combination k^3*h
  exact_mod_cast e

theorem rotate_to_line {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w)
    (ht : t≠0) (hv : v≠0) (hw : w≠0) :
    ∃ T V W : ℤ, Primitive T V W ∧ Hesse T V W ∧ T≠0 ∧ V≠0 ∧ W≠0 ∧
      (37 : ℤ) ∣ T-V-3*W ∧ padicValInt 3 W ≤ padicValInt 3 (t*v*w) := by
  have vt := padicValInt.mul (p := 3) ht hv
  have vw := padicValInt.mul (p := 3) (mul_ne_zero ht hv) hw
  have vn : padicValInt 3 (-t) = padicValInt 3 t := by simp [padicValInt]
  have no37 : ¬ ((37 : ℤ) ∣ t ∧ (37 : ℤ) ∣ v ∧ (37 : ℤ) ∣ w) :=
    hp 37 (by norm_num)
  have elim37 {a b : ℤ} (ha : ¬ (37 : ℤ) ∣ a) (hh : (37 : ℤ) ∣ a*b) : (37 : ℤ) ∣ b :=
    ((show Prime (37 : ℤ) by norm_num).dvd_or_dvd hh).resolve_left ha
  have normalize {a b c : ℤ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
      (h : Hesse a b c) (h37 : (37 : ℤ) ∣ a-b-3*c)
      (h37g : ¬ ((37 : ℤ) ∣ a ∧ (37 : ℤ) ∣ b ∧ (37 : ℤ) ∣ c))
      (bound : padicValInt 3 c ≤ padicValInt 3 (t*v*w)) :
      ∃ T V W : ℤ, Primitive T V W ∧ Hesse T V W ∧ T≠0 ∧ V≠0 ∧ W≠0 ∧
        (37 : ℤ) ∣ T-V-3*W ∧ padicValInt 3 W ≤ padicValInt 3 (t*v*w) := by
    obtain ⟨g,T,V,W,hg,hT,hV,hW,hprim⟩ := exists_primitive a b c hc
    have hT0 : T≠0 := by rintro rfl; exact ha (by simpa using hT)
    have hV0 : V≠0 := by rintro rfl; exact hb (by simpa using hV)
    have hW0 : W≠0 := by rintro rfl; exact hc (by simpa using hW)
    have hg37 : ¬ (37 : ℤ) ∣ g := fun e => h37g
      ⟨by rw [hT]; exact e.mul_right _,by rw [hV]; exact e.mul_right _,by rw [hW]; exact e.mul_right _⟩
    refine ⟨T,V,W,hprim,?_,hT0,hV0,hW0,?_,?_⟩
    · change T^3-V^3-9*T*V*W=64*W^3
      apply mul_left_cancel₀ (pow_ne_zero 3 hg.ne')
      unfold Hesse at h
      rw [hT,hV,hW] at h
      linear_combination h
    · apply elim37 hg37
      convert h37 using 1
      linear_combination -hT+hV+3*hW
    · rw [hW,padicValInt.mul hg.ne' hW0] at bound
      omega
  rcases rotation_line hh with h | h | h
  · exact ⟨t,v,w,hp,hh,ht,hv,hw,h,by omega⟩
  · have hrot : Hesse (-4*v) (16*w) (-t) := by
      unfold Hesse at hh ⊢
      linear_combination 64*hh
    have h37 : (37 : ℤ) ∣ -4*v-16*w-3*(-t) := by convert h using 1 <;> ring
    have hp37 : ¬ ((37 : ℤ) ∣ -4*v ∧ (37 : ℤ) ∣ 16*w ∧ (37 : ℤ) ∣ -t) := by
      rintro ⟨a,b,c⟩
      exact no37 ⟨dvd_neg.mp c,elim37 (by decide) a,elim37 (by decide) b⟩
    exact normalize (mul_ne_zero (by norm_num) hv) (mul_ne_zero (by norm_num) hw)
      (neg_ne_zero.mpr ht) hrot h37 hp37 (by omega)
  · have hrot : Hesse (-16*w) (-4*t) v := by
      unfold Hesse at hh ⊢
      linear_combination 64*hh
    have h37 : (37 : ℤ) ∣ -16*w-(-4*t)-3*v := by convert h using 1 <;> ring
    have hp37 : ¬ ((37 : ℤ) ∣ -16*w ∧ (37 : ℤ) ∣ -4*t ∧ (37 : ℤ) ∣ v) := by
      rintro ⟨a,b,c⟩
      exact no37 ⟨elim37 (by decide) b,c,elim37 (by decide) a⟩
    exact normalize (mul_ne_zero (by norm_num) hw) (mul_ne_zero (by norm_num) ht)
      hv hrot h37 hp37 (by omega)

theorem trip_gain {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w) (hprod : t*v*w≠0) :
    (trip t v w).2.1≠0 ∧ padicValInt 3 (trip t v w).2.1=1 ∧
    (trip t v w).2.2≠0 ∧ padicValInt 3 (trip t v w).2.2=padicValInt 3 (t*v*w)+2 := by
  let N := WholeSquareQTwoDescent.norm (t^3+v^3) (t^3+64*w^3)
  let V := (trip t v w).2.1
  have key : ∀ a b c : ZMod 9, Hesse a b c → (3*a≠0 ∨ 3*b≠0 ∨ 3*c≠0) →
      let n := WholeSquareQTwoDescent.norm (a^3+b^3) (a^3+64*c^3)
      (3*n=0 ∧ n≠0) ∧ (3*(trip a b c).2.1=0 ∧ (trip a b c).2.1≠0) := by
    unfold Hesse trip phi cube₀ WholeSquareQTwoDescent.norm
    decide +kernel
  have dvd9 (n : ℤ) : (9 : ℤ) ∣ n ↔ (n : ZMod 9)=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  have dvd3 (n : ℤ) : (3 : ℤ) ∣ n ↔ 3*(n : ZMod 9)=0 := by
    rw [show (3 : ZMod 9)*(n : ZMod 9)=((3*n : ℤ) : ZMod 9) by push_cast; ring,← dvd9]
    omega
  have hp9 : 3*(t : ZMod 9)≠0 ∨ 3*(v : ZMod 9)≠0 ∨ 3*(w : ZMod 9)≠0 := by
    by_contra! h
    exact hp 3 Nat.prime_three (by push_cast; exact ⟨(dvd3 _).mpr h.1,(dvd3 _).mpr h.2.1,(dvd3 _).mpr h.2.2⟩)
  have eq9 : Hesse (t : ZMod 9) v w := by
    unfold Hesse at hh ⊢
    have e := congrArg (Int.cast : ℤ → ZMod 9) hh
    push_cast at e
    exact e
  obtain ⟨⟨N3,N9⟩,⟨V3,V9⟩⟩ := key (t : ZMod 9) v w eq9 hp9
  have eqN : (N : ZMod 9)=WholeSquareQTwoDescent.norm ((t : ZMod 9)^3+v^3) ((t : ZMod 9)^3+64*w^3) := by
    dsimp [N,WholeSquareQTwoDescent.norm]; push_cast; ring
  have eqV : (V : ZMod 9)=(trip (t : ZMod 9) v w).2.1 := by
    dsimp [V,trip,phi,cube₀,WholeSquareQTwoDescent.norm]; push_cast; ring
  obtain ⟨hN0,hNval⟩ := val_one ((dvd3 N).mpr (by rw [eqN]; exact N3))
    (fun h => N9 (by rw [← eqN]; exact (dvd9 N).mp h))
  obtain ⟨hV0,hVval⟩ := val_one ((dvd3 V).mpr (by rw [eqV]; exact V3))
    (fun h => V9 (by rw [← eqV]; exact (dvd9 V).mp h))
  have ew : (trip t v w).2.2=N*(3*(t*v*w)) := by dsimp [trip,phi,N]; ring
  have h3 : (3 : ℤ)≠0 := by norm_num
  refine ⟨hV0,hVval,?_,?_⟩
  · rw [ew]; exact mul_ne_zero hN0 (mul_ne_zero h3 hprod)
  · rw [ew,padicValInt.mul hN0 (mul_ne_zero h3 hprod),hNval,padicValInt.mul h3 hprod,val_three]
    omega

#print axioms dual_map
#print axioms tate_of_dual
#print axioms rotate_to_line
#print axioms trip_gain

end OMA.SemiMagicCubes.WholeSquareMarkedGridDescent
