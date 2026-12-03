import WholeSquareQTwoDescentEisenstein
import WholeSquareQTwoDescentRational

/-! A 3-adic infinite descent excludes every rational lift of a product shape at `q = 2`. -/
namespace OMA.SemiMagicCubes.WholeSquareQTwoDescent

open RectangleQuotientRankDual

private def dualCoordinates (γ : ℤ × ℤ) := zsmul (-znorm γ) (zmul (1,2) γ)

private def dualEquation (f g w : ℚ) : Prop :=
  (f+g+w)*(2*f-g-w)*(f-2*g+w) = 7*w^3

private theorem norm_dual {t v w : ℤ} {γ : ℤ × ℤ}
    (hc : (v-w,t+v) = zmul (1,2) (zcube γ)) :
    let f := (dualCoordinates γ).1
    let g := (dualCoordinates γ).2
    norm f g = norm (v-w) (t+v) ∧
      cube₀ f g = norm f g*(v-w) ∧ cube₁ f g = norm f g*(t+v) := by
  have h₁ := congrArg Prod.fst hc
  have h₂ := congrArg Prod.snd hc
  change v-w = _ at h₁
  change t+v = _ at h₂
  rcases γ with ⟨a,b⟩
  dsimp only [dualCoordinates]
  rw [h₁,h₂]
  simp only [norm,cube₀,cube₁,znorm,zsmul,zmul,zcube]
  exact ⟨by ring, by ring, by ring⟩

private theorem dual_map {t v w : ℤ} {γ : ℤ × ℤ} (hh : Hesse t v w)
    (hc : (v-w,t+v) = zmul (1,2) (zcube γ)) :
    let f := (dualCoordinates γ).1
    let g := (dualCoordinates γ).2
    dualEquation (f : ℚ) (g : ℚ) (w : ℚ) ∧
      phi (f : ℚ) (g : ℚ) (w : ℚ) = smul3 ((norm f g : ℤ) : ℚ) ((t : ℚ),(v : ℚ),(w : ℚ)) := by
  obtain ⟨hN,h₀,h₁⟩ := norm_dual hc
  dsimp only at hN h₀ h₁ ⊢
  let f := (dualCoordinates γ).1
  let g := (dualCoordinates γ).2
  have rel : (t-v-w)*norm f g = -8*w^3 := by
    rw [hN]
    unfold Hesse at hh
    linear_combination norm_identity t v w + hh
  have eqD : (f+g+w)*(2*f-g-w)*(f-2*g+w) = 7*w^3 := by
    simp only [cube₀,cube₁,norm] at h₀ h₁ rel
    linear_combination -h₁ + 2*h₀ - rel
  refine ⟨?_,?_⟩
  · unfold dualEquation
    exact_mod_cast eqD
  · have pair : phi f g w = smul3 (norm f g) (t,v,w) := by
      simp only [phi,smul3,Prod.mk.injEq]
      exact ⟨by linear_combination h₁-h₀, by linear_combination h₀, trivial⟩
    simp only [phi,smul3,norm,cube₀,cube₁,Prod.mk.injEq] at pair ⊢
    exact ⟨by exact_mod_cast pair.1, by exact_mod_cast pair.2.1, by push_cast; rfl⟩

private theorem tate_of_dual {f g w : ℚ} (hd : dualEquation f g w) (hw : w ≠ 0) :
    ∃ x a b s : ℚ, Tate x a b ∧ x ≠ 0 ∧ tatePhi x a b = smul3 s (phi f g w) := by
  let l := f-2*g+w
  unfold dualEquation at hd
  have hl : l ≠ 0 := by
    intro e
    change f-2*g+w=0 at e
    rw [e,mul_zero] at hd
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hw)) hd.symm
  let x := 7*w/l
  let a := 7*(f+g+w)/l
  let b := 7*(2*f-g-w)/l
  let k := 21/l
  have ha : l*a = 7*(f+g+w) := by dsimp [a]; field_simp
  have hb : l*b = 7*(2*f-g-w) := by dsimp [b]; field_simp
  have hx : l*x = 7*w := by dsimp [x]; field_simp
  have hk : l*k = 21 := by dsimp [k]; field_simp
  refine ⟨x,a,b,k^3,⟨?_,?_⟩,div_ne_zero (mul_ne_zero (by norm_num) hw) hl,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 hl)
    have e : l^3*(a*b) = (l*a)*(l*b)*l := by ring
    rw [e, ← mul_pow,ha,hb,hx]
    dsimp [l]
    linear_combination 49*hd
  · apply mul_left_cancel₀ hl
    dsimp only [l] at ha hb hx ⊢
    linear_combination ha-hb-3*hx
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

private theorem trip_gain {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w) (hw : w ≠ 0) :
    (trip t v w).2.1 ≠ 0 ∧ padicValInt 3 (trip t v w).2.1 = 1 ∧
    (trip t v w).2.2 ≠ 0 ∧ padicValInt 3 (trip t v w).2.2 = padicValInt 3 w+2 := by
  let N := norm (t^3+v^3) (t^3-7*w^3)
  let V := (trip t v w).2.1
  have key : ∀ a b c : ZMod 9, 3*c=0 → 3*(a-b)=0 → 3*b≠0 →
      (3*norm (a^3+b^3) (a^3-7*c^3)=0 ∧ norm (a^3+b^3) (a^3-7*c^3)≠0) ∧
      (3*(trip a b c).2.1=0 ∧ (trip a b c).2.1≠0) := by
    unfold trip phi cube₀ norm
    decide +kernel
  have dvd9 (n : ℤ) : (9 : ℤ) ∣ n ↔ (n : ZMod 9) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  have dvd3 (n : ℤ) : (3 : ℤ) ∣ n ↔ 3*(n : ZMod 9) = 0 := by
    rw [show (3 : ZMod 9)*(n : ZMod 9)=((3*n : ℤ) : ZMod 9) by push_cast; ring, ← dvd9]
    omega
  obtain ⟨h3, htv⟩ := local_three hh
  obtain ⟨ht3, hv3⟩ := units_three hp hh
  have tva : 3*((t : ZMod 9)-v)=0 := by simpa using (dvd3 _).mp htv
  obtain ⟨⟨N3,N9⟩,⟨V3,V9⟩⟩ := key (t : ZMod 9) v w ((dvd3 w).mp h3) tva
    (fun h => hv3 ((dvd3 v).mpr h))
  have eqN : (N : ZMod 9)=norm ((t : ZMod 9)^3+v^3) ((t : ZMod 9)^3-7*w^3) := by
    dsimp [N,norm]; push_cast; ring
  have eqV : (V : ZMod 9)=(trip (t : ZMod 9) v w).2.1 := by
    dsimp [V,trip,phi,cube₀,norm]; push_cast; ring
  obtain ⟨hN0,hNval⟩ := val_one ((dvd3 N).mpr (by rw [eqN]; exact N3))
    (fun h => N9 (by rw [← eqN]; exact (dvd9 N).mp h))
  obtain ⟨hV0,hVval⟩ := val_one ((dvd3 V).mpr (by rw [eqV]; exact V3))
    (fun h => V9 (by rw [← eqV]; exact (dvd9 V).mp h))
  have ht0 : t ≠ 0 := fun h => ht3 (h ▸ dvd_zero 3)
  have hv0 : v ≠ 0 := fun h => hv3 (h ▸ dvd_zero 3)
  have h3t := mul_ne_zero (by norm_num : (3 : ℤ) ≠ 0) ht0
  have h3tv := mul_ne_zero h3t hv0
  change V ≠ 0 ∧ padicValInt 3 V = 1 ∧ N*(3*t*v*w) ≠ 0 ∧
    padicValInt 3 (N*(3*t*v*w)) = padicValInt 3 w+2
  refine ⟨hV0,hVval,mul_ne_zero hN0 (mul_ne_zero h3tv hw),?_⟩
  rw [padicValInt.mul hN0 (mul_ne_zero h3tv hw), hNval, padicValInt.mul h3tv hw,
    padicValInt.mul h3t hv0, padicValInt.mul (by norm_num) ht0, val_three, val_zero ht3, val_zero hv3]
  omega

private theorem measure_drop {t v w T V W : ℤ} (hp : Primitive t v w) (hh : Hesse t v w)
    (hw : w ≠ 0) (hp' : Primitive T V W) (hh' : Hesse T V W) (hw' : W ≠ 0)
    (he : (trip T V W).2.1*w = (trip T V W).2.2*v ∨
      (trip T V W).2.1*w = (trip T V W).2.2*(-t)) :
    padicValInt 3 W < padicValInt 3 w := by
  obtain ⟨hv0,hv,hW0,hW⟩ := trip_gain hp' hh' hw'
  obtain ⟨ht3,hv3⟩ := units_three hp hh
  have hn3 : ¬ (3 : ℤ) ∣ -t := by simpa using ht3
  have hv_ne : v ≠ 0 := by rintro rfl; exact hv3 (dvd_zero 3)
  have hn_ne : -t ≠ 0 := by intro e; exact hn3 (by rw [e]; exact dvd_zero 3)
  rcases he with e | e
  · have h := congrArg (padicValInt 3) e
    rw [padicValInt.mul hv0 hw,hv,padicValInt.mul hW0 hv_ne,hW,val_zero hv3] at h
    omega
  · have h := congrArg (padicValInt 3) e
    rw [padicValInt.mul hv0 hw,hv,padicValInt.mul hW0 hn_ne,hW,val_zero hn3] at h
    omega

private theorem descent_step {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w) (hw : w ≠ 0) :
    ∃ T V W : ℤ, Primitive T V W ∧ Hesse T V W ∧ W ≠ 0 ∧ padicValInt 3 W < padicValInt 3 w := by
  obtain ⟨γ,hγ⟩ := eisenstein_cube hp hh hw
  obtain ⟨hD,hDual⟩ := dual_map hh hγ
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨x,a,b,s,ht,hx,hs⟩ := tate_of_dual hD hwq
  rw [hDual] at hs
  obtain ⟨t',v',w',c,hH',hw',hrel⟩ := lift_tate ht hx
  obtain ⟨T,V,W,k,hp',_,hW0,hT,hV,hW⟩ := primitive_rat t' v' w' hw'
  have hH : Hesse T V W := by
    change T^3-V^3-3*T*V*W = -7*W^3
    have e : ((T^3-V^3-3*T*V*W : ℤ) : ℚ) = ((-7*W^3 : ℤ) : ℚ) := by
      push_cast
      rw [hT,hV,hW]
      unfold Hesse at hH'
      linear_combination k^3*hH'
    exact_mod_cast e
  have eTrip : trip (T : ℚ) (V : ℚ) (W : ℚ) = smul3 (k^9) (trip t' v' w') := by
    rw [hT,hV,hW,trip_scale]
  refine ⟨T,V,W,hp',hH,hW0,measure_drop hp hh hw hp' hH hW0 ?_⟩
  have eV : (((trip T V W).2.1 : ℤ) : ℚ) = (trip (T : ℚ) (V : ℚ) (W : ℚ)).2.1 := by
    simp only [trip,phi,norm,cube₀]; push_cast; ring
  have eW : (((trip T V W).2.2 : ℤ) : ℚ) = (trip (T : ℚ) (V : ℚ) (W : ℚ)).2.2 := by
    simp only [trip,phi,norm]; push_cast; ring
  rcases hrel with e | e
  · left
    have z : (((trip T V W).2.1*w : ℤ) : ℚ) = (((trip T V W).2.2*v : ℤ) : ℚ) := by
      push_cast
      rw [eV,eW,eTrip,e,hs]
      simp only [smul3]
      ring
    exact_mod_cast z
  · right
    have z : (((trip T V W).2.1*w : ℤ) : ℚ) = (((trip T V W).2.2*(-t) : ℤ) : ℚ) := by
      push_cast
      rw [eV,eW,eTrip,e,hs]
      simp only [smul3,neg3]
      ring
    exact_mod_cast z

theorem hesse_w_eq_zero {t v w : ℚ} (hh : Hesse t v w) : w = 0 := by
  by_contra hw
  obtain ⟨T,V,W,k,hp,_,hW0,hT,hV,hW⟩ := primitive_rat t v w hw
  have hInt : Hesse T V W := by
    change T^3-V^3-3*T*V*W = -7*W^3
    have e : ((T^3-V^3-3*T*V*W : ℤ) : ℚ) = ((-7*W^3 : ℤ) : ℚ) := by
      push_cast
      rw [hT,hV,hW]
      unfold Hesse at hh
      linear_combination k^3*hh
    exact_mod_cast e
  suffices no : ∀ n : ℕ, ∀ T V W : ℤ, Primitive T V W → Hesse T V W →
      W ≠ 0 → padicValInt 3 W ≠ n by exact no _ T V W hp hInt hW0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T V W hp hH hW hval
    obtain ⟨T',V',W',hp',hH',hW',hlt⟩ := descent_step hp hH hW
    exact ih _ (by simpa [hval] using hlt) T' V' W' hp' hH' hW' rfl

theorem tate_only_zero (x a b : ℚ) (h : Tate x a b) : x = 0 := by
  by_contra hx
  obtain ⟨t,v,w,_,hh,hw,_⟩ := lift_tate h hx
  exact hw (hesse_w_eq_zero hh)

theorem minus_only_zero {X Y : ℚ} (h : WholeSquareShapeQuotients.Minus 7 X Y) : X = 0 := by
  have hX := tate_only_zero _ _ _ (tate_of_minus h)
  linarith

theorem no_lift {k v w h : ℚ} (hc : WholeSquareProductShape.Conditions k v w h)
    (hd : WholeSquareShapeQuotients.parameter k v w = 7) : False :=
  excludes_shape_of_tate tate_only_zero hc hd

#print axioms descent_step
#print axioms hesse_w_eq_zero
#print axioms minus_only_zero
#print axioms no_lift

end OMA.SemiMagicCubes.WholeSquareQTwoDescent
