import WholeSquareQTwoDescentRational

/-! The two cubic models for the plus quotient at the marked sample's ratio `4/3`. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedGridDescent

open RectangleQuotientRankDual
open WholeSquareQTwoDescent (cube₀ cube₁ smul3)

def Hesse {R : Type*} [CommRing R] (t v w : R) : Prop :=
  t^3-v^3-9*t*v*w=64*w^3

def Tate (x a b : ℚ) : Prop := a*b=x^3 ∧ a-b=9*x+64

def phi {R : Type*} [CommRing R] (f g m : R) : R × R × R :=
  (cube₁ f g - cube₀ f g - 3 * (WholeSquareQTwoDescent.norm f g * m), cube₀ f g + 3 * (WholeSquareQTwoDescent.norm f g * m), WholeSquareQTwoDescent.norm f g * m)

def trip {R : Type*} [CommRing R] (t v w : R) : R × R × R :=
  phi (t ^ 3 + v ^ 3) (t ^ 3 + 64 * w ^ 3) (3 * t * v * w)

theorem phi_scale {R : Type*} [CommRing R] (k f g m : R) :
    phi (k * f) (k * g) (k * m) = smul3 (k ^ 3) (phi f g m) := by
  simp only [phi, smul3, cube₀, cube₁, WholeSquareQTwoDescent.norm, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem trip_scale {R : Type*} [CommRing R] (k t v w : R) :
    trip (k * t) (k * v) (k * w) = smul3 (k ^ 9) (trip t v w) := by
  unfold trip
  have h₁ : (k*t)^3 + (k*v)^3 = k^3*(t^3+v^3) := by ring
  have h₂ : (k*t)^3 + 64*(k*w)^3 = k^3*(t^3+64*w^3) := by ring
  have h₃ : 3*(k*t)*(k*v)*(k*w) = k^3*(3*t*v*w) := by ring
  rw [h₁, h₂, h₃, phi_scale, ← pow_mul]

theorem exists_primitive (a b d : ℤ) (hd : d ≠ 0) :
    ∃ (g t v w : ℤ), 0 < g ∧ a=g*t ∧ b=g*v ∧ d=g*w ∧ Primitive t v w := by
  let g : ℤ := ((Int.gcd ((Int.gcd a b : ℕ) : ℤ) d : ℕ) : ℤ)
  have hg : 0 < g := by dsimp [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hd
  obtain ⟨t,ht⟩ : g ∣ a := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left a b)
  obtain ⟨v,hv⟩ : g ∣ b := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right a b)
  obtain ⟨w,hw⟩ : g ∣ d := Int.gcd_dvd_right _ _
  refine ⟨g,t,v,w,hg,ht,hv,hw,?_⟩
  intro p hp ⟨hpt,hpv,hpw⟩
  have h₁ : g*p ∣ a := by rw [ht]; exact mul_dvd_mul_left g hpt
  have h₂ : g*p ∣ b := by rw [hv]; exact mul_dvd_mul_left g hpv
  have h₃ : g*p ∣ d := by rw [hw]; exact mul_dvd_mul_left g hpw
  have hdvd : g*p ∣ g := Int.dvd_coe_gcd (Int.dvd_coe_gcd h₁ h₂) h₃
  obtain ⟨e,he⟩ := hdvd
  have hp₁ : (p : ℤ) ∣ 1 := ⟨e, mul_left_cancel₀ hg.ne' (by linear_combination he)⟩
  exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hp₁)

theorem fourier {t v w : ℤ} (h : Hesse t v w) :
    (t-v-3*w)*WholeSquareQTwoDescent.norm (v-3*w) (t+v) = 37*w^3 := by
  unfold Hesse at h
  unfold WholeSquareQTwoDescent.norm
  linear_combination h

theorem dvd37_iff (n : ℤ) : (37 : ℤ) ∣ n ↔ (n : ZMod 37) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem rotation_line {t v w : ℤ} (h : Hesse t v w) :
    (37 : ℤ) ∣ t-v-3*w ∨ (37 : ℤ) ∣ 3*t-4*v-16*w ∨ (37 : ℤ) ∣ 4*t-3*v-16*w := by
  have E : (t-v-3*w)*(3*t-4*v-16*w)*(4*t-3*v-16*w) =
      37*(-16*v*w^2-4*v^2*w+16*t*w^2+11*t*v*w+t*v^2-4*t^2*w-t^2*v) := by
    unfold Hesse at h
    linear_combination 12*h
  have e := congrArg (Int.cast : ℤ → ZMod 37) E
  push_cast at e
  have h37 : (37 : ZMod 37) = 0 := by decide
  rw [h37,zero_mul] at e
  rcases mul_eq_zero.mp e with e | e
  · rcases mul_eq_zero.mp e with e | e
    · exact .inl ((dvd37_iff _).mpr (by push_cast; exact e))
    · exact .inr (.inl ((dvd37_iff _).mpr (by push_cast; exact e)))
  · exact .inr (.inr ((dvd37_iff _).mpr (by push_cast; exact e)))

theorem norm_not_37 {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w)
    (hA : (37 : ℤ) ∣ t-v-3*w) : ¬ (37 : ℤ) ∣ WholeSquareQTwoDescent.norm (v-3*w) (t+v) := by
  let N := WholeSquareQTwoDescent.norm (v-3*w) (t+v)
  obtain ⟨d,hd⟩ := hA
  have hN : d*N=w^3 := by
    apply mul_left_cancel₀ (by norm_num : (37 : ℤ) ≠ 0)
    linear_combination fourier h - N*hd
  intro hn
  have p37 : Nat.Prime 37 := by norm_num
  have hw : (37 : ℤ) ∣ w := Int.Prime.dvd_pow' p37 (hN ▸ hn.mul_left d)
  have hc : ((t-v-3*w : ℤ) : ZMod 37)=0 := (dvd37_iff _).mp ⟨d,hd⟩
  have hz : (w : ZMod 37)=0 := (dvd37_iff _).mp hw
  push_cast at hc
  rw [hz] at hc
  have ht : (t : ZMod 37)=(v : ZMod 37) := by linear_combination hc
  have he := (dvd37_iff _).mp hn
  change ((N : ℤ) : ZMod 37)=0 at he
  dsimp [N,WholeSquareQTwoDescent.norm] at he
  push_cast at he
  rw [ht,hz] at he
  have ev : (3 : ZMod 37)*(v : ZMod 37)^2=0 := by linear_combination he
  have hv : (v : ZMod 37)=0 :=
    (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp ((mul_eq_zero.mp ev).resolve_left (by decide))
  exact hp 37 p37 (by
    push_cast
    exact ⟨(dvd37_iff _).mpr (ht.trans hv),(dvd37_iff _).mpr hv,hw⟩)

theorem local_three {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w) :
    (3 : ℤ) ∣ t-v-w ∧ (¬ (3 : ℤ) ∣ t ∨ ¬ (3 : ℤ) ∣ v ∨ ¬ (3 : ℤ) ∣ w) := by
  have key : ∀ t v w : ZMod 3, Hesse t v w → t-v-w=0 := by
    unfold Hesse
    decide
  unfold Hesse at h
  have e := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at e
  have e' : ((t-v-w : ℤ) : ZMod 3)=0 := by push_cast; exact key _ _ _ e
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e',?_⟩
  by_contra! hbad
  exact hp 3 Nat.prime_three (by push_cast; exact hbad)

theorem parity_fourier {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w) :
    ((v-3*w : ℤ) : ZMod 2)=1 ∧ ((t+v : ℤ) : ZMod 2)=0 := by
  have key : ∀ t v w : ZMod 2, Hesse t v w → (t≠0 ∨ v≠0 ∨ w≠0) →
      v-3*w=1 ∧ t+v=0 := by
    unfold Hesse
    decide
  unfold Hesse at h
  have e := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at e
  have hprim : (t : ZMod 2)≠0 ∨ (v : ZMod 2)≠0 ∨ (w : ZMod 2)≠0 := by
    by_contra! hb
    exact hp 2 Nat.prime_two ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb.2.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb.2.2⟩
  obtain ⟨hf,hg⟩ := key _ _ _ e hprim
  push_cast
  exact ⟨hf,hg⟩

theorem nine_dvd {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w) (hw : (3 : ℤ) ∣ w) :
    (9 : ℤ) ∣ t-v-3*w ∧ ¬ (3 : ℤ) ∣ v := by
  have e := (local_three hp h).1
  obtain ⟨n,hn⟩ := hw
  obtain ⟨m,hm⟩ : (3 : ℤ) ∣ t-v := by
    have := dvd_add e (show (3 : ℤ) ∣ w from ⟨n,hn⟩)
    simpa using this
  have ht : t=v+3*m := by linarith
  have hv : ¬ (3 : ℤ) ∣ v := fun h' => hp 3 Nat.prime_three (by
    push_cast
    exact ⟨by rw [ht]; exact dvd_add h' (dvd_mul_right 3 m),h',⟨n,hn⟩⟩)
  unfold Hesse at h
  rw [ht,hn] at h
  have hdiv : (3 : ℤ) ∣ v^2*m := by
    refine ⟨-(v*m^2+m^3-v^2*n-3*m*v*n-64*n^3), ?_⟩
    apply mul_left_cancel₀ (by norm_num : (9 : ℤ)≠0)
    linear_combination h
  obtain ⟨k,hk⟩ := (Int.prime_three.dvd_or_dvd hdiv).resolve_left
    (fun h' => hv (Int.prime_three.dvd_of_dvd_pow h'))
  exact ⟨⟨k-n,by linarith⟩,hv⟩

theorem tate_of_plus {X Y : ℚ} (h : WholeSquareShapeQuotients.Plus (37/27) X Y) :
    Tate (9*X/4) ((27*Y+81*X+256)/8) ((27*Y-81*X-256)/8) := by
  unfold WholeSquareShapeQuotients.Plus at h
  constructor
  · linear_combination (729/64 : ℚ)*h
  · ring

#print axioms rotation_line
#print axioms norm_not_37
#print axioms parity_fourier
#print axioms nine_dvd
#print axioms tate_of_plus

end OMA.SemiMagicCubes.WholeSquareMarkedGridDescent
