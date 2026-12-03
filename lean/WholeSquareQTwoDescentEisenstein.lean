import WholeSquareQTwoDescentBase

/-! The Eisenstein factor of the cubic at `q = 2`, with the ramified factor removed. -/
namespace OMA.SemiMagicCubes.WholeSquareQTwoDescent

open RectangleQuotientRankDual RectangleQuotientRankFactorization NumberField

private theorem norm_odd {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w) :
    ¬ (2 : ℤ) ∣ norm (v-w) (t+v) := by
  have key : ∀ t v w : ZMod 16, Hesse t v w → 8 * norm (v-w) (t+v) = 0 →
      8*t=0 ∧ 8*v=0 ∧ 8*w=0 := by
    unfold Hesse norm
    decide +kernel
  have parity (n : ℤ) : (2 : ℤ) ∣ n ↔ (8 : ZMod 16)*(n : ZMod 16)=0 := by
    rw [show (8 : ZMod 16)*(n : ZMod 16) = ((8*n : ℤ) : ZMod 16) by push_cast; ring,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  intro h₂
  unfold Hesse at h
  have hc := congrArg (Int.cast : ℤ → ZMod 16) h
  push_cast at hc
  have hc₂ := (parity _).mp h₂
  unfold norm at hc₂
  push_cast at hc₂
  obtain ⟨ht, hv, hw⟩ := key _ _ _ hc hc₂
  exact hp 2 Nat.prime_two (by
    push_cast
    exact ⟨(parity _).mpr ht, (parity _).mpr hv, (parity _).mpr hw⟩)

section Field

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
local notation3 "η" => hζ.toInteger

include hζ in
private theorem eisenstein_cube_aux {t v w f g : ℤ} (hp : Primitive t v w)
    (hh : Hesse t v w) (hw : w ≠ 0)
    (hf : v-w=f-2*g) (hg : t+v=2*f-g) (hg3 : (3 : ℤ) ∣ g) :
    ∃ γ : ℤ × ℤ, (f,g) = zcube γ := by
  have hN : norm (v-w) (t+v) = 3 * norm f g := by
    rw [hf, hg]; unfold norm; ring
  have hN₂ : ¬ (2 : ℤ) ∣ norm f g := fun h =>
    norm_odd hp hh (by rw [hN]; exact dvd_mul_of_dvd_right h 3)
  have hN₃ : ¬ (3 : ℤ) ∣ norm f g := by
    obtain ⟨m, hm⟩ := hg3
    obtain ⟨n, hn⟩ := (local_three hh).1
    have hf3 : ¬ (3 : ℤ) ∣ f := by
      rintro ⟨c, hc⟩
      exact (units_three hp hh).2 ⟨n+c-2*m, by linarith⟩
    intro h
    apply hf3
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    obtain ⟨k, hk⟩ := h
    exact ⟨k+f*m-3*m^2, by unfold norm at hk; rw [hm] at hk; linear_combination hk⟩
  set J := ev (η : 𝓞 K) (f,g)
  set J' := ev ((η : 𝓞 K)^2) (f,g)
  set A : 𝓞 K := (t : 𝓞 K)-v-w
  have hrel := eta_rel hζ
  have hnorm : J * J' = ((norm f g : ℤ) : 𝓞 K) := ev_norm hrel (f,g)
  have eqprod : J * (3*A*J') = (-2*(w : 𝓞 K))^3 := by
    have eqint : (3*(t-v-w))*norm f g = (-2*w)^3 := by
      unfold Hesse at hh
      linear_combination norm_identity t v w - (t-v-w)*hN + hh
    have hc := congrArg (Int.cast : ℤ → 𝓞 K) eqint
    push_cast at hc
    rw [← hnorm] at hc
    dsimp [A]
    linear_combination hc
  have hJ : J ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at eqprod
    have hw' : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
    exact (pow_ne_zero 3 (mul_ne_zero (by norm_num) hw')) eqprod.symm
  have hc {p : ℕ} (hprime : p.Prime) (hnd : ¬ (p : ℤ) ∣ norm f g) :
      IsCoprime J (p : 𝓞 K) := by
    have hcI := (Int.prime_iff_natAbs_prime.mpr (by simpa using hprime) : Prime (p : ℤ))
    have hcK := ((hcI.coprime_iff_not_dvd.mpr hnd).symm).map (Int.castRingHom (𝓞 K))
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hcK
    rw [← hnorm] at hcK
    exact hcK.of_mul_left_left
  have h2 : IsCoprime J (2 : 𝓞 K) := by simpa using hc Nat.prime_two hN₂
  have h3 : IsCoprime J (3 : 𝓞 K) := by simpa using hc Nat.prime_three hN₃
  obtain ⟨r,s,e,hbez⟩ := primitive_bezout hp
  have bez : (r : 𝓞 K)*t + (s : 𝓞 K)*v + (e : 𝓞 K)*w = 1 := by exact_mod_cast hbez
  have hf' : (v : 𝓞 K)-w=(f : 𝓞 K)-2*g := by exact_mod_cast hf
  have hg' : (t : 𝓞 K)+v=2*(f : 𝓞 K)-g := by exact_mod_cast hg
  have support {p : 𝓞 K} (hprime : Prime p) (hJp : p ∣ J) :
      ¬ p ∣ A ∧ ¬ p ∣ J' := by
    have n2 : ¬ p ∣ 2 := fun h => hprime.not_isUnit (h2.isUnit_of_dvd' hJp h)
    have n3 : ¬ p ∣ 3 := fun h => hprime.not_isUnit (h3.isUnit_of_dvd' hJp h)
    have wp : p ∣ (w : 𝓞 K) := by
      have h := hJp.trans (Dvd.intro _ eqprod)
      exact (hprime.dvd_or_dvd (hprime.dvd_of_dvd_pow h)).resolve_left
        (fun h => n2 (dvd_neg.mp h))
    have finish (vp : p ∣ (v : 𝓞 K)) (tp : p ∣ (t : 𝓞 K)) : False := by
      apply hprime.not_isUnit
      apply isUnit_of_dvd_one
      rw [← bez]
      exact dvd_add (dvd_add (tp.mul_left _) (vp.mul_left _)) (wp.mul_left _)
    have nonsq {x : 𝓞 K} (hx : x*x = -3) : ¬ p ∣ x := by
      intro h
      exact n3 (dvd_neg.mp (hx ▸ dvd_mul_of_dvd_left h x))
    constructor
    · intro ap
      have lp : p ∣ (1+2*η)*J := hJp.mul_left _
      have id : (1+2*η)*J - A*η + (w : 𝓞 K)*(1-η) = (v : 𝓞 K)*(1+2*η) := by
        dsimp [J, A, ev]
        linear_combination (2*(g : 𝓞 K))*hrel - hf' - η*hg'
      have vp := (hprime.dvd_or_dvd (id ▸ dvd_add (dvd_sub lp (ap.mul_right _))
        (wp.mul_right _))).resolve_right
        (nonsq (by linear_combination 4*hrel))
      apply finish vp
      have id' : (t : 𝓞 K) = A+v+w := by dsimp [A]; ring
      rw [id']
      exact dvd_add (dvd_add ap vp) wp
    · intro jp
      have id : J-J' = (g : 𝓞 K)*(η-η^2) := by dsimp [J,J',ev]; ring
      have gp := (hprime.dvd_or_dvd (id ▸ dvd_sub hJp jp)).resolve_right
        (nonsq (by linear_combination (η^2-3*η+3)*hrel))
      have fp : p ∣ (f : 𝓞 K) := by
        have id' : (f : 𝓞 K) = J-(g : 𝓞 K)*η := by dsimp [J,ev]; ring
        rw [id']; exact dvd_sub hJp (gp.mul_right _)
      have vp : p ∣ (v : 𝓞 K) := by
        have id' : (v : 𝓞 K) = (f : 𝓞 K)-2*g+w := by linear_combination hf'
        rw [id']; exact dvd_add (dvd_sub fp (gp.mul_left _)) wp
      have id' : (t : 𝓞 K) = 2*(f : 𝓞 K)-g-v := by linear_combination hg'
      apply finish vp
      rw [id']; exact dvd_sub (dvd_sub (fp.mul_left _) gp) vp
  have cA : IsCoprime J A := isCoprime_of_prime_dvd (fun h => hJ h.1)
    (fun p pp pj => (support pp pj).1)
  have cJ : IsCoprime J J' := isCoprime_of_prime_dvd (fun h => hJ h.1)
    (fun p pp pj => (support pp pj).2)
  obtain ⟨d,u,hd⟩ := exists_associated_pow_of_mul_eq_pow' ((h3.mul_right cA).mul_right cJ) eqprod
  have unit_repr : ∃ (σ : ℤ) (i : Fin 3), (σ = 1 ∨ σ = -1) ∧ (u : 𝓞 K) = σ * η ^ (i : ℕ) := by
    have hu := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
    fin_cases hu
    · exact ⟨1, 0, Or.inl rfl, by simp⟩
    · exact ⟨-1, 0, Or.inr rfl, by simp⟩
    · exact ⟨1, 1, Or.inl rfl, by simp⟩
    · exact ⟨-1, 1, Or.inr rfl, by simp⟩
    · exact ⟨1, 2, Or.inl rfl, by simp⟩
    · exact ⟨-1, 2, Or.inr rfl, by simp⟩
  obtain ⟨σ,i,hs,hu⟩ := unit_repr
  obtain ⟨⟨a,b⟩,hab⟩ := ev_surj hζ d
  have hdec : (f,g) = zsmul σ (zmul (zpowζ i) (zcube (a,b))) := by
    apply ev_inj hζ
    rw [ev_zsmul, ev_zmul hrel, ev_zpowζ hζ, ev_zcube hrel, hab]
    change J = _
    rw [← hd, hu]
    ring
  have h₂ := congrArg Prod.snd hdec
  have h₁ := congrArg Prod.fst hdec
  have hz : (g : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mpr (by exact_mod_cast hg3)
  have hfz : (f : ZMod 3) ≠ 0 := by
    intro h
    apply hN₃
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (norm f g) 3).mp
    simp [norm, h, hz]
  have hi : i = 0 := by
    fin_cases i
    · rfl
    all_goals
      exfalso
      have e₁ := congrArg (Int.cast : ℤ → ZMod 3) h₁
      have e₂ := congrArg (Int.cast : ℤ → ZMod 3) h₂
      simp [zsmul, zpowζ, zmul, zcube] at e₁ e₂
      push_cast at e₁ e₂
      revert e₁ e₂ hfz hz
      generalize (a : ZMod 3) = A
      generalize (b : ZMod 3) = B
      generalize (f : ZMod 3) = F
      generalize (g : ZMod 3) = G
      generalize (σ : ZMod 3) = S
      revert A B F G S
      decide
  have z0 : zpowζ 0 = (1,0) := rfl
  rcases hs with hs | hs
  · refine ⟨(a,b), ?_⟩
    rw [hdec, hi, hs, z0]
    simp [zsmul, zpowζ, zmul]
  · refine ⟨(-a,-b), ?_⟩
    rw [hdec, hi, hs, z0]
    simp only [zsmul,zpowζ,zmul,zcube,Prod.mk.injEq]
    constructor <;> ring

end Field

set_option backward.isDefEq.respectTransparency false in
theorem eisenstein_cube {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w) (hw : w ≠ 0) :
    ∃ γ : ℤ × ℤ, (v-w,t+v) = zmul (1,2) (zcube γ) := by
  obtain ⟨k,hk⟩ := nine_dvd hp hh
  obtain ⟨n,hn⟩ := (local_three hh).1
  let g := w+3*k
  let f := v-w+2*g
  have hf : v-w=f-2*g := by dsimp [f]; ring
  have hg : t+v=2*f-g := by dsimp [f,g]; linarith
  have hg3 : (3 : ℤ) ∣ g := ⟨n+k, by dsimp [g]; linarith⟩
  let K := CyclotomicField 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec (n := 3) ℚ K
  obtain ⟨γ,hγ⟩ := eisenstein_cube_aux hζ hp hh hw hf hg hg3
  refine ⟨γ, ?_⟩
  rw [← hγ]
  simp only [zmul, Prod.mk.injEq]
  exact ⟨by linear_combination hf, by linear_combination hg⟩

#print axioms eisenstein_cube

end OMA.SemiMagicCubes.WholeSquareQTwoDescent
