import WholeSquareMarkedGridDescentBase

/-! The Eisenstein cube class after selecting the rational Fourier factor at 37. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedGridDescent

open RectangleQuotientRankDual RectangleQuotientRankFactorization NumberField

private theorem remove_ramified {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w) :
    ∃ (f g : ℤ) (j : Fin 2), (v-3*w,t+v)=zmul (sqrt3pow j) (f,g) ∧ ¬ (3 : ℤ) ∣ znorm (f,g) := by
  by_cases hw : (3 : ℤ) ∣ w
  · obtain ⟨⟨k,hk⟩,hv⟩ := nine_dvd hp hh hw
    let g := 3*w+3*k
    let f := v-3*w+2*g
    have hg : (3 : ℤ) ∣ g := ⟨w+k,by dsimp [g]; ring⟩
    have hf : ¬ (3 : ℤ) ∣ f := by
      intro h
      apply hv
      have e : v = f+3*w-2*g := by dsimp [f]; ring
      rw [e]
      exact dvd_sub (dvd_add h (dvd_mul_right 3 w)) (hg.mul_left _)
    refine ⟨f,g,1,?_,?_⟩
    · simp [sqrt3pow,zmul]
      dsimp [f,g]
      constructor <;> linarith
    · intro hn
      obtain ⟨m,hm⟩ := hg
      obtain ⟨n,hn⟩ := hn
      apply hf (Int.prime_three.dvd_of_dvd_pow (n := 2) ?_)
      refine ⟨n+f*m-3*m^2,?_⟩
      simp only [znorm] at hn
      rw [hm] at hn
      linear_combination hn
  · refine ⟨v-3*w,t+v,0,by simp [sqrt3pow,zmul],?_⟩
    intro hn
    have h : (3 : ℤ) ∣ 37*w^3 := by
      rw [← fourier hh]
      exact hn.mul_left _
    exact hw (Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd h).resolve_left (by decide)))

section Field

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
local notation3 "η" => hζ.toInteger

include hζ in
private theorem cube_aux {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w)
    (hw : w≠0) (hA37 : (37 : ℤ) ∣ t-v-3*w) :
    ∃ (γ : ℤ × ℤ) (j : Fin 2), (v-3*w,t+v)=zmul (sqrt3pow j) (zcube γ) := by
  obtain ⟨f,g,j,hfg,h3N⟩ := remove_ramified hp hh
  have hnRam : znorm (sqrt3pow j) = 3^(j : ℕ) := by fin_cases j <;> decide
  have hN : znorm (v-3*w,t+v)=3^(j : ℕ)*znorm (f,g) := by rw [hfg,znorm_zmul,hnRam]
  have h37N : ¬ (37 : ℤ) ∣ znorm (f,g) := fun h =>
    norm_not_37 hp hh hA37 (show (37 : ℤ) ∣ znorm (v-3*w,t+v) by rw [hN]; exact h.mul_left _)
  have hrel := eta_rel hζ
  set J := ev (η : 𝓞 K) (f,g)
  set J' := ev ((η : 𝓞 K)^2) (f,g)
  set A : 𝓞 K := (t : 𝓞 K)-v-3*w
  set L := ev (η : 𝓞 K) (v-3*w,t+v)
  set L' := ev ((η : 𝓞 K)^2) (v-3*w,t+v)
  have hnorm : J*J'=((znorm (f,g) : ℤ) : 𝓞 K) := ev_norm hrel _
  have hL : L = ev (η : 𝓞 K) (sqrt3pow j)*J := by
    dsimp [L,J]
    rw [hfg,ev_zmul hrel]
  have hL' : L' = ev ((η : 𝓞 K)^2) (sqrt3pow j)*J' := by
    dsimp [L',J']
    rw [hfg,ev_zmul (root_sq hrel)]
  have eqprod : J*(3^(j : ℕ)*A*J')=37*(w : 𝓞 K)^3 := by
    have e : (t-v-3*w)*(3^(j : ℕ)*znorm (f,g))=37*w^3 := by
      rw [← hN]
      exact fourier hh
    have ec := congrArg (Int.cast : ℤ → 𝓞 K) e
    push_cast at ec
    rw [← hnorm] at ec
    dsimp [A]
    linear_combination ec
  have hJ : J≠0 := by
    intro h
    rw [h,zero_mul] at eqprod
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast hw : (w : 𝓞 K)≠0))) eqprod.symm
  have hc {p : ℕ} (hprime : p.Prime) (hnd : ¬ (p : ℤ) ∣ znorm (f,g)) :
      IsCoprime J (p : 𝓞 K) := by
    have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hprime)
    have h := (hp'.coprime_iff_not_dvd.mpr hnd).symm.map (Int.castRingHom (𝓞 K))
    simp only [Int.coe_castRingHom, Int.cast_natCast] at h
    rw [← hnorm] at h
    exact h.of_mul_left_left
  have c3 : IsCoprime J (3 : 𝓞 K) := by simpa using hc Nat.prime_three h3N
  have c37 : IsCoprime J (37 : 𝓞 K) := by simpa using hc (by norm_num : Nat.Prime 37) h37N
  obtain ⟨r,s,e,hbez⟩ := primitive_bezout hp
  have bez : (r : 𝓞 K)*t + (s : 𝓞 K)*v + (e : 𝓞 K)*w = 1 := by exact_mod_cast hbez
  have support {p : 𝓞 K} (hprime : Prime p) (hJp : p ∣ J) : ¬ p ∣ A ∧ ¬ p ∣ J' := by
    have n37 : ¬ p ∣ 37 := fun h => hprime.not_isUnit (c37.isUnit_of_dvd' hJp h)
    have n3 : ¬ p ∣ 3 := fun h => hprime.not_isUnit (c3.isUnit_of_dvd' hJp h)
    have wp : p ∣ (w : 𝓞 K) := by
      have h := hJp.trans (Dvd.intro _ eqprod)
      exact hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd h).resolve_left n37)
    have finish (vp : p ∣ (v : 𝓞 K)) (tp : p ∣ (t : 𝓞 K)) : False := by
      apply hprime.not_isUnit
      apply isUnit_of_dvd_one
      rw [← bez]
      exact dvd_add (dvd_add (tp.mul_left _) (vp.mul_left _)) (wp.mul_left _)
    have nonsq {x : 𝓞 K} (hx : x*x = -3) : ¬ p ∣ x := by
      intro h
      exact n3 (dvd_neg.mp (hx ▸ dvd_mul_of_dvd_left h x))
    have Lp : p ∣ L := by rw [hL]; exact hJp.mul_left _
    constructor
    · intro ap
      have id : L - A*η + 3*(w : 𝓞 K)*(1-η) = (v : 𝓞 K)*(1+2*η) := by
        dsimp [L,A,ev]; push_cast; ring
      have vp := (hprime.dvd_or_dvd (id ▸ dvd_add (dvd_sub Lp (ap.mul_right _))
        ((wp.mul_left _).mul_right _))).resolve_right (nonsq (by linear_combination 4*hrel))
      apply finish vp
      have id' : (t : 𝓞 K) = A+v+3*w := by dsimp [A]; ring
      rw [id']
      exact dvd_add (dvd_add ap vp) (wp.mul_left _)
    · intro jp
      have Lp' : p ∣ L' := by rw [hL']; exact jp.mul_left _
      have id : L-L' = ((t : 𝓞 K)+v)*(η-η^2) := by dsimp [L,L',ev]; push_cast; ring
      have gp := (hprime.dvd_or_dvd (id ▸ dvd_sub Lp Lp')).resolve_right
        (nonsq (by linear_combination (η^2-3*η+3)*hrel))
      have vp : p ∣ (v : 𝓞 K) := by
        have id' : (v : 𝓞 K) = L + 3*w - ((t : 𝓞 K)+v)*η := by dsimp [L,ev]; push_cast; ring
        rw [id']; exact dvd_sub (dvd_add Lp (wp.mul_left _)) (gp.mul_right _)
      have id' : (t : 𝓞 K) = ((t : 𝓞 K)+v)-v := by ring
      apply finish vp
      nth_rw 1 [id']
      exact dvd_sub gp vp
  have cA : IsCoprime J A := isCoprime_of_prime_dvd (fun h => hJ h.1)
    (fun p pp pj => (support pp pj).1)
  have cJ : IsCoprime J J' := isCoprime_of_prime_dvd (fun h => hJ h.1)
    (fun p pp pj => (support pp pj).2)
  have eqcube : J*(3^(j : ℕ)*A*J'*37^2)=(37*(w : 𝓞 K))^3 := by
    linear_combination 37^2*eqprod
  obtain ⟨d,u,hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((c3.pow_right.mul_right cA).mul_right cJ).mul_right c37.pow_right) eqcube
  have unit_repr : ∃ (σ : ℤ) (i : Fin 3), (σ=1 ∨ σ= -1) ∧ (u : 𝓞 K) = σ*η^(i : ℕ) := by
    have hu := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
    fin_cases hu
    · exact ⟨1,0,.inl rfl,by simp⟩
    · exact ⟨-1,0,.inr rfl,by simp⟩
    · exact ⟨1,1,.inl rfl,by simp⟩
    · exact ⟨-1,1,.inr rfl,by simp⟩
    · exact ⟨1,2,.inl rfl,by simp⟩
    · exact ⟨-1,2,.inr rfl,by simp⟩
  obtain ⟨σ,i,hs,hu⟩ := unit_repr
  obtain ⟨⟨a,b⟩,hab⟩ := ev_surj hζ d
  have hdec : (f,g) = zsmul σ (zmul (zpowζ i) (zcube (a,b))) := by
    apply ev_inj hζ
    rw [ev_zsmul,ev_zmul hrel,ev_zpowζ hζ,ev_zcube hrel,hab]
    change J = _
    rw [← hd,hu]
    ring
  have mod2 : (f : ZMod 2)=1 ∧ (g : ZMod 2)=0 := by
    have ⟨p₁,p₂⟩ := parity_fourier hp hh
    have r₁ := congrArg (fun p : ℤ × ℤ => (p.1 : ZMod 2)) hfg
    have r₂ := congrArg (fun p : ℤ × ℤ => (p.2 : ZMod 2)) hfg
    change ((v-3*w : ℤ) : ZMod 2)=_ at r₁
    change ((t+v : ℤ) : ZMod 2)=_ at r₂
    rw [p₁] at r₁
    rw [p₂] at r₂
    have two : (2 : ZMod 2)=0 := by decide
    fin_cases j <;> simp [sqrt3pow,zmul,two] at r₁ r₂ <;> exact ⟨r₁.symm,r₂.symm⟩
  have hi : i=0 := by
    fin_cases i
    · rfl
    all_goals
      exfalso
      have r₁ := congrArg (Int.cast : ℤ → ZMod 2) (congrArg Prod.fst hdec)
      have r₂ := congrArg (Int.cast : ℤ → ZMod 2) (congrArg Prod.snd hdec)
      simp [zsmul,zpowζ,zmul,zcube] at r₁ r₂
      obtain ⟨f₂,g₂⟩ := mod2
      revert r₁ r₂ f₂ g₂
      generalize (a : ZMod 2) = A
      generalize (b : ZMod 2) = B
      generalize (f : ZMod 2) = F
      generalize (g : ZMod 2) = G
      generalize (σ : ZMod 2) = S
      revert A B F G S
      decide
  have z0 : zpowζ 0 = (1,0) := rfl
  rcases hs with hs | hs
  · refine ⟨(a,b),j,?_⟩
    rw [hfg,hdec,hi,hs,z0]
    simp [zsmul,zmul]
  · have eq : (f,g) = zcube (-a,-b) := by
      rw [hdec,hi,hs,z0]
      simp only [zsmul,zmul,zcube,Prod.mk.injEq]
      constructor <;> ring
    exact ⟨(-a,-b),j,by rw [← eq, hfg]⟩

end Field

set_option backward.isDefEq.respectTransparency false in
theorem eisenstein_cube {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w)
    (hw : w≠0) (hA37 : (37 : ℤ) ∣ t-v-3*w) :
    ∃ (γ : ℤ × ℤ) (j : Fin 2), (v-3*w,t+v)=zmul (sqrt3pow j) (zcube γ) := by
  let K := CyclotomicField 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec (n := 3) ℚ K
  exact cube_aux hζ hp hh hw hA37

#print axioms eisenstein_cube

end OMA.SemiMagicCubes.WholeSquareMarkedGridDescent
