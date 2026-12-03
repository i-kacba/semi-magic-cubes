import WholeSquareParityJointDescent

/-! The second marked ordinate on a tie, and a collision where the
nontrivial twist valuations are absent from all native identity denominators. -/
namespace OMA.SemiMagicCubes.WholeSquareParityDenominatorSupport

section Field

variable {F : Type*} [Field F]

def mark (A B C S : F) := (C-A)*(B-S)/((S-A)*(B-C))

theorem mark_sub_one {A B C S : F} (h : B-C ≠ 0) (ht : S-A ≠ 0) :
    mark A B C S-1=(B-A)*(C-S)/((S-A)*(B-C)) := by
  unfold mark
  field_simp [h,ht]
  ring

theorem mark_ordinate {A B C S : F} (h : B-C ≠ 0) (ht : S-A ≠ 0) :
    (1+(2*(B-A)*(C-A)/(S-A)-(B-A)-(C-A))/(B-C))/2 =
      mark A B C S ∨ (2:F)=0 := by
  by_cases hn : (2:F)=0
  · exact Or.inr hn
  · left
    unfold mark
    field_simp [h,ht,hn]
    ring

/-- This uses only the profile chart. The four axial cube conditions
restrict the lift of the same profile further. -/
theorem tied_mark_evaluations {t z u : F} (ht : t≠0) (hz : z≠0) (hu : u≠0)
    (h₁ : 1-z≠0) (h₂ : 1+z≠0) :
    let A := 1+u*z
    let B := 1-t*u*z
    let C := 1-t*u
    let f := mark A B C 1
    let g := mark A B C (A+B+C-2)
    f*(z-1)=t+z ∧ g*t^2*(z^2-1)=z^2-t^2 := by
  dsimp only [mark]
  have hBC : (1-t*u*z)-(1-t*u)=t*u*(1-z) := by ring
  have hA : 1-(1+u*z) = -u*z := by ring
  have hS : (1+u*z)+(1-t*u*z)+(1-t*u)-2-(1+u*z) = -t*u*(1+z) := by ring
  rw [hBC,hA,hS]
  constructor <;> field_simp [ht,hz,hu,h₁,h₂] <;> ring

theorem companion_equation {t z f g : F} (hz : z≠1)
    (hf : f*(z-1)=t+z) (hg : g*t^2*(z^2-1)=z^2-t^2) :
    g*t^2*(t+2*f-1)=f*(2*t+(1-t)*f) := by
  have h₁ : t+2*f-1=(f-1)*(z+1) := by linear_combination -hf
  have h₂ : 2*t+(1-t)*f=(f-1)*(z-t) := by linear_combination -hf
  rw [h₁,h₂]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
  linear_combination (f-1)*hg-(f-1)*(z-t)*hf

def companionNum (a b f : F) := f*b^2*((2-f)*a+f*b)
def companionDen (a b f : F) := a^2*(a+(2*f-1)*b)

theorem homogeneous_companion {a b f g : F} (hb : b≠0)
    (h : g*(a/b)^2*((a/b)+2*f-1)=f*(2*(a/b)+(1-a/b)*f)) :
    g*companionDen a b f=companionNum a b f := by
  unfold companionDen companionNum
  field_simp [hb] at h
  linear_combination h

/-- Over the residue field the possible specializations of the
singleton mark, in homogeneous ordinate coordinates. -/
theorem companion_at_branches {a b f : F} (hf : f≠0) (h₂ : (2:F)≠0)
    (hab : a≠0 ∨ b≠0) :
    (a=0 → companionDen a b f=0 ∧ companionNum a b f≠0) ∧
    (b=0 → companionDen a b f≠0 ∧ companionNum a b f=0) ∧
    (a=b → companionDen a b f≠0 ∧ companionNum a b f=companionDen a b f) := by
  refine ⟨?_,?_,?_⟩
  · intro ha
    subst a
    have hb : b≠0 := hab.resolve_left (by simp)
    simpa [companionNum,companionDen] using
      (mul_ne_zero (mul_ne_zero hf (pow_ne_zero 2 hb)) (mul_ne_zero hf hb))
  · intro hb
    subst b
    have ha : a≠0 := hab.resolve_right (by simp)
    simpa [companionNum,companionDen] using (mul_ne_zero (pow_ne_zero 2 ha) ha)
  · intro h
    subst a
    have hb : b≠0 := by simpa using hab
    have d : companionDen b b f = 2*f*b^3 := by unfold companionDen; ring
    have n : companionNum b b f = 2*f*b^3 := by unfold companionNum; ring
    rw [d,n]
    exact ⟨mul_ne_zero (mul_ne_zero h₂ hf) (pow_ne_zero 3 hb),rfl⟩

theorem ordinate_cube {X Y K : F} (h₂ : (2:F)≠0) (hK : K≠0) (h : Y^2=X^3+K^2) :
    let f := (1+Y/K)/2
    X^3=4*K^2*f*(f-1) := by
  dsimp only
  field_simp [h₂,hK]
  linear_combination -4*h

/-- The good residue twist itself is a cube at a harmonic ordinate. -/
theorem cube_from_harmonic {X K f : F} (h₂ : (2:F)≠0) (hn : K≠0)
    (e : X^3=4*K^2*f*(f-1)) (h : f= -1 ∨ f=1/2 ∨ f=2) :
    ∃ r : F, K=r^3 := by
  have hv : ∃ t : F, t≠0 ∧ 4*f*(f-1)=t^3 := by
    rcases h with rfl|rfl|rfl
    · exact ⟨2,h₂,by ring⟩
    · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
      field_simp [h₂]
      ring
    · exact ⟨2,h₂,by ring⟩
  obtain ⟨t,ht,he⟩ := hv
  have ec : X^3=K^2*t^3 := by linear_combination e+K^2*he
  have hx : X≠0 := by
    intro hx
    rw [hx,zero_pow (by decide : 3≠0)] at ec
    exact (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 3 ht)) ec.symm
  refine ⟨K*t/X,?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 3 hx)).mpr
  rw [ec]
  ring

/-- Numerator of the abscissa-to-ordinate ratio in the smooth cuspidal
chart, written using only cross-parity differences. -/
theorem tangent_cross (A B C S : F) :
    2*(B-A)*(C-A)-((B-A)+(C-A))*(S-A) =
      (B-A)*(C-S)+(C-A)*(B-S) := by ring

theorem tangent_cube {A B S J u : F} (bn : B-S≠0) (hu : u^3=S)
    (h : (S-A)*(S-B)^2=J*S) :
    J*(u/(B-S))^3=(S-A)/(B-S) := by
  have e : J*S=(S-A)*(B-S)^2 := by linear_combination -h
  rw [div_pow,hu,←mul_div_assoc,e]
  apply (div_eq_div_iff (pow_ne_zero 3 bn) bn).mpr
  ring

theorem tangent_cube_injective {A B S T : F} (ab : B≠A) (sn : B-S≠0) (tn : B-T≠0)
    (h : (S-A)/(B-S)=(T-A)/(B-T)) : S=T := by
  have cross := (div_eq_div_iff sn tn).mp h
  have e : (B-A)*(S-T)=0 := by linear_combination cross
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ab))

end Field

section Valuation

variable {p : ℕ} [Fact p.Prime]

theorem ordinate_valuation {X K f : ℚ} (h₄ : padicValRat p (4:ℚ)=0)
    (hk : K≠0) (hf : f≠0) (hf₁ : f-1≠0)
    (e : X^3=4*K^2*f*(f-1)) :
    3*padicValRat p X=2*padicValRat p K+padicValRat p f+padicValRat p (f-1) := by
  have K₂ := pow_ne_zero 2 hk
  have q := congrArg (padicValRat p) e
  rw [padicValRat.pow,padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) K₂) hf) hf₁,
    padicValRat.mul (mul_ne_zero (by norm_num) K₂) hf,
    padicValRat.mul (by norm_num) K₂,padicValRat.pow,h₄,zero_add] at q
  exact q

theorem harmonic_unit_twist {X K f : ℚ} (h₄ : padicValRat p (4:ℚ)=0)
    (hk : K≠0) (hf : f≠0) (hf₁ : f-1≠0)
    (e : X^3=4*K^2*f*(f-1))
    (v : padicValRat p f=0) (v₁ : padicValRat p (f-1)=0) :
    padicValRat p K % 3=0 := by
  have h := ordinate_valuation h₄ hk hf hf₁ e
  omega

theorem pole_valuation {X K f : ℚ} (h₄ : padicValRat p (4:ℚ)=0)
    (hk : K≠0) (hf : f≠0) (hf₁ : f-1≠0)
    (e : X^3=4*K^2*f*(f-1)) (v : padicValRat p f<0) :
    3*padicValRat p X=2*(padicValRat p K+padicValRat p f) := by
  have h : padicValRat p (f-1)=padicValRat p f := by
    rw [sub_eq_add_neg]
    apply padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) hf (by norm_num)
    simpa using v
  have j := ordinate_valuation h₄ hk hf hf₁ e
  omega

/-- A nonzero twist digit requires three additional units of branch depth
before the abscissa in its minimal model has a denominator. -/
theorem native_threshold {k d v : ℤ} (hk : 0<k) (hk₂ : k≤2) (hd : 0<d)
    (hv : 3*v=2*(k-d)) :
    k≤d ∧ (d-k)%3=0 ∧ (-v)/2=(d-k)/3 ∧ (v<0 ↔ k+3≤d) := by omega

/-- At a prime avoiding the axial product and the product of the
scores, every cross-parity difference is a unit. -/
theorem cross_units {A B C S J : ℚ} (hj : J≠0) (hs : S≠0)
    (h : (S-A)*(S-B)*(S-C)=J*S) (vJ : padicValRat p J=0) (vS : padicValRat p S=0)
    (va : 0≤padicValRat p (S-A)) (vb : 0≤padicValRat p (S-B))
    (vc : 0≤padicValRat p (S-C)) :
    padicValRat p (S-A)=0 ∧ padicValRat p (S-B)=0 ∧ padicValRat p (S-C)=0 := by
  have nz : (S-A)*(S-B)*(S-C)≠0 := by
    rw [h]
    exact mul_ne_zero hj hs
  have nab := (mul_ne_zero_iff.mp nz).1
  have nA := (mul_ne_zero_iff.mp nab).1
  have nB := (mul_ne_zero_iff.mp nab).2
  have nC := (mul_ne_zero_iff.mp nz).2
  have e := congrArg (padicValRat p) h
  rw [padicValRat.mul nab nC,padicValRat.mul nA nB,padicValRat.mul hj hs,vJ,vS] at e
  omega

theorem mark_depth_from_cross_units {A B C S : ℚ}
    (ha : S-A≠0) (hb : B-S≠0) (hc : C-S≠0) (hBC : B-C≠0)
    (hCA : C-A≠0) (hBA : B-A≠0)
    (va : padicValRat p (S-A)=0) (vb : padicValRat p (B-S)=0)
    (vc : padicValRat p (C-S)=0) :
    padicValRat p (mark A B C S)=padicValRat p (C-A)-padicValRat p (B-C) ∧
      padicValRat p (mark A B C S-1)=padicValRat p (B-A)-padicValRat p (B-C) := by
  constructor
  · unfold mark
    rw [padicValRat.div (mul_ne_zero hCA hb) (mul_ne_zero ha hBC),
      padicValRat.mul hCA hb,padicValRat.mul ha hBC,va,vb,add_zero,zero_add]
  · rw [mark_sub_one hBC ha,padicValRat.div (mul_ne_zero hBA hc) (mul_ne_zero ha hBC),
      padicValRat.mul hBA hc,padicValRat.mul ha hBC,va,vc,add_zero,zero_add]

end Valuation

section Collision

variable {R : Type*} [CommRing R]

def cubeValue (s : R) (i j : Fin 3) : R :=
  s + (![15,35,105] : Fin 3 → R) i + (![0,21,105] : Fin 3 → R) j

def score (s : R) (i j k : Fin 3) := cubeValue s 0 i * cubeValue s 1 j * cubeValue s 2 k

def evenScores (s : R) : R×R×R := (score s 0 1 2,score s 1 2 0,score s 2 0 1)
def oddScores (s : R) : R×R×R := (score s 0 2 1,score s 1 0 2,score s 2 1 0)

private theorem last_entry (a b c : R) : (![a,b,c] : Fin 3 → R) 2=c := rfl

theorem collision_residues :
    evenScores (0:R)=(176400,529200,529200) ∧
      oddScores (0:R)=(264600,264600,705600) := by
  norm_num [evenScores,oddScores,score,cubeValue,last_entry]

theorem collision_slopes (s : R) :
    (evenScores s).2.2-(evenScores s).2.1=210*s ∧
      (oddScores s).1-(oddScores s).2.1=5460*s := by
  constructor <;> norm_num [evenScores,oddScores,score,cubeValue,last_entry] <;> ring

end Collision

#print axioms mark_ordinate
#print axioms mark_sub_one
#print axioms tied_mark_evaluations
#print axioms companion_equation
#print axioms homogeneous_companion
#print axioms companion_at_branches
#print axioms ordinate_cube
#print axioms cube_from_harmonic
#print axioms tangent_cross
#print axioms tangent_cube
#print axioms tangent_cube_injective
#print axioms ordinate_valuation
#print axioms harmonic_unit_twist
#print axioms pole_valuation
#print axioms native_threshold
#print axioms cross_units
#print axioms mark_depth_from_cross_units
#print axioms collision_residues
#print axioms collision_slopes

end OMA.SemiMagicCubes.WholeSquareParityDenominatorSupport
