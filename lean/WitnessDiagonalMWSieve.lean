import WitnessFixedDiagonalGapRatioCertified

/-! Two polynomial representatives of the ninth value modulo rational cubes. -/

namespace OMA.WitnessDiagonalMWSieve

open OMA.WitnessFixedDiagonalGapRatio

def affineValue {R : Type*} [CommRing R] (h u v : R) : R :=
  let w := u+1
  let k := w^3-u^3
  54*w^3*u^6+18*h^2*w*(2*w^3+u^3)^2*u^2-(v*u-k)^3

def infinityValue {R : Type*} [CommRing R] (h x y : R) : R :=
  let μ := 1+x
  let k := μ^3-1
  54*μ^3+18*h^2*μ*(2*μ^3+1)^2-(y-k)^3

theorem infinity_specialization {R : Type*} [CommRing R] (h : R) :
    infinityValue h 0 0=54*(1+3*h^2) := by
  unfold infinityValue
  ring

theorem affine_infinity (h u v : ℚ) (hu : u≠0) :
    affineValue h u v=u^9*infinityValue h (1/u) (v/u^2) := by
  unfold affineValue infinityValue
  dsimp
  field_simp [hu]
  ring

theorem scaled_representative {h e : ℚ} {p : Point}
    (hp : OnCurve h p) (hu : p.1≠0) (hc : c h p.1≠0) (he : e^2=1)
    (hs : (decode h p).t=e*(p.2/(3*c h p.1*p.1))) :
    let g := decode h p
    g.t^3*infinityValue h (1/p.1) (e*p.2/p.1^2)=g.scaled := by
  intro g
  have hμ : g.μ=1+1/p.1 := rfl
  have hb : g.b=h*g.t := rfl
  have ht : g.t=e*(p.2/(3*c h p.1*p.1)) := hs
  have hk : g.t*(e*p.2/p.1^2)=g.k := by
    rw [ht]
    have eq : e*(p.2/(3*c h p.1*p.1))*(e*p.2/p.1^2)=
        e^2*p.2^2/(3*c h p.1*p.1^3) := by
      field_simp [hu,hc]
      ring
    rw [eq,he,one_mul,show p.2^2=cubic h p.1 from hp]
    unfold Lift.k cubic
    rw [hμ]
    field_simp [hu,hc]
    ring
  have hlin : g.t*(e*p.2/p.1^2-g.k)=g.k*(1-g.t) := by linear_combination hk
  have hcube := congrArg (fun v : ℚ => v^3) hlin
  unfold infinityValue
  rw [←hμ]
  change g.t^3*(54*g.μ^3+18*h^2*g.μ*(2*g.μ^3+1)^2-(e*p.2/p.1^2-g.k)^3)=g.scaled
  unfold Lift.scaled
  rw [hb]
  linear_combination -hcube

theorem cube_necessary {h e : ℚ} {p : Point}
    (hp : OnCurve h p) (hu : p.1≠0) (hc : c h p.1≠0) (he : e^2=1)
    (hs : (decode h p).t=e*(p.2/(3*c h p.1*p.1)))
    (ht : (decode h p).t≠0) (hk : (decode h p).k≠0)
    {z : ℚ} (hz : z^3=(decode h p).ninth) :
    (∃ w : ℚ, infinityValue h (1/p.1) (e*p.2/p.1^2)=w^3) ∧
      ∃ w : ℚ, affineValue h p.1 (e*p.2)=w^3 := by
  let g := decode h p
  let w := (z*(2*g.k))/g.t
  have heq : infinityValue h (1/p.1) (e*p.2/p.1^2)=w^3 := by
    apply (mul_left_cancel₀ (pow_ne_zero 3 ht))
    rw [scaled_representative hp hu hc he hs]
    dsimp [w]
    rw [div_pow,mul_comm (g.t^3),div_mul_cancel₀ _ (pow_ne_zero 3 ht)]
    exact (cube_scales hk hz).symm
  refine ⟨⟨w,heq⟩,p.1^3*w,?_⟩
  rw [affine_infinity h p.1 _ hu,heq,mul_pow]
  ring

end OMA.WitnessDiagonalMWSieve

#print axioms OMA.WitnessDiagonalMWSieve.infinity_specialization
#print axioms OMA.WitnessDiagonalMWSieve.affine_infinity
#print axioms OMA.WitnessDiagonalMWSieve.scaled_representative
#print axioms OMA.WitnessDiagonalMWSieve.cube_necessary
