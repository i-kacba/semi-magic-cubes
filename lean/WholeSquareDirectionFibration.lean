import WholeSquareDirectionSurface
import WholeSquareDirectionCharacters

/-! The row-ratio surface, the reference isogeny and the cubic cover
remembering the common scale. The Euler arithmetic for exceptional
multisections keeps its geometric assumptions explicit. -/
namespace OMA.SemiMagicCubes.WholeSquareDirectionFibration
open WholeSquareSpectralOneDirection WholeSquareDirectionSurface
def shifted (s : ℚ) (v : Triple) : Triple := fun i => s+v i

theorem product_shift (s : ℚ) (v : Triple) :
    prod (shifted s v)=s^3+total v*s^2+pair v*s+prod v := by
  dsimp [prod,total,pair,shifted]; ring

theorem synchronized {β t : Triple} (sum : total β=total t) (dn : delta β t≠0) :
    prod (shifted (shift β t) β)=prod (shifted (shift β t) t) := by
  rw [product_shift,product_shift,sum]
  unfold shift delta at *
  field_simp [dn]
  ring

/-- The projective opposite roots alone give a point on a fixed cubic
u³=Π(s+βj), and a point of the Hesse pencil at the same parameter. -/
theorem opposite_chart {β t x : Triple} {s k : ℚ}
    (sum : total β=total t) (p : prod (shifted s β)=prod (shifted s t))
    (scale : ∀ i,s+t i=k*x i^3) :
    (k*prod x)^3=prod (shifted s β) ∧ k*total (cubes x)=3*s+total β := by
  constructor
  · rw [p]
    dsimp [prod,shifted]
    rw [scale 0,scale 1,scale 2]; ring
  · dsimp [total,cubes] at sum ⊢
    linear_combination -(scale 0)-(scale 1)-(scale 2)-sum

/-- Reverse on the Hesse torus. The product coordinate fixes the common
scale and recovers all three t coordinates, also their product identity. -/
theorem from_hesse {β x : Triple} {u s : ℚ} (xp : prod x≠0)
    (base : u^3=prod (shifted s β)) (hesse : u*total (cubes x)=(3*s+total β)*prod x) :
    let k := u/prod x
    let t : Triple := fun i => k*x i^3-s
    total t=total β ∧ prod (shifted s t)=prod (shifted s β) := by
  dsimp only
  constructor
  · dsimp [total,cubes] at hesse ⊢
    field_simp [xp]
    linear_combination hesse
  · rw [←base]
    let P := prod x
    have H : u/P*P=u := div_mul_cancel₀ _ xp
    calc
      _ = (u/P*P)^3 := by dsimp [shifted,prod,P]; ring
      _ = _ := by rw [H]

theorem hesse_parameter (s : ℚ) (β : Triple) :
    (3*s+total β)^3-27*prod (shifted s β)=
    9*((total β)^2-3*pair β)*s+(total β)^3-27*prod β := by
  rw [product_shift]; ring

theorem nonsingular_positive {a b c : ℚ} (aa : 0<a) (bb : 0<b) (cc : 0<c) (ab : a≠b) :
    3*(a*b*c)<a^3+b^3+c^3 := by
  have sq : 0<(a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ab)
  have plus : 0<a+b+c := by linarith
  have dif : 0<(a-b)^2+(b-c)^2+(c-a)^2 := by nlinarith [sq_nonneg (b-c),sq_nonneg (c-a)]
  nlinarith [mul_pos plus dif]

/-- At a permutation all three t coordinate lines meet. A further
triple of distinct pencils would force three equal branches at the
mean. A triple using a label twice and a different label once is
excluded already by injectivity. -/
theorem triple_labels {β : Triple} (inj : Function.Injective β)
    (nonap : ∀ i,3*β i≠total β) (i j k : I)
    (eq : β i+β j+β k=total β) : i≠j ∧ i≠k ∧ j≠k := by
  have rep (a b : I) (h : β a+β a+β b=total β) : False := by
    by_cases ab : a=b
    · subst b; exact nonap a (by linarith only [h])
    · obtain ⟨c,ac,ha⟩ : ∃ c : I,a≠c ∧ total β=β a+β b+β c := by
        have menu : ∀ u v : I,u≠v →
            (u=0 ∧ v=1) ∨ (u=0 ∧ v=2) ∨ (u=1 ∧ v=0) ∨
            (u=1 ∧ v=2) ∨ (u=2 ∧ v=0) ∨ (u=2 ∧ v=1) := by decide
        rcases menu a b ab with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
        · exact ⟨2,by decide,by dsimp [total]⟩
        · exact ⟨1,by decide,by dsimp [total]; ring⟩
        · exact ⟨2,by decide,by dsimp [total]; ring⟩
        · exact ⟨0,by decide,by dsimp [total]; ring⟩
        · exact ⟨1,by decide,by dsimp [total]; ring⟩
        · exact ⟨0,by decide,by dsimp [total]; ring⟩
      exact ac (inj (by linarith only [h,ha]))
  refine ⟨?_,?_,?_⟩
  · rintro rfl; exact rep _ _ eq
  · rintro rfl; exact rep i j (by linarith only [eq])
  · rintro rfl; exact rep j i (by linarith only [eq])

/-- An eligible genus-one multisection must have a ramified cubic twist.
An unramified cubic lift still has genus one, contradicting the
fixed-twist real-pole or reflected-branch test. -/
theorem ramified_multisection {g r : ℕ} (RH : (2*(g:ℤ)-2)=2*(r:ℤ))
    (pole_or_reflection : g≠1) : 0<r ∧ g=r+1 := by omega

theorem spectral_invariants :
    (81/9*6 : ℕ)=54 ∧ (9:ℤ)*(-1) = -9 ∧
    (3*(-2)+3*2 : ℤ)=0 ∧ (9*(-2)+3*3*2 : ℤ)=0 := by decide

theorem signed_base (s u : ℚ) (β : Triple) (rel : u^3=prod (shifted s β)) :
    (-u)^3=cubic β (-s) := by
  dsimp [prod,shifted,cubic] at *
  linear_combination -rel

theorem reference_isogeny {s h : ℚ} (hn : h≠0) (β a : Triple)
    (rel : ∀ i,a i^3=h*(s+β i)) : (prod a/h)^3=prod (shifted s β) := by
  dsimp [prod,shifted]
  rw [div_pow,mul_pow,mul_pow,rel,rel,rel]
  field_simp [hn]

#print axioms signed_base
#print axioms reference_isogeny
#print axioms product_shift
#print axioms synchronized
#print axioms opposite_chart
#print axioms from_hesse
#print axioms hesse_parameter
#print axioms nonsingular_positive
#print axioms triple_labels
#print axioms ramified_multisection
#print axioms spectral_invariants
end OMA.SemiMagicCubes.WholeSquareDirectionFibration
