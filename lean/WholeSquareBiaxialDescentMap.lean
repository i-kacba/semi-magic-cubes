import Mathlib
import ResearchClaims

/-! Projective gluing of tangent doubles on the six axial cube-difference curves. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialDescent

open ResearchClaims

/-- At the ordered point (upper, lower) on X³−Y³ = D, reflect the
third tangent intersection in the identity (1:1:0). -/
def doubled (lower upper : ℚ) : ℚ × ℚ :=
  (lower*(2*upper^3-lower^3)/(upper^3+lower^3),
   upper*(2*lower^3-upper^3)/(upper^3+lower^3))

theorem tangent_factor (a b t : ℚ) :
    (b+t*a^2)^3-(a+t*b^2)^3-(b^3-a^3) =
      t^2*(a^3-b^3)*(3*a*b+t*(a^3+b^3)) := by ring

/-- Lines through the flex (1:1:0) have direction (1,1); the other
affine point on the chord through (x,y) is (-y,-x). -/
theorem identity_chord (x y t : ℚ) :
    (x+t)^3-(y+t)^3-(x^3-y^3)=3*t*(x-y)*(x+y+t) ∧
      x+(-x-y) = -y ∧ y+(-x-y) = -x := by
  constructor
  · ring
  · constructor <;> ring

theorem reflected_tangent {a b : ℚ} (ha : 0<a) (hb : a<b) :
    let t := -3*a*b/(a^3+b^3)
    doubled a b = (-(a+t*b^2),-(b+t*a^2)) ∧
      (doubled a b).1^3-(doubled a b).2^3 = b^3-a^3 := by
  have bpos := ha.trans hb
  have ds : 0<a^3+b^3 := by positivity
  have ds' : 0<b^3+a^3 := by positivity
  dsimp [doubled]
  constructor
  · apply Prod.ext <;> dsimp <;> field_simp [ds.ne',ds'.ne'] <;> ring
  · field_simp [ds'.ne']
    ring

theorem doubled_positive_iff {a b : ℚ} (ha : 0<a) (hb : a<b) :
    0 < (doubled a b).1 ∧ 0 < (doubled a b).2 ↔ b^3 < 2*a^3 := by
  have bp := ha.trans hb
  have hcube := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) hb
  have ap : 0<a^3 := pow_pos ha 3
  have den : 0<b^3+a^3 := by positivity
  have first : 0 < 2*b^3-a^3 := by linarith
  simp [doubled,div_pos_iff_of_pos_right den,mul_pos_iff_of_pos_left ha,
    mul_pos_iff_of_pos_left bp,first,sub_pos]

/-- Homogeneous incidence, allowing a different scalar on each edge. -/
def Edge (k A B u v : ℚ) : Prop := v*(k*A-B)=u*(k*B-A)

theorem doubled_edge (a b s : ℚ) :
    Edge 2 (a^3) (b^3) (a*(s*(doubled a b).2)) (b*(s*(doubled a b).1)) := by
  unfold Edge doubled
  dsimp
  ring

/-- Eliminating the two possible paths between opposite corners. No
nonvanishing denominator hypothesis occurs in the cross multiplication. -/
theorem rectangle_obstruction {k A B C D u v w z : ℚ}
    (ab : Edge k A B u v) (bd : Edge k B D v z)
    (ac : Edge k A C u w) (cd : Edge k C D w z) :
    u*k*(k^2-1)*(D-A)*(B-C)*(B*C-A*D)=0 := by
  unfold Edge at ab bd ac cd
  have path {A B D u v z : ℚ}
      (e : v*(k*A-B)=u*(k*B-A)) (f : z*(k*B-D)=v*(k*D-B)) :
      z*((k*A-B)*(k*B-D))=u*((k*B-A)*(k*D-B)) := by
    linear_combination (k*A-B)*f+(k*D-B)*e
  have p := path ab bd
  have q := path ac cd
  linear_combination ((k*A-B)*(k*B-D))*q-((k*A-C)*(k*C-D))*p

theorem no_rectangle {k A B C D u v w z : ℚ}
    (hk : k≠0) (hk' : k^2≠1) (hu : u≠0)
    (ab : A<B) (ac : A<C) (bc : B≠C) (add : A+D=B+C)
    (e : Edge k A B u v) (f : Edge k B D v z)
    (e' : Edge k A C u w) (f' : Edge k C D w z) : False := by
  have da : 0<D-A := by linarith
  have prod : B*C-A*D=(B-A)*(C-A) := by linear_combination -A*add
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hk)
    (sub_ne_zero.mpr hk')) da.ne') (sub_ne_zero.mpr bc)) (prod ▸
      mul_ne_zero (sub_ne_zero.mpr ab.ne') (sub_ne_zero.mpr ac.ne')))
  exact rectangle_obstruction e f e' f'

/-- The projective obstruction holds on every rectangle of a sorted root grid. -/
theorem no_doubled_rectangle {g : Grid ℚ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i<k) (jl : j<l) (u v w z : ℚ) (hu : u≠0) :
    ¬ (Edge 2 (g i j^3) (g i l^3) u v ∧ Edge 2 (g i l^3) (g k l^3) v z ∧
       Edge 2 (g i j^3) (g k j^3) u w ∧ Edge 2 (g k j^3) (g k l^3) w z) := by
  rintro ⟨e,f,e',f'⟩
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  apply no_rectangle (by decide : (2:ℚ)≠0) (by norm_num) hu
    (mono (hg.2.2.1 i jl)) (mono (hg.2.2.2.1 j ik)) _ _ e f e' f'
  · intro eq
    exact ik.ne (hg.1 (mono.injective eq)).1
  · linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 i l,hg.2.2.2.2 k j,hg.2.2.2.2 k l]

/-- Candidate images may select any rational scalar independently for each
marked pair. This includes changes of affine twist model along each axis. -/
def ScaledDouble (a b x y : ℚ) : Prop :=
  ∃ s : ℚ, x=s*(doubled a b).2 ∧ y=s*(doubled a b).1

private theorem incidence {a b x y : ℚ} (h : ScaledDouble a b x y) :
    Edge 2 (a^3) (b^3) (a*x) (b*y) := by
  obtain ⟨s,rfl,rfl⟩ := h
  exact doubled_edge a b s

theorem no_scaled_doubles {g : Grid ℚ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i<k) (jl : j<l) (x : Grid ℚ) (hx : x i j ≠ 0) :
    ¬ (ScaledDouble (g i j) (g i l) (x i j) (x i l) ∧
       ScaledDouble (g i l) (g k l) (x i l) (x k l) ∧
       ScaledDouble (g i j) (g k j) (x i j) (x k j) ∧
       ScaledDouble (g k j) (g k l) (x k j) (x k l)) := by
  rintro ⟨ab,bd,ac,cd⟩
  exact no_doubled_rectangle hg ik jl _ _ _ _ (mul_ne_zero (hg.2.1 i j).ne' hx)
    ⟨incidence ab,incidence bd,incidence ac,incidence cd⟩

#print axioms tangent_factor
#print axioms identity_chord
#print axioms reflected_tangent
#print axioms doubled_positive_iff
#print axioms doubled_edge
#print axioms rectangle_obstruction
#print axioms no_rectangle
#print axioms no_doubled_rectangle
#print axioms no_scaled_doubles

end OMA.SemiMagicCubes.WholeSquareBiaxialDescent
