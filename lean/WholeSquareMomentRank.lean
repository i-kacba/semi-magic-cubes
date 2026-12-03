import WholeSquareMixedMinor

/-! Exact cube grids forbid proportional first and second mixed moments
at every field where both cubed axes have three distinct entries. -/
namespace OMA.SemiMagicCubes.WholeSquareMomentRank

open ResearchClaims WholeSquareMixedMinor

def Additive {F : Type} [Add F] (g : Grid F) : Prop :=
  ∀ i j, g i j + g 0 0 = g i 0 + g 0 j

def moment {F : Type} [CommRing F] (g : Grid F) (e : ℕ) (i j : Fin 2) : F :=
  m (fun r s => g r s^e) i j

private theorem additive_of_mixed {F : Type} [CommRing F] {f : Grid F}
    (h : ∀ i j, m f i j=0) : Additive f := by
  have e₀ : f 0 1+f 1 0-f 0 0-f 1 1=0 := h 0 0
  have e₁ : f 0 2+f 1 1-f 0 1-f 1 2=0 := h 0 1
  have e₂ : f 1 1+f 2 0-f 1 0-f 2 1=0 := h 1 0
  have e₃ : f 1 2+f 2 1-f 1 1-f 2 2=0 := h 1 1
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact add_comm _ _
  · exact add_comm _ _
  · rfl
  · change f 1 1+f 0 0=f 1 0+f 0 1
    linear_combination -e₀
  · change f 1 2+f 0 0=f 1 0+f 0 2
    linear_combination -e₀-e₁
  · rfl
  · change f 2 1+f 0 0=f 2 0+f 0 1
    linear_combination -e₀-e₂
  · change f 2 2+f 0 0=f 2 0+f 0 2
    linear_combination -e₀-e₁-e₂-e₃

private theorem shifted {F : Type} [CommRing F] {g : Grid F} (h : Additive g) (i j : Fin 3) :
    g i j = g 0 0+(g i 0-g 0 0)+(g 0 j-g 0 0) := by
  linear_combination h i j

private theorem not_linear_and_cube {F : Type} [Field F] (three : (3:F)≠0) {g : Grid F}
    (rows : Function.Injective (fun i => g i 0^3)) (cols : Function.Injective (fun j => g 0 j^3))
    (a : Additive g) (v : Additive fun i j => g i j^3) : False := by
  let x := g 1 0-g 0 0
  let X := g 2 0-g 0 0
  let y := g 0 1-g 0 0
  have r : Function.Injective (fun i => g i 0) := fun _ _ e => rows (congrArg (·^3) e)
  have c : Function.Injective (fun j => g 0 j) := fun _ _ e => cols (congrArg (·^3) e)
  have hx : x≠0 := sub_ne_zero.mpr (fun e => (by decide : (1:Fin 3)≠0) (r e))
  have hX : X≠0 := sub_ne_zero.mpr (fun e => (by decide : (2:Fin 3)≠0) (r e))
  have hy : y≠0 := sub_ne_zero.mpr (fun e => (by decide : (1:Fin 3)≠0) (c e))
  have e₁ : 3*x*y*(2*g 0 0+x+y)=0 := by
    have h := v 1 1
    change g 1 1^3+g 0 0^3=g 1 0^3+g 0 1^3 at h
    rw [shifted a 1 1] at h
    unfold x y
    linear_combination h
  have e₂ : 3*X*y*(2*g 0 0+X+y)=0 := by
    have h := v 2 1
    change g 2 1^3+g 0 0^3=g 2 0^3+g 0 1^3 at h
    rw [shifted a 2 1] at h
    unfold X y
    linear_combination h
  have z₁ := (mul_eq_zero.mp e₁).resolve_left (mul_ne_zero (mul_ne_zero three hx) hy)
  have z₂ := (mul_eq_zero.mp e₂).resolve_left (mul_ne_zero (mul_ne_zero three hX) hy)
  have eq : X=x := by linear_combination z₂-z₁
  apply (by decide : (2:Fin 3)≠1)
  apply r
  dsimp [X,x] at eq
  linear_combination eq

private def edge {F : Type} [CommRing F] (l u a b c d : F) : F :=
  2*c*d-3*l*(a*d+c*b)-3*a*b*(2*u+a+b)

private theorem row_difference {F : Type} [CommRing F] (l u a A b c C d : F) :
    a*edge l u A b C d-A*edge l u a b c d =
      (2*d-3*l*b)*(a*C-A*c)-3*a*A*b*(A-a) := by
  unfold edge
  ring

private theorem side_obstruction {F : Type} [Field F] (three : (3:F)≠0)
    {l u a A b c C d : F} (c₀ : c≠0) (C₀ : C≠0) (diff : C-c≠0) (b₀ : b≠0)
    (some : a≠0 ∨ A≠0) (det : a*C-A*c=0)
    (q₁ : edge l u a b c d=0) (q₂ : edge l u A b C d=0) : False := by
  have a₀ : a≠0 := by
    intro e
    have z : A*c=0 := by rw [e,zero_mul,zero_sub,neg_eq_zero] at det; exact det
    exact some.elim (fun h => h e) (fun h => h ((mul_eq_zero.mp z).resolve_right c₀))
  have A₀ : A≠0 := by
    intro e
    rw [e,zero_mul,sub_zero] at det
    exact (mul_ne_zero a₀ C₀) det
  have neq : A-a≠0 := by
    intro e
    have h : a*(C-c)=0 := by rw [sub_eq_zero.mp e] at det; rwa [mul_sub]
    exact (mul_ne_zero a₀ diff) h
  have e := row_difference l u a A b c C d
  simp only [q₁,q₂,det,mul_zero,sub_zero,zero_sub] at e
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero three a₀) A₀) b₀) neq)
    (neg_eq_zero.mp e.symm)

private theorem projected_obstruction {F : Type} [Field F] (two : (2:F)≠0) (three : (3:F)≠0)
    {l u a A b B c C d D : F}
    (c₀ : c≠0) (C₀ : C≠0) (cd : C-c≠0) (d₀ : d≠0) (D₀ : D≠0) (dd : D-d≠0)
    (sa : a≠0 ∨ A≠0) (sb : b≠0 ∨ B≠0)
    (e₁ : edge l u a b c d=0) (e₂ : edge l u a B c D=0)
    (e₃ : edge l u A b C d=0) (e₄ : edge l u A B C D=0) : False := by
  have r₁ := row_difference l u a A b c C d
  have r₂ := row_difference l u a A B c C D
  rw [e₁,e₃] at r₁
  rw [e₂,e₄] at r₂
  have e : 2*(a*C-A*c)*(b*D-B*d)=0 := by linear_combination B*r₁-b*r₂
  rcases mul_eq_zero.mp e with h | h
  · have h := (mul_eq_zero.mp h).resolve_left two
    rcases sb with sb | sb
    · exact side_obstruction three c₀ C₀ cd sb sa h e₁ e₃
    · exact side_obstruction three c₀ C₀ cd sb sa h e₂ e₄
  · have symmetry (a b c d : F) : edge l u a b c d=edge l u b a d c := by unfold edge; ring
    rw [symmetry a b c d] at e₁
    rw [symmetry a B c D] at e₂
    rw [symmetry A b C d] at e₃
    rw [symmetry A B C D] at e₄
    rcases sa with sa | sa
    · exact side_obstruction three d₀ D₀ dd sa sb h e₁ e₂
    · exact side_obstruction three d₀ D₀ dd sa sb h e₃ e₄

private theorem quadratic_axes {F : Type} [Field F] {x : Fin 3 → F}
    (inj : Function.Injective (fun i => x i^3)) (l : F) :
    let f := fun i => x i^2-l*x i
    f 1-f 0≠0 ∨ f 2-f 0≠0 := by
  let f := fun i => x i^2-l*x i
  change f 1-f 0≠0 ∨ f 2-f 0≠0
  by_contra! h
  have good (i : Fin 3) (i₀ : i≠0) (e : f i-f 0=0) : x i+x 0-l=0 := by
    have e' : (x i-x 0)*(x i+x 0-l)=0 := by dsimp [f] at e; linear_combination e
    exact (mul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr (fun e => i₀ (inj (congrArg (·^3) e))))
  have a := good 1 (by decide) h.1
  have b := good 2 (by decide) h.2
  have e : x 1=x 2 := by linear_combination a-b
  exact (by decide : (1:Fin 3)≠2) (inj (congrArg (·^3) e))

/-- For the quadratic-linear projection `u=x²-l*x` the cube-ordinate
plane cubic cannot carry a joint additive grid with both cube axes injective. -/
theorem no_quadratic_projection {F : Type} [Field F] (two : (2:F)≠0) (three : (3:F)≠0)
    {g : Grid F} (rows : Function.Injective (fun i => g i 0^3))
    (cols : Function.Injective (fun j => g 0 j^3)) (v : Additive fun i j => g i j^3)
    (l : F) (a : Additive fun i j => g i j^2-l*g i j) : False := by
  let U : Grid F := fun i j => g i j^2-l*g i j
  let V : Grid F := fun i j => g i j^3
  let x (i : Fin 3) := U i 0-U 0 0
  let y (j : Fin 3) := U 0 j-U 0 0
  let c (i : Fin 3) := V i 0-V 0 0
  let d (j : Fin 3) := V 0 j-V 0 0
  have rel (i j : Fin 3) : V i j^2-(3*l*U i j+l^3)*V i j-(U i j)^3=0 := by
    dsimp [U,V]
    ring
  have proj (i j : Fin 3) : edge l (U 0 0) (x i) (y j) (c i) (d j)=0 := by
    have e := rel i j
    rw [shifted (g := U) a i j, shifted (g := V) v i j] at e
    unfold edge x y c d
    linear_combination e-rel i 0-rel 0 j+rel 0 0
  have cn (i : Fin 3) (h : i≠0) : c i≠0 := sub_ne_zero.mpr (fun e => h (rows e))
  have dn (j : Fin 3) (h : j≠0) : d j≠0 := sub_ne_zero.mpr (fun e => h (cols e))
  have cd : c 2-c 1≠0 := sub_ne_zero.mpr fun e => by
    change g 2 0^3 - g 0 0^3 = g 1 0^3 - g 0 0^3 at e
    exact (by decide : (2:Fin 3)≠1) (rows (by linear_combination e))
  have dd : d 2-d 1≠0 := sub_ne_zero.mpr fun e => by
    change g 0 2^3 - g 0 0^3 = g 0 1^3 - g 0 0^3 at e
    exact (by decide : (2:Fin 3)≠1) (cols (by linear_combination e))
  exact projected_obstruction two three (cn 1 (by decide)) (cn 2 (by decide)) cd
    (dn 1 (by decide)) (dn 2 (by decide)) dd (quadratic_axes rows l) (quadratic_axes cols l)
    (proj 1 1) (proj 1 2) (proj 2 1) (proj 2 2)

/-- Over any field of characteristic different from two and three, a
noncolliding pair of cube axes gives a nonzero moment minor. -/
theorem rank_two {F : Type} [Field F] (two : (2:F)≠0) (three : (3:F)≠0)
    {g : Grid F} (rows : Function.Injective (fun i => g i 0^3))
    (cols : Function.Injective (fun j => g 0 j^3)) (v : Additive fun i j => g i j^3) :
    ∃ i j k l, moment g 1 i j*moment g 2 k l-moment g 1 k l*moment g 2 i j≠0 := by
  by_contra! h
  by_cases lin : ∀ i j, m g i j=0
  · exact not_linear_and_cube three rows cols (additive_of_mixed lin) v
  · push Not at lin
    obtain ⟨i,j,ne⟩ := lin
    let l := moment g 2 i j/m g i j
    have pro (k t : Fin 2) : moment g 2 k t-l*m g k t=0 := by
      have e := h i j k t
      dsimp [l]
      field_simp [ne]
      simp only [moment, pow_one] at e ⊢
      linear_combination e
    apply no_quadratic_projection two three rows cols v l
    apply additive_of_mixed
    intro k t
    have z := pro k t
    unfold moment m at z
    unfold m
    linear_combination z

#print axioms no_quadratic_projection
#print axioms rank_two

end OMA.SemiMagicCubes.WholeSquareMomentRank
