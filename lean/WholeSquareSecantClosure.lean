import WholeSquareCoupledSecantsHeight

/-! Two diagonal rectangles of the coupled step tables determine the
common translation with a strictly positive denominator. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantClosure

open ResearchClaims WholeSquareMixedDistortion

private theorem square_moment_between {a b c d : ℤ} (ha : 0<a)
    (ab : a<b) (ac : a<c) (bd : b<d) (cd : c<d)
    (cube : a^3+d^3=b^3+c^3) :
    let m := b+c-a-d
    let q := b^2+c^2-a^2-d^2
    0 < m ∧ a*m < q ∧ q < d*m := by
  let s := b+c-a
  let m := s-d
  let q := b^2+c^2-a^2-d^2
  have mp : 0 < m := mixed_difference_pos a b c d ha ab ac cube
  have dp : 0<d := (ha.trans ab).trans bd
  have up : 0<d-a := sub_pos.mpr ((ab.trans bd))
  have sm : 0<s-d := mp
  have sp : 0<s := by linarith only [sm,dp]
  have cmp : m < d-a := by dsimp [m,s]; linarith only [bd,cd]
  have scale : 0<3*(s+a) := by positivity
  have eq : m*(s^2+s*d+d^2)=3*(s+a)*((b-a)*(c-a)) := by
    dsimp [s,m]
    linear_combination -cube
  have lo : (q-a*m)*(3*(s+a))=m*((s-d)*(s+2*d)+3*a*(d-a)) := by
    dsimp [s,m,q] at eq ⊢
    linear_combination 2*eq
  have hi : (d*m-q)*(3*(s+a))=m*(3*d*(d-a)-3*a*m-m^2) := by
    dsimp [s,m,q] at eq ⊢
    linear_combination -2*eq
  have hiPos : 0<3*d*(d-a)-3*a*m-m^2 := by
    have a1 := mul_lt_mul_of_pos_left cmp (show 0<3*a by positivity)
    have a2 := pow_lt_pow_left₀ cmp mp.le (by decide : 2≠0)
    nlinarith only [a1,a2,sq_pos_of_pos up]
  have loPos : 0<(s-d)*(s+2*d)+3*a*(d-a) := by positivity
  have L : 0<(q-a*m)*(3*(s+a)) := lo.symm ▸ mul_pos mp loPos
  have R : 0<(d*m-q)*(3*(s+a)) := hi.symm ▸ mul_pos mp hiPos
  exact ⟨mp,sub_pos.mp (pos_of_mul_pos_left L scale.le),
    sub_pos.mp (pos_of_mul_pos_left R scale.le)⟩

def moment (h : Grid ℤ) (k : ℕ) (i j : Fin 2) : ℤ :=
  mixed (fun r s => h r s^k) i j

def offset (g : Grid ℤ) : Grid ℤ := fun i j => g i j-g 0 0

def diagDen (h : Grid ℤ) : ℤ :=
  3*(mixed h 0 0*moment h 2 1 1-mixed h 1 1*moment h 2 0 0)

def diagNum (h : Grid ℤ) : ℤ :=
  mixed h 1 1*moment h 3 0 0-mixed h 0 0*moment h 3 1 1

private theorem mixed_shift (g : Grid ℤ) (i j : Fin 2) :
    mixed (offset g) i j=mixed g i j := by unfold mixed offset; ring

private theorem square_shift (g : Grid ℤ) (i j : Fin 2) :
    moment (offset g) 2 i j=moment g 2 i j-2*g 0 0*mixed g i j := by
  unfold moment mixed offset
  ring

theorem translated_cube_equation (h : Grid ℤ) (a : ℤ) (i j : Fin 2) :
    moment (fun r s => a+h r s) 3 i j =
      3*mixed h i j*a^2+3*moment h 2 i j*a+moment h 3 i j := by
  unfold moment mixed
  ring

theorem reconstruct {g : Grid ℤ} (pos : ∀ i j, 0<g i j)
    (row : ∀ i, StrictMono (g i)) (col : ∀ j, StrictMono (fun i => g i j))
    (nw : moment g 3 0 0=0) (se : moment g 3 1 1=0) :
    0<diagDen (offset g) ∧ diagDen (offset g)*g 0 0=diagNum (offset g) := by
  let h := offset g
  let a := g 0 0
  let E := g 1 1
  have c₀ : a^3+E^3=g 0 1^3+g 1 0^3 := by
    change g 0 1^3+g 1 0^3-g 0 0^3-g 1 1^3=0 at nw
    linarith only [nw]
  have c₁ : E^3+g 2 2^3=g 1 2^3+g 2 1^3 := by
    change g 1 2^3+g 2 1^3-g 1 1^3-g 2 2^3=0 at se
    linarith only [se]
  have b₀ := square_moment_between (pos 0 0) (row 0 (by decide))
    (col 0 (by decide)) (col 1 (by decide)) (row 1 (by decide)) c₀
  have b₁ := square_moment_between (pos 1 1) (row 1 (by decide))
    (col 1 (by decide)) (col 2 (by decide)) (row 2 (by decide)) c₁
  change 0 < mixed g 0 0 ∧ a*mixed g 0 0 < moment g 2 0 0 ∧
      moment g 2 0 0 < E*mixed g 0 0 at b₀
  change 0 < mixed g 1 1 ∧ E*mixed g 1 1 < moment g 2 1 1 ∧
      moment g 2 1 1 < g 2 2*mixed g 1 1 at b₁
  have sign : 0<diagDen h := by
    unfold diagDen h
    rw [mixed_shift,mixed_shift,square_shift,square_shift]
    have L := mul_lt_mul_of_pos_left b₁.2.1 b₀.1
    have R := mul_lt_mul_of_pos_left b₀.2.2 b₁.1
    nlinarith only [L,R]
  have same : (fun r s => a+h r s)=g := by
    funext r s
    dsimp [a,h,offset]
    ring
  have eq₀ := translated_cube_equation h a 0 0
  have eq₁ := translated_cube_equation h a 1 1
  rw [same,nw] at eq₀
  rw [same,se] at eq₁
  refine ⟨sign,?_⟩
  change diagDen h*a=diagNum h
  unfold diagDen diagNum
  linear_combination mixed h 1 1*eq₀ - mixed h 0 0*eq₁

/-- In the recovered translation, cubing still has to close both
off-diagonal rectangles. -/
theorem adjacency_iff_anchor {g : Grid ℤ} :
    (∀ i j, moment g 3 i j=0) ↔
      ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3 := by
  constructor
  · intro step i j
    have c₀ := step 0 0
    have c₁ := step 0 1
    have c₂ := step 1 0
    have c₃ := step 1 1
    change g 0 1^3+g 1 0^3-g 0 0^3-g 1 1^3=0 at c₀
    change g 0 2^3+g 1 1^3-g 0 1^3-g 1 2^3=0 at c₁
    change g 1 1^3+g 2 0^3-g 1 0^3-g 2 1^3=0 at c₂
    change g 1 2^3+g 2 1^3-g 1 1^3-g 2 2^3=0 at c₃
    fin_cases i <;> fin_cases j
    · rfl
    · exact add_comm _ _
    · exact add_comm _ _
    · rfl
    · change g 1 1^3+g 0 0^3=g 1 0^3+g 0 1^3
      linarith only [c₀]
    · change g 1 2^3+g 0 0^3=g 1 0^3+g 0 2^3
      linarith only [c₀,c₁]
    · rfl
    · change g 2 1^3+g 0 0^3=g 2 0^3+g 0 1^3
      linarith only [c₀,c₂]
    · change g 2 2^3+g 0 0^3=g 2 0^3+g 0 2^3
      linarith only [c₀,c₁,c₂,c₃]
  · intro h i j
    unfold moment mixed
    linear_combination h i.castSucc j.succ + h i.succ j.castSucc -
      h i.castSucc j.castSucc - h i.succ j.succ

#print axioms translated_cube_equation
#print axioms reconstruct
#print axioms adjacency_iff_anchor

end OMA.SemiMagicCubes.WholeSquareSecantClosure
