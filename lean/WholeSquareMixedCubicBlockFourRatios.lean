import WholeSquareMixedCubicBlock

/-! Four consecutive complementary rectangles after anchoring at the
isolated cell. The determinant is a signed relation of ordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicBlockFourRatios

open ResearchClaims WholeSquareMixedCubicBlockRatios
open WholeSquarePairedRectangleMenus

abbrev Four := Fin 2 × Fin 2
abbrev Values := Four → ℚ

private def axis (i : I) (a : Fin 2) : Perm :=
  ![![1,Equiv.swap 1 2],
    ![Equiv.swap 0 1,Equiv.swap 0 1 * Equiv.swap 1 2],
    ![Equiv.swap 1 2 * Equiv.swap 0 1,Equiv.swap 0 2]] i a

private theorem axis_zero : ∀ i a, axis i a 0=i := by decide
private theorem rows_inj : ∀ i, Function.Injective (fun a => axis i a 1) := by decide

def card (i j : I) (p : Four) : Cell := (axis i p.1 2,axis j p.2 2)

theorem card_inj : ∀ i j, Function.Injective (card i j) := by decide

theorem card_complement : ∀ i j (p : Cell), p.1≠i → p.2≠j → ∃ k, card i j k=p := by
  decide

def anchored (g : Grid ℤ) (i j : I) (p : Four) : ℚ :=
  crossRatio g (axis i p.1) (axis j p.2) 1

def defect (x : Values) (p : Four) : ℚ := 1-(x p)^3

def determinant (x : Values) : Prop := x (0,0)*x (1,1)=x (0,1)*x (1,0)

def sign (p : Four) : ℤ := if p.1=p.2 then 1 else -1

private theorem opposite_sign : ∀ p q : Four, sign q= -sign p →
    (p.1=q.1 ∧ p.2≠q.2) ∨ (p.1≠q.1 ∧ p.2=q.2) := by decide

theorem ratio_orientation {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) (p : Four) :
    anchored g i j p=ratio g (card i j p) ∨ (anchored g i j p)⁻¹=ratio g (card i j p) := by
  let r := ratio g (card i j p)
  have h : rectangleIn {r} g (card i j p).1 (card i j p).2 :=
    ratio_hit hg (by rfl : ratio g (card i j p) ∈ ({r} : Set ℚ))
  obtain ⟨s,hs,eq⟩ := rectangle_in_all h (axis i p.1) (axis j p.2) rfl rfl
  have eqr : s=r := hs.1
  rcases eq with h|h
  · exact Or.inl (h.trans eqr)
  · exact Or.inr (h.trans eqr)

private def root (g : Grid ℤ) (i j : I) : ℚ := g i j

private theorem root_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    0<root g i j := by unfold root; exact_mod_cast hg.2.1 i j

private theorem root_ne {g : Grid ℤ} (hg : SortedRootGrid g) {i j k l : I}
    (ne : (i,j)≠(k,l)) : root g i j≠root g k l := by
  intro e
  have x : g i j=g k l := by exact_mod_cast (show (g i j:ℚ)=g k l from e)
  have eq := hg.1 x
  exact ne (Prod.ext eq.1 eq.2)

private def rowFactor (g : Grid ℤ) (i j : I) (a : Fin 2) : ℚ :=
  1-(root g i j/root g (axis i a 1) j)^3

private def colFactor (g : Grid ℤ) (i j : I) (a : Fin 2) : ℚ :=
  1-(root g i j/root g i (axis j a 1))^3

private theorem anchored_split {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) (p : Four) :
    defect (anchored g i j) p = rowFactor g i j p.1*colFactor g i j p.2 := by
  let u := axis i p.1 1
  let v := axis j p.2 1
  let a := root g i j
  let b := root g u j
  let c := root g i v
  let d := root g u v
  have e : d^3+a^3=c^3+b^3 := by
    dsimp [a,b,c,d,root]
    exact_mod_cast AxialSearch.rectangle hg u i v j
  have eq : 1-(a*d/(b*c))^3=(1-(a/b)^3)*(1-(a/c)^3) := by
    simp only [div_pow,mul_pow]
    field_simp [(root_pos hg u j).ne',(root_pos hg i v).ne',show b≠0 from (root_pos hg u j).ne',
      show c≠0 from (root_pos hg i v).ne']
    linear_combination -a^3*e
  simpa only [defect,anchored,crossRatio,axis_zero,rowFactor,colFactor,a,b,c,d,root,mul_comm] using eq

private theorem factor_inj {a b c : ℚ} (an : a≠0) (bn : b≠0) (cn : c≠0)
    (e : 1-(a/b)^3=1-(a/c)^3) : b=c := by
  have cube : (a/b)^3=(a/c)^3 := by linarith
  have h := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective cube
  exact (mul_left_cancel₀ an ((div_eq_div_iff bn cn).mp h)).symm

private theorem factor_ne_zero {a b : ℚ} (an : a≠0) (bn : b≠0) (ab : a≠b) :
    1-(a/b)^3≠0 := by
  intro e
  apply ab
  apply (factor_inj an an bn)
  rw [div_self an,e]
  norm_num

private theorem other_ne (i : I) (a : Fin 2) : i ≠ axis i a 1 := by
  intro e
  exact (by decide : (0:Fin 3)≠1) ((axis i a).injective ((axis_zero i a).trans e))

theorem anchored_rank_one {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    determinant (defect (anchored g i j)) := by
  unfold determinant
  simp only [anchored_split hg]
  ring

/-- Opposite terms of the rank-one determinant always share a row or
column, and their anchored defects are unequal. -/
theorem anchored_opposite_ne {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I)
    {p q : Four} (hs : sign q= -sign p) :
    defect (anchored g i j) p ≠ defect (anchored g i j) q := by
  rw [anchored_split hg,anchored_split hg]
  have base := (root_pos hg i j).ne'
  have row_ne (v : Fin 2) : rowFactor g i j v≠0 := by
    apply factor_ne_zero base (root_pos hg (axis i v 1) j).ne'
    exact root_ne hg (fun e => other_ne i v (congrArg Prod.fst e))
  have col_ne (v : Fin 2) : colFactor g i j v≠0 := by
    apply factor_ne_zero base (root_pos hg i (axis j v 1)).ne'
    exact root_ne hg (fun e => other_ne j v (congrArg Prod.snd e))
  rcases opposite_sign p q hs with ⟨a,b⟩|⟨a,b⟩
  · rw [←a]
    intro eq
    have same := factor_inj base (root_pos hg i (axis j p.2 1)).ne'
      (root_pos hg i (axis j q.2 1)).ne' (mul_left_cancel₀ (row_ne p.1) eq)
    apply b
    apply rows_inj j
    by_contra e
    exact root_ne hg (fun z => e (congrArg Prod.snd z)) same
  · rw [←b]
    intro eq
    have same := factor_inj base (root_pos hg (axis i p.1 1) j).ne'
      (root_pos hg (axis i q.1 1) j).ne' (mul_right_cancel₀ (col_ne p.2) eq)
    apply a
    apply rows_inj i
    by_contra e
    exact root_ne hg (fun z => e (congrArg Prod.fst z)) same

theorem oriented_defect {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) (p : Four)
    {d z : ℚ} (dp : 0<d) (zp : 0<z) (eq : mixed g (card i j p)=d*z^3) :
    (¬ ∃ t : ℚ, d=t^3) ∧ ∃ y : ℚ, y≠0 ∧ defect (anchored g i j) p=d*y^3 := by
  obtain ⟨u,up,eu⟩ := mixed_defect hg (card i j p) zp eq
  let r := ratio g (card i j p)
  have rp : 0<r := (ratio_interval hg (card i j p)).1
  refine ⟨noncube_of_defect rp dp up eu,?_⟩
  rcases ratio_orientation hg i j p with same|inverse
  · exact ⟨u,up.ne',by unfold defect; rw [same]; exact eu⟩
  · have eq' : anchored g i j p=r⁻¹ := by simpa only [inv_inv] using congrArg (fun z : ℚ => z⁻¹) inverse
    refine ⟨-u/r,div_ne_zero (neg_ne_zero.mpr up.ne') rp.ne',?_⟩
    unfold defect
    rw [eq']
    have A : 1-(r⁻¹)^3=d*(-u/r)^3 := by
      field_simp [rp.ne']
      linear_combination -eu
    exact A

/-- The physical gap products themselves already have rank one. -/
theorem mixed_rank_one (g : Grid ℤ) (i j : I) :
    determinant (fun p => mixed g (card i j p)) := by
  simp only [determinant,mixed,card]
  ring

/-- Only three classes need to be supplied on the block. The fourth
representative is the product of the opposite two divided by the pivot. -/
theorem fourth_class {g : Grid ℤ} (i j : I) {a b c u v w : ℚ}
    (ap : 0<a) (up : 0<u) (vp : 0<v) (wp : 0<w)
    (h₁ : mixed g (card i j (0,0))=a*u^3)
    (h₂ : mixed g (card i j (0,1))=b*v^3)
    (h₃ : mixed g (card i j (1,0))=c*w^3) :
    ∃ z : ℚ, 0<z ∧ mixed g (card i j (1,1))=(b*c/a)*z^3 := by
  refine ⟨v*w/u,div_pos (mul_pos vp wp) up,?_⟩
  have det := mixed_rank_one g i j
  dsimp only [determinant] at det
  rw [h₁,h₂,h₃] at det
  apply mul_left_cancel₀ (mul_ne_zero ap.ne' (pow_ne_zero _ up.ne'))
  have ca : a*(b*c/a)=b*c := by field_simp [ap.ne']
  have cu : u*(v*w/u)=v*w := by field_simp [up.ne']
  calc _ = (b*v^3)*(c*w^3) := det
    _ = (a*(b*c/a))*(u*(v*w/u))^3 := by rw [ca,cu]; ring
    _ = _ := by ring

#print axioms fourth_class
#print axioms card_complement
#print axioms ratio_orientation
#print axioms anchored_rank_one
#print axioms anchored_opposite_ne
#print axioms oriented_defect
end OMA.SemiMagicCubes.WholeSquareMixedCubicBlockFourRatios
