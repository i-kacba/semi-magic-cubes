import SlopeQuarticReverseFiniteness
import WholeSquareEightGapContentScale
import WholeSquareOuterNormSlope

/-! A central missing cell leaves the exact outer Eisenstein equation
and two full ordinary slopes in each direction. The supply of strip
points and finiteness of central completions are explicit curve inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterNormEight

open SlopeQuarticReverse WholeSquareEightGapContent

def strip (C lo hi : ℚ) : Set (ℚ × ℚ) :=
  {p | lo < p.1 ∧ p.1 < hi ∧ 0 < p.2 ∧ p.2^3-p.1^3=C}

def centralLift (h : ℚ) : Set (ℚ × ℚ) :=
  {p ∈ strip 728 1 2 | ∃ z : ℚ, z^3=h^3+p.1^3-1}

private theorem pick {S T : Set (ℚ × ℚ)} (inf : S.Infinite) (bad : T.Finite)
    {f g : ℚ × ℚ → ℚ} (fI : Set.InjOn f S) (gI : Set.InjOn g S)
    (fr : ∀ p ∈ S, 0<f p ∧ f p<1) (gr : ∀ p ∈ S, 0<g p ∧ g p<1)
    (B : ℕ) : ∃ p ∈ S, p ∉ T ∧ B<(f p).den ∧ B<(g p).den := by
  let F := S ∩ f ⁻¹' smallSlopes B
  let G := S ∩ g ⁻¹' smallSlopes B
  have ff : F.Finite := (small_slopes_finite B).of_injOn
    (f := f) (fun _ hp => hp.2) (fI.mono Set.inter_subset_left)
  have fg : G.Finite := (small_slopes_finite B).of_injOn
    (f := g) (fun _ hp => hp.2) (gI.mono Set.inter_subset_left)
  obtain ⟨p,hp⟩ := (inf.sdiff ((bad.union ff).union fg)).nonempty
  have sp := hp.1
  refine ⟨p,sp,fun t => hp.2 (Or.inl (Or.inl t)),?_,?_⟩
  · exact lt_of_not_ge fun le => hp.2 (Or.inl (Or.inr ⟨sp,(fr p sp).1,(fr p sp).2,le⟩))
  · exact lt_of_not_ge fun le => hp.2 (Or.inr ⟨sp,(gr p sp).1,(gr p sp).2,le⟩)

private theorem affine_inj_first (C lo hi a b : ℚ) (bn : b≠0) :
    Set.InjOn (fun p : ℚ × ℚ => (p.1-a)/b) (strip C lo hi) := by
  intro p ps q qs e
  have pe : p.1=q.1 := by
    change (p.1-a)/b=(q.1-a)/b at e
    field_simp [bn] at e
    linarith only [e]
  have qe : p.2^3=q.2^3 := by
    have u := ps.2.2.2
    have v := qs.2.2.2
    rw [pe] at u
    linarith only [u,v]
  exact Prod.ext pe ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective qe)

private theorem affine_inj_second (C lo hi a b : ℚ) (bn : b≠0) :
    Set.InjOn (fun p : ℚ × ℚ => (p.2-a)/b) (strip C lo hi) := by
  intro p ps q qs e
  have pe : p.2=q.2 := by
    change (p.2-a)/b=(q.2-a)/b at e
    field_simp [bn] at e
    linarith only [e]
  have qe : p.1^3=q.1^3 := by
    have u := ps.2.2.2
    have v := qs.2.2.2
    rw [pe] at u
    linarith only [u,v]
  exact Prod.ext ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective qe) pe

/-- All four complete slopes can avoid any finite denominator cutoff.
The middle value is simultaneously selected to be a noncube. -/
theorem four_large (B : ℕ) (rows : (strip 999 2 3).Infinite)
    (cols : (strip 728 1 2).Infinite)
    (finiteLift : ∀ h : ℚ, 2<h → h<3 → (centralLift h).Finite) :
    ∃ h k l m : ℚ,
      (h,k) ∈ strip 999 2 3 ∧ (l,m) ∈ strip 728 1 2 ∧
      B<((h-1)/8).den ∧ B<((k-10)/2).den ∧ B<((l-1)/9).den ∧ B<((m-9)/3).den ∧
      ¬∃ z : ℚ, z^3=h^3+l^3-1 := by
  let f (p : ℚ × ℚ) := (p.1-1)/8
  let g (p : ℚ × ℚ) := (p.2-10)/2
  let u (p : ℚ × ℚ) := (p.1-1)/9
  let v (p : ℚ × ℚ) := (p.2-9)/3
  have cube := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have fR : ∀ p ∈ strip 999 2 3, 0<f p ∧ f p<1 := by
    intro p hp
    dsimp [f]
    exact ⟨by linarith only [hp.1],by linarith only [hp.2.1]⟩
  have gR : ∀ p ∈ strip 999 2 3, 0<g p ∧ g p<1 := by
    intro p hp
    have h₀ := cube ((show (1:ℚ)<2 by norm_num).trans hp.1)
    have h₁ := cube hp.2.1
    have c := hp.2.2.2
    have l : (10:ℚ)^3 < p.2^3 := by linarith only [h₀,c]
    have r : p.2^3 < (12:ℚ)^3 := by linarith only [h₁,c]
    dsimp [g]
    exact ⟨by linarith only [cube.lt_iff_lt.mp l],by linarith only [cube.lt_iff_lt.mp r]⟩
  have uR : ∀ p ∈ strip 728 1 2, 0<u p ∧ u p<1 := by
    intro p hp
    dsimp [u]
    exact ⟨by linarith only [hp.1],by linarith only [hp.2.1]⟩
  have vR : ∀ p ∈ strip 728 1 2, 0<v p ∧ v p<1 := by
    intro p hp
    have h₀ := cube hp.1
    have h₁ := cube hp.2.1
    have c := hp.2.2.2
    have l : (9:ℚ)^3 < p.2^3 := by linarith only [h₀,c]
    have r : p.2^3 < (12:ℚ)^3 := by linarith only [h₁,c]
    dsimp [v]
    exact ⟨by linarith only [cube.lt_iff_lt.mp l],by linarith only [cube.lt_iff_lt.mp r]⟩
  obtain ⟨⟨h,k⟩,hp,_,hf,hg⟩ := pick rows Set.finite_empty
    (affine_inj_first 999 2 3 1 8 (by norm_num)) (affine_inj_second 999 2 3 10 2 (by norm_num)) fR gR B
  obtain ⟨⟨l,m⟩,lp,ln,hu,hv⟩ := pick cols (finiteLift h hp.1 hp.2.1)
    (affine_inj_first 728 1 2 1 9 (by norm_num)) (affine_inj_second 728 1 2 9 3 (by norm_num)) uR vR B
  exact ⟨h,k,l,m,hp,lp,hf,hg,hu,hv,fun z => ln ⟨lp,z⟩⟩

/-- The four outer corners do satisfy the norm equality. The central
additive value is a different condition and is selected as a noncube. -/
theorem fixed_outer_norm :
    (10*9-1*12 : ℤ)*WholeSquareUncreditedGapNorm.quad (10*9) (1*12) =
      (10^3-1^3)*(9^3-1^3) := by decide

/-- The order is the two complete columns followed by the two complete rows.
The center will lie between them after sorting the additive values. -/
def available (x : Fin 8 → ℚ) : Fin 4 → ℚ :=
  ![(x 4-x 0)/(x 2-x 0), (x 5-x 1)/(x 3-x 1),
    (x 6-x 0)/(x 1-x 0), (x 7-x 2)/(x 3-x 2)]

theorem primitive_eight (B : ℕ) (rows : (strip 999 2 3).Infinite)
    (cols : (strip 728 1 2).Infinite)
    (finiteLift : ∀ h : ℚ, 2<h → h<3 → (centralLift h).Finite) :
    ∃ y : Fin 8 → ℤ, Primitive y ∧ Compatible y ∧ 0 < y 0 ∧
      (∀ i, B<(available (fun k => (y k : ℚ)) i).den) ∧
      (∀ z : ℤ, z^3≠values y 2 2) ∧
      (y 1*y 2-y 0*y 3)*WholeSquareUncreditedGapNorm.quad (y 1*y 2) (y 0*y 3) =
        (y 1^3-y 0^3)*(y 2^3-y 0^3) := by
  obtain ⟨h,k,l,m,hr,hc,hs,ks,ls,ms,missing⟩ := four_large B rows cols finiteLift
  let x : Fin 8 → ℚ := ![1,10,9,12,h,k,l,m]
  have xc : Compatible x := by
    refine ⟨?_,?_,?_⟩
    · change (1:ℚ)^3+12^3=10^3+9^3
      norm_num
    · change k^3-h^3=(10:ℚ)^3-1^3
      norm_num
      exact hr.2.2.2
    · change m^3-l^3=(9:ℚ)^3-1^3
      norm_num
      exact hc.2.2.2
  obtain ⟨L,lp,y,yp,scale⟩ := primitive_clear (x:=x) (A:=1) (B:=10) rfl rfl isCoprime_one_left
  have Lp : (0 : ℚ)<L := by exact_mod_cast lp
  have yc := compatible_scale scale xc
  have ya : 0<y 0 := by
    have h := scale 0
    change (y 0 : ℚ)=(L:ℚ)*1 at h
    exact_mod_cast (show (0:ℚ)<y 0 by rw [h]; positivity)
  have vn : values y 2 2=y 4^3+y 6^3-y 0^3 := by rw [values_eq yc]; rfl
  have slopes : available (fun k => (y k:ℚ))=available x := by
    have q (i j k : Fin 8) : ((y i:ℚ)-(y j:ℚ))/((y k:ℚ)-(y j:ℚ)) =
        (x i-x j)/(x k-x j) := by
      rw [scale,scale,scale,←mul_sub,←mul_sub,mul_div_mul_left _ _ Lp.ne']
    funext j
    fin_cases j <;> first | exact q 4 0 2 | exact q 5 1 3 | exact q 6 0 1 | exact q 7 2 3
  refine ⟨y,yp,yc,ya,?_,?_,?_⟩
  · rw [slopes]
    intro i
    fin_cases i
    · change B<((h-(1:ℚ))/(9-1)).den
      norm_num
      exact hs
    · change B<((k-(10:ℚ))/(12-10)).den
      norm_num
      exact ks
    · change B<((l-(1:ℚ))/(10-1)).den
      norm_num
      exact ls
    · change B<((m-(9:ℚ))/(12-9)).den
      norm_num
      exact ms
  · intro z hz
    rw [vn] at hz
    have e := congrArg (fun t : ℤ => (t:ℚ)) hz
    push_cast at e
    rw [scale,scale,scale] at e
    change (z:ℚ)^3=((L:ℚ)*h)^3+((L:ℚ)*l)^3-((L:ℚ)*1)^3 at e
    apply missing
    refine ⟨(z:ℚ)/L,?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero _ Lp.ne')]
    linear_combination e
  · exact (WholeSquareOuterNormSlope.outer_norm_iff ya.ne').mpr (by linarith only [yc.1])

def determinantConstant {R : Type*} [Ring R] (a b c d h k l m : R) : R :=
  c*l*k+b*h*m-a*k*m-d*h*l

/-- Adjoining the missing central root is the only extension needed to
evaluate the signed root determinant of the sorted chart. -/
theorem signed_det {R : Type*} [CommRing R] (a b c d h k l m z : R) :
    (!![a,l,b; h,z,k; c,m,d] : Matrix (Fin 3) (Fin 3) R).det =
      (a*d-b*c)*z+determinantConstant a b c d h k l m := by
  simp [Matrix.det_fin_three,determinantConstant]
  ring

/-- Eliminating the center gives a cubic for the signed determinant.
Its rational-root condition is precisely the missing cube condition. -/
theorem signed_det_rational {a b c d h k l m : ℚ} (s : a*d-b*c≠0) (N : ℚ) :
    (∃ T : ℚ, (T-determinantConstant a b c d h k l m)^3=(a*d-b*c)^3*N) ↔
      ∃ z : ℚ, z^3=N := by
  constructor
  · rintro ⟨T,e⟩
    refine ⟨(T-determinantConstant a b c d h k l m)/(a*d-b*c),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ s),e,mul_comm]
  · rintro ⟨z,e⟩
    refine ⟨(a*d-b*c)*z+determinantConstant a b c d h k l m,?_⟩
    rw [add_sub_cancel_right,mul_pow,e]

#print axioms four_large
#print axioms fixed_outer_norm
#print axioms primitive_eight
#print axioms signed_det
#print axioms signed_det_rational

end OMA.SemiMagicCubes.WholeSquareOuterNormEight
