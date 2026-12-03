import WholeSquareIncrementShifts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite

/-! The alternating squared-root reading detects all four rational roots. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedReadingRational

open WholeSquareIncrementShifts ResearchClaims Polynomial

noncomputable section

def Rational (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

private def ratio (a b : ℝ) : ℝ := (a^2+a*b+b^2)/(a+b)

private theorem ratio_mono {a b t : ℝ} (ap : 0 < a) (ab : a < b) (tp : 0 < t) :
    ratio a t < ratio b t := by
  have h₁ := add_pos ap tp
  have h₂ := add_pos (ap.trans ab) tp
  unfold ratio
  apply (div_lt_div_iff₀ h₁ h₂).mpr
  have f : 0 < (b-a)*(a*b+t*(a+b)) :=
    mul_pos (sub_pos.mpr ab) (add_pos (mul_pos ap (ap.trans ab)) (mul_pos tp (add_pos ap (ap.trans ab))))
  nlinarith only [f]

private theorem ratio_symm (a b : ℝ) : ratio a b = ratio b a := by
  unfold ratio
  rw [add_comm a b]
  congr 1
  ring

/-- The full set of four squares cannot cancel in a positive sorted additive rectangle. -/
theorem full_no_cancel {a b c d : ℝ} (ap : 0<a) (ab : a<b) (ac : a<c) (bd : b<d)
    (cube : a^3+d^3=b^3+c^3) (sq : a^2+d^2=b^2+c^2) : False := by
  have bp := ap.trans ab
  have cp := ap.trans ac
  have cd : c<d := by
    have e := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) ab
    have f : c^3<d^3 := by linarith only [e,cube]
    exact (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).lt_iff_lt.mp f
  have s (x y : ℝ) (xp : 0<x) (yp : 0<y) :
      (y^2-x^2)*ratio x y=y^3-x^3 := by
    unfold ratio
    field_simp [(add_pos xp yp).ne']
    ring
  have mono := (ratio_mono ap ac bp).trans
    (show ratio c b < ratio c d by rw [ratio_symm c b,ratio_symm c d]; exact ratio_mono bp bd cp)
  have r : b^2-a^2 = d^2-c^2 := by linarith only [sq]
  have p := sub_pos.mpr (pow_lt_pow_left₀ cd cp.le (by decide : 2 ≠ 0))
  have eq := mul_lt_mul_of_pos_left mono p
  rw [←r, s a b ap bp,r,s c d cp (cp.trans cd)] at eq
  linarith only [eq,cube]

/-- Any nonempty collection of terms selected from the alternating reading has nonzero sum.
This includes repeated cube classes and all possible ways their coefficients can cancel. -/
theorem no_selected_cancel {a b c d : ℝ} (ap : 0<a) (ab : a<b) (ac : a<c) (bd : b<d) (cd : c<d)
    (cube : a^3+d^3=b^3+c^3) (A B C D : Bool)
    (h : (if A then a^2 else 0)+(if D then d^2 else 0) =
      (if B then b^2 else 0)+(if C then c^2 else 0)) :
    A=false ∧ B=false ∧ C=false ∧ D=false := by
  have bp := ap.trans ab
  have cp := ap.trans ac
  have dp := bp.trans bd
  have ab' := pow_lt_pow_left₀ ab ap.le (by decide : 2≠0)
  have ac' := pow_lt_pow_left₀ ac ap.le (by decide : 2≠0)
  have bd' := pow_lt_pow_left₀ bd bp.le (by decide : 2≠0)
  have cd' := pow_lt_pow_left₀ cd cp.le (by decide : 2≠0)
  have a' : a^2 ≠ b^2+c^2 := by
    intro e
    have t := triple_no_cancel bp cp ap dp e.symm
    linarith only [t,cube]
  have d' : d^2 ≠ b^2+c^2 := by
    intro e
    have t := triple_no_cancel bp cp dp ap e.symm
    linarith only [t,cube]
  have b' : a^2+d^2 ≠ b^2 := by
    intro e
    have t := triple_no_cancel ap dp bp cp e
    linarith only [t,cube]
  have c' : a^2+d^2 ≠ c^2 := by
    intro e
    have t := triple_no_cancel ap dp cp bp e
    linarith only [t,cube]
  have full : a^2+d^2 ≠ b^2+c^2 := full_no_cancel ap ab ac bd cube
  cases A <;> cases B <;> cases C <;> cases D <;>
    simp [a',b',c',d',full] at h ⊢ <;>
    linarith only [h,ap,bp,cp,dp,ab',ac',bd',cd',pow_pos ap 2,pow_pos bp 2,pow_pos cp 2,pow_pos dp 2]

/-- The two nonreal cubic phases of a real number have the same real part. -/
theorem other_cube_re {r : ℝ} {z : ℂ} (e : z^3=(r:ℂ)^3) (ne : z ≠ (r:ℂ)) :
    z.re = -r/2 := by
  have e₁ : z^2+z*(r:ℂ)+(r:ℂ)^2=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)
    linear_combination e
  have nz : z.im ≠ 0 := by
    intro im0
    have zreal : z=(z.re:ℂ) := by apply Complex.ext <;> simp [im0]
    rw [zreal,←Complex.ofReal_pow,←Complex.ofReal_pow] at e
    have h := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective (Complex.ofReal_injective e)
    exact ne (by rw [zreal,h])
  have e₂ := congrArg Complex.im e₁
  simp only [pow_two,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.zero_im,mul_zero,zero_mul,zero_add,add_zero] at e₂
  have e₃ : (2*z.re+r)*z.im=0 := by nlinarith only [e₂]
  have e₄ := (mul_eq_zero.mp e₃).resolve_right nz
  linarith only [e₄]

private abbrev Number := algebraicClosure ℚ ℂ
private abbrev embed : Number →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val

private theorem algebraic_real {x : ℝ} (h : Rational (x^3)) : (x:ℂ) ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨q,hq⟩ := h
  apply mem_algebraicClosure_iff'.mpr
  refine ⟨X^3-C q,monic_X_pow_sub_C _ (by decide),?_⟩
  have eq : (x:ℂ)^3=(q:ℂ) := by exact_mod_cast hq.symm
  simp [eq]

private def lift (x : ℝ) (h : Rational (x^3)) : Number := ⟨(x:ℂ),algebraic_real h⟩

private theorem rat_sq {x : ℝ} (h : Rational (x^3)) : Rational ((x^2)^3) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q^2,by push_cast; rw [hq]; ring⟩

private theorem relift {x : ℝ} (xp : 0<x) (hc : Rational (x^3)) (hs : Rational (x^2)) : Rational x := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨u,hu⟩ := hs
  refine ⟨v/u,?_⟩
  push_cast
  rw [hv,hu]
  exact (div_eq_iff (pow_ne_zero _ xp.ne')).mpr (by ring)

open Classical in
private theorem conjugate_re (s : Number ≃ₐ[ℚ] Number) {x : ℝ} (h : Rational (x^3)) :
    (embed (s (lift x h))).re = x-(3/2)*(if s (lift x h)=lift x h then 0 else x) := by
  let X := lift x h
  have v : embed X = (x:ℂ) := rfl
  by_cases e : s X = X
  · change (embed (s X)).re = _
    simp [show s (lift x h)=lift x h from e,e,v]
  · let q := Classical.choose h
    have hq := Classical.choose_spec h
    have eq : X^3=algebraMap ℚ Number q := by
      apply embed.injective
      calc
        embed (X^3) = (embed X)^3 := map_pow embed X 3
        _ = (x:ℂ)^3 := congrArg (· ^ 3) v
        _ = (q:ℂ) := by exact_mod_cast hq.symm
        _ = _ := (embed.commutes q).symm
    have fix : s (X^3)=X^3 := by rw [eq,s.commutes]
    have eq' : (embed (s X))^3=(x:ℂ)^3 := calc
      _ = embed (s (X^3)) := by simp
      _ = embed (X^3) := congrArg embed fix
      _ = _ := by rw [map_pow,v]
    have ne : embed (s X) ≠ (x:ℂ) := fun z => e (embed.injective (z.trans v.symm))
    change (embed (s X)).re = _
    have re := other_cube_re eq' ne
    rw [re,if_neg (show s (lift x h) ≠ lift x h from e)]
    ring

private theorem rat_of_fixed {x : ℝ} {h : Rational (x^3)}
    (fixed : ∀ s : Number ≃ₐ[ℚ] Number, s (lift x h)=lift x h) : Rational x := by
  let : IsAlgClosure ℚ Number := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsGalois ℚ Number := IsAlgClosure.isGalois ℚ Number
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (lift x h)).mpr fixed
  have e := congrArg (fun t => (embed t).re) hq
  change (embed (algebraMap ℚ Number q)).re = ((x:ℂ)).re at e
  rw [embed.commutes] at e
  exact ⟨q,e⟩

/-- The signed alternating sum is rational exactly when all four roots are rational. -/
theorem mixed_reading_iff {a b c d : ℝ} (ap : 0<a) (ab : a<b) (ac : a<c) (bd : b<d) (cd : c<d)
    (cube : a^3+d^3=b^3+c^3) (ra : Rational (a^3)) (rb : Rational (b^3))
    (rc : Rational (c^3)) (rd : Rational (d^3)) :
    Rational (b^2+c^2-a^2-d^2) ↔ Rational a ∧ Rational b ∧ Rational c ∧ Rational d := by
  classical
  constructor
  · rintro ⟨q,hq⟩
    let A := lift (a^2) (rat_sq ra)
    let B := lift (b^2) (rat_sq rb)
    let C := lift (c^2) (rat_sq rc)
    let D := lift (d^2) (rat_sq rd)
    have eq : B+C-A-D=algebraMap ℚ Number q := by
      apply embed.injective
      rw [map_sub,map_sub,map_add]
      change ((b^2:ℝ):ℂ)+((c^2:ℝ):ℂ)-((a^2:ℝ):ℂ)-((d^2:ℝ):ℂ)=(q:ℂ)
      exact_mod_cast hq.symm
    have four (s : Number ≃ₐ[ℚ] Number) : s A=A ∧ s B=B ∧ s C=C ∧ s D=D := by
      have inv : s (B+C-A-D)=B+C-A-D := by rw [eq,s.commutes]
      have e := congrArg (fun t => (embed t).re) inv
      simp only [map_add,map_sub,Complex.add_re,Complex.sub_re,A,B,C,D,conjugate_re] at e
      change b^2-(3/2)*(if s B=B then 0 else b^2)+(c^2-(3/2)*(if s C=C then 0 else c^2))-
        (a^2-(3/2)*(if s A=A then 0 else a^2))-(d^2-(3/2)*(if s D=D then 0 else d^2))=
        b^2+c^2-a^2-d^2 at e
      have hs := no_selected_cancel ap ab ac bd cd cube
        (decide (s A≠A)) (decide (s B≠B)) (decide (s C≠C)) (decide (s D≠D))
      have e' : (if s A=A then 0 else a^2)+(if s D=D then 0 else d^2)=
          (if s B=B then 0 else b^2)+(if s C=C then 0 else c^2) := by linarith only [e]
      have done := hs (by simpa only [decide_eq_true_eq,ne_eq,ite_not] using e')
      simpa using done
    exact ⟨relift ap ra (rat_of_fixed fun s => (four s).1),
      relift (ap.trans ab) rb (rat_of_fixed fun s => (four s).2.1),
      relift (ap.trans ac) rc (rat_of_fixed fun s => (four s).2.2.1),
      relift ((ap.trans ab).trans bd) rd (rat_of_fixed fun s => (four s).2.2.2)⟩
  · rintro ⟨⟨qa,ha⟩,⟨qb,hb⟩,⟨qc,hc⟩,⟨qd,hd⟩⟩
    exact ⟨qb^2+qc^2-qa^2-qd^2,by push_cast; rw [ha,hb,hc,hd]⟩

private def first (i : Fin 3) : Fin 3 := if i=0 then 1 else 0
private def last (i : Fin 3) : Fin 3 := if i=2 then 1 else 2

private theorem first_lt_last (i : Fin 3) : first i < last i := by
  fin_cases i <;> decide

private theorem other (i r : Fin 3) (ne : r ≠ i) : r=first i ∨ r=last i := by
  fin_cases i <;> fin_cases r <;> first | exact (ne rfl).elim | decide

private theorem first_ne (i : Fin 3) : first i ≠ i := by
  fin_cases i <;> decide

private theorem last_ne (i : Fin 3) : last i ≠ i := by
  fin_cases i <;> decide

/-- The signed alternating reading of the block complementary to pivot `(i,j)`. -/
def complementaryReading (g : Grid ℝ) (i j : Fin 3) : ℝ :=
  g (first i) (last j)^2+g (last i) (first j)^2-
    g (first i) (first j)^2-g (last i) (last j)^2

/-- The complementary reading detects the four roots, even without rational frame roots. -/
theorem pivot_iff {g : Grid ℝ} (hg : SortedRootGrid g) (hq : ∀ r c, Rational (g r c^3))
    (i j : Fin 3) : Rational (complementaryReading g i j) ↔
      ∀ r c, r ≠ i → c ≠ j → Rational (g r c) := by
  have ri := first_lt_last i
  have cj := first_lt_last j
  have cube : g (first i) (first j)^3+g (last i) (last j)^3=
      g (first i) (last j)^3+g (last i) (first j)^3 := by
    have add := hg.2.2.2.2
    linarith only [add (first i) (first j),add (last i) (last j),
      add (first i) (last j),add (last i) (first j)]
  unfold complementaryReading
  rw [mixed_reading_iff (hg.2.1 _ _) (hg.2.2.1 _ cj) (hg.2.2.2.1 _ ri)
    (hg.2.2.2.1 _ ri) (hg.2.2.1 _ cj) cube (hq _ _) (hq _ _) (hq _ _) (hq _ _)]
  constructor
  · rintro ⟨a,b,c,d⟩ r s ri sj
    rcases other i r ri with rfl|rfl <;> rcases other j s sj with rfl|rfl
    exacts [a,b,c,d]
  · intro h
    exact ⟨h _ _ (first_ne i) (first_ne j),h _ _ (first_ne i) (last_ne j),
      h _ _ (last_ne i) (first_ne j),h _ _ (last_ne i) (last_ne j)⟩

/-- The three complementary blocks at the diagonal pivots cover every root. -/
theorem three_pivots_iff {g : Grid ℝ} (hg : SortedRootGrid g) (hq : ∀ r c, Rational (g r c^3)) :
    (∀ i, Rational (complementaryReading g i i)) ↔ ∀ r c, Rational (g r c) := by
  constructor
  · intro h r c
    have cover : ∀ r c : Fin 3, ∃ i : Fin 3, r ≠ i ∧ c ≠ i := by decide
    obtain ⟨i,hr,hc⟩ := cover r c
    exact (pivot_iff hg hq i i).mp (h i) r c hr hc
  · intro h i
    exact (pivot_iff hg hq i i).mpr (fun r c _ _ => h r c)

#print axioms no_selected_cancel
#print axioms other_cube_re
#print axioms mixed_reading_iff
#print axioms pivot_iff
#print axioms three_pivots_iff

end

end OMA.SemiMagicCubes.WholeSquareMixedReadingRational
