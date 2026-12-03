import WholeSquareMixedMinor

/-! A determinant zero at three distinct nodes implies a confluent zero:
Rolle twice after division by one comparison function. -/
namespace OMA.SemiMagicCubes.WholeSquareDetRatio

open Set

noncomputable def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem det3_transpose (a b c d e f g h i : ℝ) :
    det3 a d g b e h c f i = det3 a b c d e f g h i := by
  unfold det3
  ring

private theorem zero_derivative {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (der : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (eq : f a=f b) :
    ∃ t ∈ Ioo a b, f' t=0 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun s hs => (der s hs).continuousAt.continuousWithinAt)
    (fun s hs => der s (Ioo_subset_Icc_self hs))
  exact ⟨t,ht,by simpa only [eq,sub_self,zero_div] using he⟩

/-- Two comparison rows with nonvanishing two-row Wronskian allow a
determinant zero to be confluent in all three columns. -/
theorem confluence {h u v h₁ u₁ v₁ h₂ u₂ v₂ : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (dh : ∀ t ∈ Icc a c, HasDerivAt h (h₁ t) t)
    (du : ∀ t ∈ Icc a c, HasDerivAt u (u₁ t) t)
    (dv : ∀ t ∈ Icc a c, HasDerivAt v (v₁ t) t)
    (dh₁ : ∀ t ∈ Icc a c, HasDerivAt h₁ (h₂ t) t)
    (du₁ : ∀ t ∈ Icc a c, HasDerivAt u₁ (u₂ t) t)
    (dv₁ : ∀ t ∈ Icc a c, HasDerivAt v₁ (v₂ t) t)
    (nonzero : ∀ t ∈ Icc a c, u t ≠ 0 ∧ u t*v₁ t-u₁ t*v t ≠ 0)
    (zero : det3 (h a) (h b) (h c) (u a) (u b) (u c) (v a) (v b) (v c)=0) :
    ∃ t ∈ Ioo a c, det3 (h t) (h₁ t) (h₂ t) (u t) (u₁ t) (u₂ t)
      (v t) (v₁ t) (v₂ t)=0 := by
  have hac := hab.trans hbc
  have ha : a ∈ Icc a c := ⟨le_rfl,hac.le⟩
  have hb : b ∈ Icc a c := ⟨hab.le,hbc.le⟩
  have hc : c ∈ Icc a c := ⟨hac.le,le_rfl⟩
  have ab (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Icc a c := ⟨ht.1,ht.2.trans hbc.le⟩
  have bc (t : ℝ) (ht : t ∈ Icc b c) : t ∈ Icc a c := ⟨hab.le.trans ht.1,ht.2⟩
  let T (t : ℝ) := u t*v₁ t-u₁ t*v t
  let den := u a*v b-v a*u b
  have den_ne : den ≠ 0 := by
    intro he
    have eq : v a/u a = v b/u b := (div_eq_div_iff (nonzero a ha).1 (nonzero b hb).1).2 (by
      dsimp [den] at he
      nlinarith only [he])
    obtain ⟨t,ht,ht0⟩ := zero_derivative (f := fun t => v t/u t)
      (f' := fun t => T t/(u t)^2) hab (fun t ht =>
        (((dv t (ab t ht)).div (du t (ab t ht)) (nonzero t (ab t ht)).1)).congr_deriv
          (by dsimp [T]; ring)) eq
    exact (nonzero t (ab t (Ioo_subset_Icc_self ht))).2
      ((div_eq_zero_iff.mp ht0).resolve_right (pow_ne_zero _ (nonzero t (ab t (Ioo_subset_Icc_self ht))).1))
  let L := (h a*v b-v a*h b)/den
  let M := (u a*h b-h a*u b)/den
  have dl : den*L = h a*v b-v a*h b := by
    dsimp [L]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ den_ne
  have dm : den*M = u a*h b-h a*u b := by
    dsimp [M]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ den_ne
  let F (t : ℝ) := (h t-L*u t-M*v t)/u t
  have Fa : F a=0 := by
    apply div_eq_zero_iff.mpr
    left
    apply (mul_eq_zero.mp ?_).resolve_left den_ne
    rw [mul_sub,mul_sub,←mul_assoc,dl,←mul_assoc,dm]
    dsimp [den]
    ring
  have Fb : F b=0 := by
    apply div_eq_zero_iff.mpr
    left
    apply (mul_eq_zero.mp ?_).resolve_left den_ne
    rw [mul_sub,mul_sub,←mul_assoc,dl,←mul_assoc,dm]
    dsimp [den]
    ring
  have Fc : F c=0 := by
    apply div_eq_zero_iff.mpr
    left
    apply (mul_eq_zero.mp ?_).resolve_left den_ne
    rw [mul_sub,mul_sub,←mul_assoc,dl,←mul_assoc,dm]
    dsimp [den]
    unfold det3 at zero
    linear_combination zero
  let N (t : ℝ) := u t*h₁ t-u₁ t*h t
  let FD (t : ℝ) := (N t-M*T t)/(u t)^2
  have dF (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (FD t) t := by
    have d := (((dh t ht).sub ((du t ht).const_mul L)).sub ((dv t ht).const_mul M)).div
      (du t ht) (nonzero t ht).1
    exact d.congr_deriv (by dsimp [FD,N,T]; ring)
  obtain ⟨x,hx,x0⟩ := zero_derivative (f := F) (f' := FD) hab (fun t ht => dF t (ab t ht)) (Fa.trans Fb.symm)
  obtain ⟨y,hy,y0⟩ := zero_derivative (f := F) (f' := FD) hbc (fun t ht => dF t (bc t ht)) (Fb.trans Fc.symm)
  have xc : x ∈ Icc a c := ab x (Ioo_subset_Icc_self hx)
  have yc : y ∈ Icc a c := bc y (Ioo_subset_Icc_self hy)
  have ratio (t : ℝ) (ht : t ∈ Icc a c) (h0 : FD t=0) : N t/T t=M := by
    apply (div_eq_iff (nonzero t ht).2).2
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero _ (nonzero t ht).1))
  let ND (t : ℝ) := u t*h₂ t-u₂ t*h t
  let TD (t : ℝ) := u t*v₂ t-u₂ t*v t
  have dN (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt N (ND t) t :=
    (((du t ht).mul (dh₁ t ht)).sub ((du₁ t ht).mul (dh t ht))).congr_deriv (by dsimp [ND]; ring)
  have dT (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt T (TD t) t :=
    (((du t ht).mul (dv₁ t ht)).sub ((du₁ t ht).mul (dv t ht))).congr_deriv (by dsimp [TD]; ring)
  have dr (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt (fun t => N t/T t) ((ND t*T t-N t*TD t)/(T t)^2) t := by
    have hit : t ∈ Icc a c := ⟨xc.1.trans ht.1,ht.2.trans yc.2⟩
    exact (dN t hit).div (dT t hit) (nonzero t hit).2
  obtain ⟨t,ht,t0⟩ := zero_derivative (hx.2.trans hy.1) dr ((ratio x xc x0).trans (ratio y yc y0).symm)
  have ht' : t ∈ Ioo a c := ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  have nz := nonzero t (Ioo_subset_Icc_self ht')
  have e := (div_eq_zero_iff.mp t0).resolve_right (pow_ne_zero _ nz.2)
  refine ⟨t,ht',(mul_eq_zero.mp ?_).resolve_left nz.1⟩
  dsimp [ND,TD,N,T] at e
  unfold det3
  linear_combination e

#print axioms confluence

end OMA.SemiMagicCubes.WholeSquareDetRatio
