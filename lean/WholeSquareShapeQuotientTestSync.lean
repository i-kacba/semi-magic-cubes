import WholeSquareShapeQuotients

/-! Synchronizing the two elliptic tests recovers the sextic away from branch
points. Both affine ordinates vanish at a branch point of the u-line. -/
namespace OMA.SemiMagicCubes.WholeSquareShapeQuotientTest

open WholeSquareShapeQuotients

private theorem undo_inversion {q b c Y : ℚ} (hq : q ≠ 0) (hb : b ≠ 0)
    (e : Y^2=(b/q)^3+(c*(b/q)+b)^2) :
    (Y*q^2/b)^2=q^2*(q+c)^2+b*q := by
  calc
    (Y*q^2/b)^2=Y^2*q^4/b^2 := by ring
    _ = _ := by
      rw [e]
      field_simp [hq,hb]
      ring

/-- Two affine points over a common u>2 reconstruct a positive-z sextic point,
unless both elliptic ordinates vanish. -/
theorem synchronized_sextic_or_branch {d u Y₁ Y₂ : ℚ}
    (hd : 0<d) (hu : 2<u)
    (m : Minus d (-4*d/(u-2)) Y₁) (p : Plus d (-4*(d+1)/(u+2)) Y₂) :
    (Y₁=0 ∧ Y₂=0) ∨ ∃ z y : ℚ, 0<z ∧ u=z+1/z ∧ Sextic d z y := by
  let f := u^3-3*u-2-4*d
  let a := Y₁*(u-2)^2/(-4*d)
  let b := Y₂*(u+2)^2/(-4*(d+1))
  have ul : 0<u-2 := by linarith
  have ur : 0<u+2 := by linarith
  have d₁ : -4*d≠0 := by linarith
  have d₂ : -4*(d+1)≠0 := by linarith
  have m' : Y₁^2=(-4*d/(u-2))^3+(3*(-4*d/(u-2))+(-4*d))^2 := by
    unfold Minus at m
    linear_combination m
  have p' : Y₂^2=(-4*(d+1)/(u+2))^3+(-3*(-4*(d+1)/(u+2))+(-4*(d+1)))^2 := by
    unfold Plus at p
    rw [p]
    ring
  have asq : a^2=(u-2)*f := by
    dsimp [a,f]
    rw [undo_inversion (c:=3) ul.ne' d₁ m']
    ring
  have bsq : b^2=(u+2)*f := by
    dsimp [b,f]
    rw [undo_inversion (c:= -3) ur.ne' d₂ p']
    ring
  by_cases hf : f=0
  · rw [hf,mul_zero] at asq bsq
    refine Or.inl ⟨?_,?_⟩
    · by_contra hn
      exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero hn (pow_ne_zero 2 ul.ne')) d₁) asq
    · by_contra hn
      exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero hn (pow_ne_zero 2 ur.ne')) d₂) bsq
  right
  have bn : b≠0 := by
    intro ez
    rw [ez,zero_pow (by decide : 2≠0)] at bsq
    exact (mul_ne_zero ur.ne' hf) bsq.symm
  let s := a*(u+2)/b
  have ssq : s^2=u^2-4 := by
    dsimp [s]
    field_simp [bn]
    rw [asq,bsq]
    ring
  let z := (u+s)/2
  have zp : 0<z := by
    by_contra! hz
    dsimp [z] at hz
    have hn : 0≤(-u-s)*(u-s) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have quad : z^2-u*z+1=0 := by dsimp [z]; nlinarith
  have uz : u=z+1/z := by
    field_simp [zp.ne']
    nlinarith
  have z1 : z-1≠0 := by
    intro e
    have ez : z=1 := by linarith
    norm_num [ez] at uz
    linarith
  have mz : (u-2)*z=(z-1)^2 := by nlinarith
  refine ⟨z,a*z^2/(z-1),zp,uz,?_⟩
  unfold Sextic
  calc
    (a*z^2/(z-1))^2 = a^2*z^4/(z-1)^2 := by rw [div_pow,mul_pow,← pow_mul]
    _ = f*z^3 := by
      rw [asq,← mz]
      field_simp [ul.ne',zp.ne']
    _ = _ := by
      dsimp [f]
      rw [uz]
      field_simp [zp.ne']
      ring

#print axioms synchronized_sextic_or_branch

end OMA.SemiMagicCubes.WholeSquareShapeQuotientTest
