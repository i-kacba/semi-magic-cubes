import WholeSquareShapeQuotients

/-! Recovering the scale from corner ratios when testing a fixed shape. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerScale

open WholeSquareShapeQuotients WholeSquareProductShape CubeProgressions

/-- Ratio of the opposite cell to the first cell, in cube values. -/
def diagonal (v h : ℚ) : ℚ := h*(1-v)/((h-1)*(1-h*v))

/-- The two scales producing a given diagonal value are paired by h ↦ 1/(v*h). -/
theorem equal_diagonal_iff {v h H : ℚ} (v1 : v ≠ 1)
    (h1 : h ≠ 1) (H1 : H ≠ 1) (hv : 1-h*v ≠ 0) (Hv : 1-H*v ≠ 0) :
    diagonal v h = diagonal v H ↔ h=H ∨ v*h*H=1 := by
  unfold diagonal
  rw [div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr h1) hv)
    (mul_ne_zero (sub_ne_zero.mpr H1) Hv)]
  have fac : h*(1-v)*((H-1)*(1-H*v))-H*(1-v)*((h-1)*(1-h*v)) =
      (1-v)*(h-H)*(v*h*H-1) := by ring
  rw [← sub_eq_zero,fac,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]
  tauto

/-- Two distinct column parameters identify the same rational scale uniquely. -/
theorem recover_scale {v w h H : ℚ} (ord : 0<v ∧ v<w ∧ w<1)
    (a : InRange v w h) (b : InRange v w H)
    (sv : diagonal v h=diagonal v H) (sw : diagonal w h=diagonal w H) : h=H := by
  obtain ⟨vp,vw,w1⟩ := ord
  have wp := vp.trans vw
  have ne {x q : ℚ} (xp : 0<x) (hq : q<1/x) :
      1-q*x ≠ 0 := (sub_pos.mpr ((lt_div_iff₀ xp).mp hq)).ne'
  rcases (equal_diagonal_iff (vw.trans w1).ne a.1.ne' b.1.ne'
    (ne vp (lt_min_iff.mp a.2).1) (ne vp (lt_min_iff.mp b.2).1)).mp sv with eq|e
  · exact eq
  rcases (equal_diagonal_iff w1.ne a.1.ne' b.1.ne'
    (ne wp (lt_min_iff.mp a.2).2) (ne wp (lt_min_iff.mp b.2).2)).mp sw with eq|f
  · exact eq
  have hpos : 0<h := lt_trans (by decide : (0:ℚ)<1) a.1
  have Hpos : 0<H := lt_trans (by decide : (0:ℚ)<1) b.1
  have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right vw hpos) Hpos
  linarith

/-- A column on the long row axis supplies an explicit sextic abscissa.
Only a rational-point list for this one curve is needed to recover at most
two candidate scales per abscissa, using equal_diagonal_iff. -/
theorem corner_sextic {v h : ℚ} (vp : 0<v) (hh : 1<h) (hv : h<1/v)
    (inside : CubeValue (1-v)) (left : CubeValue (1-1/h)) (right : CubeValue (1-h*v)) :
    ∃ z y : ℚ, 0<z ∧ z^3=diagonal v h ∧ Sextic (1/(1-v)-1) z y := by
  have hp : 0<h := by linarith
  have lh : 0<h-1 := sub_pos.mpr hh
  have vh : 0<1-h*v := sub_pos.mpr ((lt_div_iff₀ vp).mp hv)
  have vs : 0<1-v := by
    have := mul_lt_mul_of_pos_right hh vp
    linarith
  have lh' : 0<1-1/h := sub_pos.mpr ((div_lt_one hp).mpr hh)
  obtain ⟨a,ha⟩ := inside
  obtain ⟨b,hb⟩ := left
  obtain ⟨c,hc⟩ := right
  let z := a/(b*c)
  have dz : z^3=diagonal v h := by
    dsimp [z,diagonal]
    rw [div_pow,mul_pow,ha,hb,hc]
    field_simp [hp.ne',lh.ne',vh.ne',lh'.ne'] <;> ring
  have zp : 0<z := by
    have pos : 0<z^3 := dz ▸ div_pos (mul_pos hp vs) (mul_pos lh vh)
    exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using pos)
  refine ⟨z,1/(1-h*v)-h/(h-1),zp,dz,?_⟩
  unfold Sextic
  rw [dz]
  unfold diagonal
  field_simp [vp.ne',hp.ne',lh.ne',vh.ne',vs.ne'] <;> ring

theorem two_corners {k v w h : ℚ} (cond : Conditions k v w h) :
    ∀ x ∈ ({v,w} : Finset ℚ), ∃ z y : ℚ, 0<z ∧ z^3=diagonal x h ∧ Sextic (1/(1-x)-1) z y := by
  obtain ⟨⟨_,_,vp,vw,_⟩,⟨cv,cw,_,_⟩,⟨hh,hvw⟩,⟨left,_,vh,wh⟩⟩ := cond
  intro x mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact corner_sextic vp hh (lt_min_iff.mp hvw).1 cv left vh
  · exact corner_sextic (vp.trans vw) hh (lt_min_iff.mp hvw).2 cw left wh

#print axioms equal_diagonal_iff
#print axioms recover_scale
#print axioms corner_sextic
#print axioms two_corners
end OMA.SemiMagicCubes.WholeSquareCornerScale
