import WitnessFixedDiagonalGapRatio

/-! The marked 2-torsion translate exchanges disjoint positive windows. -/

namespace OMA.WitnessFixedDiagonalGapRatio

theorem torsion_product {h : ℚ} {p q : Point} (hn : 1-h^2≠0)
    (hc : c h p.1≠0) (hp : OnCurve h p)
    (ht : add h (some p) (some (torsion h))=some q) :
    c h p.1*c h q.1=h^2+(1-h^2)^2/3 := by
  rcases p with ⟨u,v⟩
  have hd : u-h^2/(1-h^2)=c h u/(1-h^2) := by
    unfold c
    field_simp [hn]
  have hne : u≠h^2/(1-h^2) := by
    intro he
    rw [sub_eq_zero.mpr he] at hd
    exact (div_ne_zero hc hn) hd.symm
  let m := (0-v)/(h^2/(1-h^2)-u)
  have hu : q.1=(m^2-a₂ h)/a₃ h-u-h^2/(1-h^2) := by
    simp [add,torsion,hne] at ht
    simpa [m] using (congrArg Prod.fst ht).symm
  have hm : m=(1-h^2)*v/c h u := by
    dsimp [m]
    have he : h^2/(1-h^2)-u= -(c h u/(1-h^2)) := by linear_combination -hd
    rw [he]
    field_simp [hc,hn]
    ring
  have hq : c h q.1=m^2/9-1-(1-h^2)*u := by
    rw [hu]
    unfold c a₂ a₃
    field_simp [hn]
    ring
  have hv : v^2=3*c h u*(3*u^2+3*u+1) := hp
  calc
    c h u*c h q.1=(1-h^2)^2*(u^2+u+1/3)-c h u*(1+(1-h^2)*u) := by
      rw [hq,hm,div_pow,mul_pow,hv]
      field_simp [hc]
      ring
    _ = h^2+(1-h^2)^2/3 := by unfold c; ring

theorem window_c_gt_one {h : ℚ} {p : Point} (hp : OnCurve h p)
    (hc : c h p.1≠0) (hw : physicalWindow (decode h p)) : 1<c h p.1 := by
  let g := decode h p
  have hu0 : 0<1/p.1 := by
    have he : 1<1+1/p.1 := hw.2.2.1
    linarith
  have hu : 0<p.1 := one_div_pos.mp hu0
  have hV : p.2^2=3*c h p.1*(3*p.1^2+3*p.1+1) := hp
  have hC : 0<c h p.1 := by
    by_contra! hbad
    have hneg : c h p.1<0 := lt_of_le_of_ne hbad hc
    have hterm : 0<3*p.1^2+3*p.1+1 := by positivity
    have e := mul_neg_of_neg_of_pos hneg hterm
    nlinarith only [sq_nonneg p.2,hV,e]
  have ht : g.t^2<1 := by
    have t0 : 0<g.t := hw.1
    have t1 : g.t<1 := hw.2.1
    simpa using pow_lt_pow_left₀ t1 t0.le (by decide : 2≠0)
  have hEq : 3*c h p.1*g.t^2=(3*p.1^2+3*p.1+1)/p.1^2 := by
    dsimp [g,decode]
    rw [sq_abs,div_pow,hV]
    field_simp [hu.ne',hc]
  have hl : 3<(3*p.1^2+3*p.1+1)/p.1^2 := by
    apply (lt_div_iff₀ (pow_pos hu 2)).mpr
    linarith
  have he := mul_lt_mul_of_pos_left ht (mul_pos (by norm_num : (0:ℚ)<3) hC)
  linarith

theorem disjoint_torsion_windows {h : ℚ} {p q : Point} (h₀ : 0<h) (h₁ : h<1)
    (hp : OnCurve h p) (hq : OnCurve h q) (hc : c h p.1≠0) (hd : c h q.1≠0)
    (ht : add h (some p) (some (torsion h))=some q) :
    ¬ (physicalWindow (decode h p) ∧ physicalWindow (decode h q)) := by
  rintro ⟨hwa,hwb⟩
  have hs : h^2<1 := by simpa using pow_lt_pow_left₀ h₁ h₀.le (by decide : 2≠0)
  have ha := window_c_gt_one hp hc hwa
  have hb := window_c_gt_one hq hd hwb
  have hm := torsion_product (sub_pos.mpr hs).ne' hc hp ht
  have hstep : c h p.1<c h p.1*c h q.1 := by
    simpa using mul_lt_mul_of_pos_left hb (show 0<c h p.1 by linarith)
  have hprod := ha.trans hstep
  have e := mul_pos (sub_pos.mpr hs) (pow_pos h₀ 2)
  nlinarith only [hm,hprod,e,hs]

end OMA.WitnessFixedDiagonalGapRatio

#print axioms OMA.WitnessFixedDiagonalGapRatio.torsion_product
#print axioms OMA.WitnessFixedDiagonalGapRatio.window_c_gt_one
#print axioms OMA.WitnessFixedDiagonalGapRatio.disjoint_torsion_windows
