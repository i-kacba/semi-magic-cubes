import WholeSquareMixedMinor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! All four mixed differences can be fixed positive integers on real
cube grids of unbounded height. The third row is obtained by varying a
small reciprocal anchor around the two rows (2,9,33) and (15,16,34). -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSpreadReal

open ResearchClaims WholeSquareMixedMinor Filter Set
open scoped Topology

private abbrev E := Fin 5 → ℝ
private abbrev L := E →L[ℝ] ℝ
private noncomputable def coord (i : Fin 5) : L := ContinuousLinearMap.proj i

private noncomputable def pCoef (x : E) : ℝ := 721/3+x 3
private noncomputable def qCoef (x : E) : ℝ := 11736+x 4
private noncomputable def p (x : E) : ℝ := x 0^2*pCoef x
private noncomputable def q (x : E) : ℝ := x 0^2*qCoef x
private def a (x : E) : ℝ := 2+x 1
private def b (x : E) : ℝ := 15+x 2

private def gap (v h : ℝ) : ℝ := (v+h)^3-v^3

private def farGap (r u v : ℝ) : ℝ :=
  3*(v-u)+3*r^3*(v^2-u^2)+r^6*(v^3-u^3)

private noncomputable def F (x : E) : E :=
  ![x 0,
    gap (a x) (7+p x)-farGap (x 0) 0 (pCoef x),
    gap (a x+7+p x) (24+q x)-farGap (x 0) (pCoef x) (pCoef x+qCoef x),
    gap (b x) (1+p x)-farGap (x 0) 0 (pCoef x),
    gap (b x+1+p x) (18+q x)-farGap (x 0) (pCoef x) (pCoef x+qCoef x)]

private noncomputable def jacobian : E →L[ℝ] E :=
  ContinuousLinearMap.pi ![coord 0,
    (231:ℝ) • coord 1-(3:ℝ) • coord 3,
    (3024:ℝ) • coord 1-(3:ℝ) • coord 4,
    (93:ℝ) • coord 2-(3:ℝ) • coord 3,
    (2700:ℝ) • coord 2-(3:ℝ) • coord 4]

private theorem at_zero : F 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [F,gap,farGap,pCoef,qCoef,p,q,a,b,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four]

private theorem coord_deriv (i : Fin 5) :
    HasStrictFDerivAt (fun x : E => x i) (coord i) 0 :=
  hasStrictFDerivAt_apply i 0

private theorem powers_zero (n : ℕ) (hn : 1 < n) :
    HasStrictFDerivAt (fun x : E => x 0^n) (0:L) 0 := by
  have hp := (coord_deriv 0).pow n
  simpa only [Pi.zero_apply,zero_pow (show n-1 ≠ 0 by omega),nsmul_zero,zero_smul] using hp

private theorem thin_deriv {f : E → ℝ} {D : L} (hf : HasStrictFDerivAt f D 0) :
    HasStrictFDerivAt (fun x => x 0^2*f x) (0:L) 0 := by
  simpa using (powers_zero 2 (by decide)).fun_mul hf

private theorem small_term {f : E → ℝ} {D : L} (hf : HasStrictFDerivAt f D 0)
    (n : ℕ) (hn : 1<n) : HasStrictFDerivAt (fun x => x 0^n*f x) (0:L) 0 := by
  simpa only [Pi.zero_apply,zero_pow (show n ≠ 0 by omega),zero_smul,smul_zero,add_zero] using
    (powers_zero n hn).fun_mul hf

private theorem far_deriv {u v : E → ℝ} {U V : L}
    (hu : HasStrictFDerivAt u U 0) (hv : HasStrictFDerivAt v V 0) :
    HasStrictFDerivAt (fun x => farGap (x 0) (u x) (v x)) ((3:ℝ) • (V-U)) 0 := by
  unfold farGap
  have hp := small_term ((hv.pow 2).fun_sub (hu.pow 2)) 3 (by decide)
  have hq := small_term ((hv.pow 3).fun_sub (hu.pow 3)) 6 (by decide)
  simpa only [smul_zero,add_zero,mul_assoc,Pi.sub_apply,Pi.add_apply] using
    (((hv.fun_sub hu).const_mul 3).fun_add (hp.const_mul 3)).fun_add hq

private theorem gap_deriv {v h : E → ℝ} {V H : L}
    (hv : HasStrictFDerivAt v V 0) (hh : HasStrictFDerivAt h H 0) :
    HasStrictFDerivAt (fun x => gap (v x) (h x))
      ((3*(v 0+h 0)^2) • (V+H)-(3*(v 0)^2) • V) 0 := by
  simpa only [gap,nsmul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide,Pi.add_apply,Pi.sub_apply] using
    ((hv.fun_add hh).pow 3).fun_sub (hv.pow 3)

private theorem deriv : HasStrictFDerivAt F jacobian 0 := by
  have ha : HasStrictFDerivAt a (coord 1) 0 := (coord_deriv 1).const_add 2
  have hb : HasStrictFDerivAt b (coord 2) 0 := (coord_deriv 2).const_add 15
  have hP : HasStrictFDerivAt pCoef (coord 3) 0 := (coord_deriv 3).const_add _
  have hQ : HasStrictFDerivAt qCoef (coord 4) 0 := (coord_deriv 4).const_add _
  have hp : HasStrictFDerivAt p 0 0 := thin_deriv hP
  have hq : HasStrictFDerivAt q 0 0 := thin_deriv hQ
  have first := far_deriv (hasStrictFDerivAt_const (0:ℝ) (0:E)) hP
  have second := far_deriv hP (hP.add hQ)
  apply hasStrictFDerivAt_pi''
  intro i
  fin_cases i
  · convert coord_deriv 0 using 1 <;> (ext x; rfl)
  · convert (gap_deriv ha (hp.const_add 7)).fun_sub first using 1 <;> first
    | rfl
    | (ext x; norm_num [F,jacobian,coord,a,p,pCoef,smul_eq_mul]; ring)
  · convert (gap_deriv ((ha.add_const 7).fun_add hp) (hq.const_add 24)).fun_sub second using 1 <;> first
    | rfl
    | (ext x; norm_num [F,jacobian,coord,a,p,q,pCoef,qCoef,smul_eq_mul,Matrix.cons_val_two]; ring)
  · convert (gap_deriv hb (hp.const_add 1)).fun_sub first using 1 <;> first
    | rfl
    | (ext x; norm_num [F,jacobian,coord,b,p,pCoef,smul_eq_mul,Matrix.cons_val_three]; ring)
  · convert (gap_deriv ((hb.add_const 1).fun_add hp) (hq.const_add 18)).fun_sub second using 1 <;> first
    | rfl
    | (ext x; norm_num [F,jacobian,coord,b,p,q,pCoef,qCoef,smul_eq_mul,Matrix.cons_val_four]; ring)

private theorem jacobian_inj : Function.Injective jacobian := by
  intro x y e
  have h (i : Fin 5) := congrFun e i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp [jacobian,coord,smul_eq_mul,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_four] at h0 h1 h2 h3 h4
  have e1 : x 1 = y 1 := by linarith only [h1,h2,h3,h4]
  have e2 : x 2 = y 2 := by linarith only [h1,h2,h3,h4]
  have e3 : x 3 = y 3 := by linarith only [h1,e1]
  have e4 : x 4 = y 4 := by linarith only [h2,e1]
  funext i
  fin_cases i
  · exact h0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

private noncomputable def iso : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective jacobian (LinearMap.ker_eq_bot.mpr jacobian_inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (rfl : Module.finrank ℝ E = Module.finrank ℝ E)).mp jacobian_inj))

private theorem local_lift :
    ∃ f : ℝ → E, Tendsto f (𝓝 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), F (f r) = ![r,0,0,0,0] := by
  have hf : HasStrictFDerivAt F (iso : E →L[ℝ] E) 0 := deriv
  let path (r : ℝ) : E := ![r,0,0,0,0]
  have pc : Continuous path := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have p0 : path 0 = 0 := by
    ext i
    fin_cases i <;> simp [path,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  have pt : Tendsto path (𝓝 (0:ℝ)) (𝓝 (F 0)) := by
    rw [at_zero,← p0]
    exact pc.continuousAt
  refine ⟨fun r => hf.localInverse F iso 0 (path r),?_ ,pt.eventually hf.eventually_right_inverse⟩
  have inv := hf.localInverse_tendsto
  exact inv.comp pt

private noncomputable def raw (x : E) : Grid ℝ :=
  ![![a x,a x+7+p x,a x+7+p x+(24+q x)],
     ![b x,b x+1+p x,b x+1+p x+(18+q x)],
     ![1/x 0,1/x 0+p x,1/x 0+p x+q x]]

private theorem far_value {x : E} (r : x 0 ≠ 0) :
    gap (1/x 0) (p x)=farGap (x 0) 0 (pCoef x) ∧
    gap (1/x 0+p x) (q x)=farGap (x 0) (pCoef x) (pCoef x+qCoef x) := by
  constructor <;> simp only [gap,farGap,p,q] <;> field_simp [r] <;> ring

private theorem cubic_additive {x : E} {r : ℝ} (nz : x 0 ≠ 0)
    (eq : F x = ![r,0,0,0,0]) :
    ∀ i j, raw x i j^3+raw x 0 0^3=raw x i 0^3+raw x 0 j^3 := by
  have f1 : gap (a x) (7+p x)-farGap (x 0) 0 (pCoef x) = 0 := congrFun eq 1
  have f2 : gap (a x+7+p x) (24+q x)-farGap (x 0) (pCoef x) (pCoef x+qCoef x) = 0 :=
    congrFun eq 2
  have f3 : gap (b x) (1+p x)-farGap (x 0) 0 (pCoef x) = 0 := congrFun eq 3
  have f4 : gap (b x+1+p x) (18+q x)-farGap (x 0) (pCoef x) (pCoef x+qCoef x) = 0 :=
    congrFun eq 4
  have ⟨p1,p2⟩ := far_value nz
  simp only [← p1,← p2,gap,one_div,inv_pow,add_assoc] at f1 f2 f3 f4
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [raw,Matrix.cons_val_two,add_assoc] <;> linarith only [f1,f2,f3,f4]

private theorem sorted_raw {x : E} {r : ℝ} (eq : F x = ![r,0,0,0,0])
    (ap : a x ∈ Ioo (7/4) (9/4)) (bp : b x ∈ Ioo (59/4) (61/4))
    (hp : 0 < p x) (hq : 0 < q x) (thin : p x+q x<1) (far : 40<1/x 0)
    (xp : 0 < x 0) : SortedRootGrid (raw x) := by
  have one : a x < a x+7+p x := by linarith only [hp]
  have two : a x+7+p x < b x := by linarith only [thin,hq,ap.2,bp.1]
  have three : b x < b x+1+p x := by linarith only [hp]
  have four : b x+1+p x < a x+7+p x+(24+q x) := by linarith only [hq,ap.1,bp.2]
  have five : a x+7+p x+(24+q x) < b x+1+p x+(18+q x) := by
    linarith only [ap.2,bp.1]
  have six : b x+1+p x+(18+q x) < 1/x 0 := by linarith only [far,bp.2,thin]
  have seven : 1/x 0 < 1/x 0+p x := by linarith only [hp]
  have eight : 1/x 0+p x < 1/x 0+p x+q x := by linarith only [hq]
  simp only [one_div] at far six seven eight
  refine ⟨?_,?_,?_,?_,cubic_additive xp.ne' eq⟩
  · intro i k j l h
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [raw,Matrix.cons_val_two] at h ⊢ <;>
      linarith only [h,one,two,three,four,five,six,seven,eight]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [raw,Matrix.cons_val_two] <;>
      linarith only [xp,ap.1,one,two,three,four,five,six,seven,eight]
  · intro i j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at h <;>
      simp [raw,Matrix.cons_val_two] <;> linarith only [one,two,three,four,five,six,seven,eight]
  · intro j i k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at h <;>
      simp [raw,Matrix.cons_val_two] <;> linarith only [one,two,three,four,five,six,seven,eight]

private theorem scale_six {g : Grid ℝ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => 6*g i j) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    exact hg.1 (mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0) e)
  · intro i j
    exact mul_pos (by norm_num) (hg.2.1 i j)
  · intro i j k h
    exact mul_lt_mul_of_pos_left (hg.2.2.1 i h) (by norm_num)
  · intro j i k h
    exact mul_lt_mul_of_pos_left (hg.2.2.2.1 j h) (by norm_num)
  · intro i j
    simp only [mul_pow,← mul_add]
    rw [hg.2.2.2.2 i j]

/-- Every height bound fails for positive sorted real cube grids with these
four fixed positive mixed integers, all divisible by six. -/
theorem fixed_mixed_unbounded (M : ℝ) :
    ∃ g : Grid ℝ, SortedRootGrid g ∧
      m g 0 0=36 ∧ m g 0 1=36 ∧ m g 1 0=6 ∧ m g 1 1=108 ∧
      M<g 2 2 ∧ 0<g 2 2-g 2 0 ∧ g 2 2-g 2 0<1 := by
  obtain ⟨f,tf,he⟩ := local_lift
  have obs {h : E → ℝ} (hc : Continuous h) {s t : ℝ} (hst : h 0 ∈ Ioo s t) :
      ∀ᶠ r in 𝓝 (0:ℝ), h (f r) ∈ Ioo s t :=
    (hc.continuousAt.tendsto.comp tf).eventually (Ioo_mem_nhds hst.1 hst.2)
  have plus {h : E → ℝ} (hc : Continuous h) (hh : 0<h 0) :
      ∀ᶠ r in 𝓝 (0:ℝ), 0<h (f r) :=
    (hc.continuousAt.tendsto.comp tf).eventually (Ioi_mem_nhds hh)
  have al := obs (h:=a) (by unfold a; fun_prop) (s:=7/4) (t:=9/4) (by norm_num [a])
  have bl := obs (h:=b) (by unfold b; fun_prop) (s:=59/4) (t:=61/4) (by norm_num [b])
  have pl := plus (h:=pCoef) (by unfold pCoef; fun_prop) (by norm_num [pCoef])
  have ql := plus (h:=qCoef) (by unfold qCoef; fun_prop) (by norm_num [qCoef])
  have thin : ∀ᶠ r in 𝓝 (0:ℝ), p (f r)+q (f r)<1/6 := by
    have c : Continuous (fun x => p x+q x) := by unfold p q pCoef qCoef; fun_prop
    exact (c.continuousAt.tendsto.comp tf).eventually (Iio_mem_nhds (by norm_num [p,q]))
  let B := max (40:ℝ) M
  have bp : 0<B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ltN : ∀ᶠ r in 𝓝 (0:ℝ), r<1/B := Iio_mem_nhds (one_div_pos.mpr bp)
  have lt : ∀ᶠ r in 𝓝[>] (0:ℝ), r<1/B := ltN.filter_mono nhdsWithin_le_nhds
  have rt : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
  have ob : ∀ᶠ r in 𝓝[>] (0:ℝ),
      0<r ∧ r<1/B ∧ F (f r) = ![r,0,0,0,0] ∧ a (f r) ∈ Ioo (7/4) (9/4) ∧
      b (f r) ∈ Ioo (59/4) (61/4) ∧ 0<pCoef (f r) ∧ 0<qCoef (f r) ∧
      p (f r)+q (f r)<1/6 := by
    filter_upwards [rt,lt,he.filter_mono nhdsWithin_le_nhds,al.filter_mono nhdsWithin_le_nhds,
      bl.filter_mono nhdsWithin_le_nhds,pl.filter_mono nhdsWithin_le_nhds,
      ql.filter_mono nhdsWithin_le_nhds,thin.filter_mono nhdsWithin_le_nhds] with r hr hs hF ha hb hp hq ht
    exact ⟨hr,hs,hF,ha,hb,hp,hq,ht⟩
  obtain ⟨r,hr,hs,hF,ha,hb,hp,hq,ht⟩ := ob.exists
  let x := f r
  have x0 : x 0=r := by simpa [F,x] using congrFun hF 0
  have xp : 0<x 0 := x0.symm ▸ hr
  have ppos : 0<p x := mul_pos (sq_pos_of_pos xp) hp
  have qpos : 0<q x := mul_pos (sq_pos_of_pos xp) hq
  have high : B<1/x 0 := by
    rw [x0]
    exact (lt_div_iff₀ hr).2 (by linarith only [(lt_div_iff₀ bp).mp hs])
  have forty : 40<1/x 0 := (le_max_left _ _).trans_lt high
  have mh : M<1/x 0 := (le_max_right _ _).trans_lt high
  let g : Grid ℝ := fun i j => 6*raw x i j
  refine ⟨g,scale_six (sorted_raw hF ha hb ppos qpos (by linarith only [ht]) forty xp),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simp [g,m,raw]
    ring
  · simp [g,m,raw,Matrix.cons_val_two]
    ring
  · simp [g,m,raw,Matrix.cons_val_two]
    ring
  · simp [g,m,raw,Matrix.cons_val_two]
    ring
  · change M<6*(1/x 0+p x+q x)
    linarith only [mh,forty,ppos,qpos]
  · change 0<6*(1/x 0+p x+q x)-6*(1/x 0)
    linarith only [ppos,qpos]
  · change 6*(1/x 0+p x+q x)-6*(1/x 0)<1
    linarith only [ht]

#print axioms fixed_mixed_unbounded

end OMA.SemiMagicCubes.WholeSquareTransversalSpreadReal
