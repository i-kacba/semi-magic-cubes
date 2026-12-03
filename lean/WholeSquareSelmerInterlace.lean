import SlopeQuarticReverseArithmetic

/-! The resultant has constant sign on the connected physical chamber.
A single rational interior value fixes its sign. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerInterlace
open SlopeQuarticReverse Set

theorem chamber_nonzero {q r : ℝ} (q0 : 0<q) (qr : q<r) (r1 : r<1) (win : r^3<q) :
    (mixed q r)^2-4*radSq q*radSq r≠0 := by
  intro zero
  have rad (x : ℝ) (x0 : 0<x) (x1 : x<1) : 0<radSq x := by
    have n : 0<x^2-x+1 := by nlinarith only [sq_nonneg (x-1/2)]
    unfold radSq
    positivity
  have sq := Real.sq_sqrt (rad q q0 (qr.trans r1)).le
  have sr := Real.sq_sqrt (rad r (q0.trans qr) r1).le
  have z := pair_resultant q r _ _ sq sr
  rw [zero] at z
  have deny (l : ℝ) (a : pencil q l=0) (b : pencil r l=0) : False := by
    have ln : l≠0 := by
      rintro rfl
      exact (pow_ne_zero 4 q0.ne') (by simpa [pencil] using a)
    have root (s : ℝ) (h : pencil s l=0) : D (1/l) s=0 := by
      have e := inverse_disc (q:=s) ln
      rw [h,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ln)
    have p := root q a
    obtain ⟨low,high⟩ := common_branch q0 qr r1 p (root r b)
    have pos := zero_lt_one.trans (root_gt_one q0 (qr.trans r1) p)
    exact (high.trans ((mul_lt_mul_of_pos_left win pos).trans low)).false
  rcases mul_eq_zero.mp z with a|b
  · exact deny _ (by rw [pencil_center,sub_sub_cancel_left,neg_sq,sq,sub_self]) a
  · exact deny _ (by rw [pencil_center,add_sub_cancel_left,sq,sub_self]) b

theorem negative_resultant {q r : ℝ} (q0 : 0<q) (qr : q<r) (r1 : r<1) (win : r^3<q) :
    (mixed q r)^2-4*radSq q*radSq r<0 := by
  let S := (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1)
  let qAt (x : ℝ × ℝ) := x.1^3+x.2*(x.1-x.1^3)
  let f (x : ℝ × ℝ) := (mixed (qAt x) x.1)^2-4*radSq (qAt x)*radSq x.1
  have pc : IsPreconnected S := isPreconnected_Ioo.prod isPreconnected_Ioo
  have cf : Continuous f := by dsimp [f,qAt,mixed,SlopeQuarticReverse.center,coeff,radSq]; fun_prop
  have nz (x : ℝ × ℝ) (hx : x∈S) : f x≠0 := by
    obtain ⟨⟨rp,r1'⟩,⟨wp,w1⟩⟩ := hx
    have small : x.1^3<x.1 := by
      simpa using pow_lt_pow_right_of_lt_one₀ rp r1' (by decide : 1<3)
    have low : x.1^3<qAt x := lt_add_of_pos_right _ (mul_pos wp (sub_pos.mpr small))
    have cap := mul_lt_mul_of_pos_right w1 (sub_pos.mpr small)
    have high : qAt x<x.1 := by dsimp [qAt]; linarith
    exact chamber_nonzero ((pow_pos rp 3).trans low) high r1' low
  let sample : ℝ × ℝ := (1/2,1/2)
  have ss : sample∈S := by norm_num [S,sample,Set.mem_prod]
  have neg : f sample<0 := by norm_num [f,qAt,sample,mixed,SlopeQuarticReverse.center,coeff,radSq]
  have gap := sub_pos.mpr (win.trans qr)
  let w := (q-r^3)/(r-r^3)
  have key : (r,w)∈S := ⟨⟨q0.trans qr,r1⟩,div_pos (sub_pos.mpr win) gap,
    (div_lt_one gap).mpr (by linarith)⟩
  have atKey : qAt (r,w)=q := by dsimp [qAt,w]; rw [div_mul_cancel₀ _ gap.ne']; ring
  suffices h : f (r,w)<0 by simpa only [f,atKey] using h
  by_contra! h
  obtain ⟨x,hx,e⟩ := pc.intermediate_value ss key cf.continuousOn (show 0∈Icc (f sample) (f (r,w)) from ⟨neg.le,h⟩)
  exact nz x hx e

#print axioms chamber_nonzero
#print axioms negative_resultant
end OMA.SemiMagicCubes.WholeSquareSelmerInterlace

