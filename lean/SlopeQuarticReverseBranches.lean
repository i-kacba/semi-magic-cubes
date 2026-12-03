import SlopeQuarticFibers
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Branches of the slope quartic in the reverse direction, with the slope fixed. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverse

def D {R : Type*} [CommRing R] (k q : R) : R :=
  12*k*q*(1-q)^2-3*(1-k*q^2)^2

theorem disc_eq (k q : ℚ) : RowSlopeSquare.disc 1 k q 1 = D k q := by
  unfold RowSlopeSquare.disc D
  ring

theorem quartic_shape {R : Type*} [CommRing R] (k q : R) :
    D k q=3*((k-1)-k*(1-q)^4-k*(k-1)*q^4) := by unfold D; ring

theorem window_shape {R : Type*} [CommRing R] (k q : R) :
    D k q=(3*(k*q^2-1))^2+12*(k*q-1)*(1-k*q^3) := by unfold D; ring

def coeff {R : Type*} [CommRing R] (q : R) : R := 2-3*q+2*q^2

theorem completed_square {R : Type*} [CommRing R] (k q : R) :
    3*((k*q^3-coeff q)^2-(2*(1-q))^2*(q^2-q+1)) = -q^2*D k q := by
  unfold D coeff
  ring

theorem rational_branch_iff {q : ℚ} (hq : 0<q) (h1 : q<1) :
    (∃ k : ℚ, D k q=0) ↔ ∃ z : ℚ, z^2=q^2-q+1 := by
  have d : 2*(1-q) ≠ 0 := (mul_pos (by norm_num) (sub_pos.mpr h1)).ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k*q^3-coeff q)/(2*(1-q)),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ d)]
    have H := completed_square k q
    rw [hk,mul_zero] at H
    linarith only [H]
  · rintro ⟨z,hz⟩
    let k := (coeff q+2*(1-q)*z)/q^3
    refine ⟨k,?_⟩
    have U : k*q^3-coeff q=2*(1-q)*z := by
      dsimp [k]; rw [div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]; ring
    have H := completed_square k q
    rw [U,mul_pow,hz,sub_self,mul_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hq.ne'))

theorem norm_param_identity (a q : ℚ) :
    (1-a*q)^2-(q^2-q+1)=q*((1-2*a)-(1-a^2)*q) := by ring

theorem chord {k x z a b : ℝ} (hk : 1<k) (hxz : x≠z)
    (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    a*D k x+b*D k z < D k (a*x+b*z) := by
  have cf : StrictConvexOn ℝ Set.univ (fun x : ℝ => x^4) :=
    Even.strictConvexOn_pow (by decide : Even 4) (by decide)
  have h := cf.2 (Set.mem_univ x) (Set.mem_univ z) hxz ha hb hab
  have h' := cf.2 (Set.mem_univ (1-x)) (Set.mem_univ (1-z))
    (show 1-x≠1-z by intro e; exact hxz (by linarith)) ha hb hab
  simp only [smul_eq_mul] at h h'
  rw [show a*(1-x)+b*(1-z)=1-(a*x+b*z) by linear_combination hab] at h'
  apply sub_pos.mp
  calc
    0 < 3*(k*(a*(1-x)^4+b*(1-z)^4-(1-(a*x+b*z))^4)+
        k*(k-1)*(a*x^4+b*z^4-(a*x+b*z)^4)) := by positivity
    _ = D k (a*x+b*z)-(a*D k x+b*D k z) := by
      rw [quartic_shape,quartic_shape,quartic_shape]
      linear_combination 3*(k-1)*hab

private theorem between_pos {k x y z : ℝ} (hk : 1<k) (xy : x<y) (yz : y<z)
    (dx : 0≤D k x) (dz : 0≤D k z) : 0<D k y := by
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have zx := sub_pos.mpr (xy.trans yz)
  have ap : 0<a := div_pos (sub_pos.mpr yz) zx
  have bp : 0<b := div_pos (sub_pos.mpr xy) zx
  have sum : a+b=1 := by dsimp [a,b]; field_simp [zx.ne']; ring
  have same : a*x+b*z=y := by dsimp [a,b]; field_simp [zx.ne']; ring
  have H := chord hk (xy.trans yz).ne ap bp sum
  rw [same] at H
  exact (add_nonneg (mul_nonneg ap.le dx) (mul_nonneg bp.le dz)).trans_lt H

theorem root_gt_one {k q : ℝ} (hq : 0<q) (h1 : q<1) (root : D k q=0) : 1<k := by
  have kp : 0 < k := by
    by_contra! h
    have s : 0<1-k*q^2 := sub_pos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg q)).trans_lt zero_lt_one)
    have u := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : 12*k≤0) hq.le) (sq_nonneg (1-q))
    unfold D at root
    linarith only [root,u,pow_pos s 2]
  by_contra! h
  have q4 : q^4<1 := by
    simpa using pow_lt_pow_left₀ h1 hq.le (by decide : 4 ≠ 0)
  have b : 0 < 1-k*q^4 := sub_pos.mpr (calc
    k*q^4 ≤ 1*q^4 := mul_le_mul_of_nonneg_right h (pow_nonneg hq.le 4)
    _ < 1 := by simpa using q4)
  rw [quartic_shape] at root
  have eq : (k-1)*(1-k*q^4)-k*(1-q)^4=0 := by linear_combination root/3
  have u := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) b.le
  have v := mul_pos kp (pow_pos (sub_pos.mpr h1) 4)
  linarith only [eq,u,v]

theorem outside_window {k q : ℝ} (hq : 0<q) (h1 : q<1) (root : D k q=0) :
    k*q<1 ∨ 1<k*q^3 := by
  by_contra! h
  have w := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
  rw [window_shape] at root
  have ns := sq_nonneg (3*(k*q^2-1))
  have bl : (3*(k*q^2-1))^2=0 := by nlinarith only [root,w,ns]
  have eq : k*q^2=1 := by have := sq_eq_zero_iff.mp bl; linarith
  have kp : 0<k := by
    by_contra! kn
    exact (by linarith only [mul_nonpos_of_nonpos_of_nonneg kn (sq_nonneg q),eq] : False)
  have lq : q^2<q := by nlinarith only [mul_pos hq (sub_pos.mpr h1)]
  have lq' : q^3<q^2 := by nlinarith only [mul_pos (pow_pos hq 2) (sub_pos.mpr h1)]
  have a : 0<k*q-1 := by linarith only [mul_lt_mul_of_pos_left lq kp,eq]
  have b : 0<1-k*q^3 := by linarith only [mul_lt_mul_of_pos_left lq' kp,eq]
  nlinarith only [root,ns,mul_pos a b]

private theorem at_anchor {k : ℝ} (hk : 1<k) : 0<D k (1/k) := by
  have kp : 0<k := zero_lt_one.trans hk
  have e : k*(1/k)=1 := by field_simp [kp.ne']
  have f : k*(1/k)^2=1/k := by field_simp [kp.ne']
  rw [window_shape,e,f,sub_self,mul_zero,zero_mul,add_zero]
  have h : 0<1-1/k := sub_pos.mpr ((div_lt_one kp).mpr hk)
  have p := mul_pos (show (0:ℝ)<3 by norm_num) h
  nlinarith only [pow_pos p 2]

/-- Every collision is the lower branch of the smaller slope and the upper
branch of the larger one. Their positive row windows are then disjoint. -/
theorem common_branch {q r k : ℝ} (hq : 0<q) (qr : q<r) (r1 : r<1)
    (Q : D k q=0) (R : D k r=0) : k*q<1 ∧ 1<k*r^3 := by
  have hk := root_gt_one hq (qr.trans r1) Q
  have kp : 0<k := zero_lt_one.trans hk
  have below {s : ℝ} (h : k*s<1) : s < 1/k := (lt_div_iff₀ kp).mpr (by simpa [mul_comm] using h)
  have above {s : ℝ} (sp : 0<s) (s1 : s<1) (h : 1<k*s^3) : 1/k<s := by
    have sh : s^3<s := by simpa using pow_lt_pow_right_of_lt_one₀ sp s1 (by decide : 1<3)
    exact (div_lt_iff₀ kp).mpr (by simpa [mul_comm] using h.trans (mul_lt_mul_of_pos_left sh kp))
  have anchor := at_anchor hk
  rcases outside_window hq (qr.trans r1) Q with ql|qu
  · rcases outside_window (hq.trans qr) r1 R with rl|ru
    · have h := between_pos hk qr (below rl) (by rw [Q]) anchor.le
      exact False.elim (h.ne' R)
    · exact ⟨ql,ru⟩
  · have a := above hq (qr.trans r1) qu
    have h := between_pos hk a qr anchor.le (by rw [R])
    exact False.elim (h.ne' Q)

theorem compatible_no_collision {q r k c : ℝ} (hq : 0<q) (qr : q<r) (r1 : r<1)
    (low : 1<c*q) (high : c*r^3<1) (Q : D k q=0) (R : D k r=0) : False := by
  obtain ⟨l,u⟩ := common_branch hq qr r1 Q R
  have L := lt_of_mul_lt_mul_right (l.trans low) hq.le
  have U := lt_of_mul_lt_mul_right (high.trans u) (pow_nonneg (hq.trans qr).le 3)
  exact (L.trans U).false

theorem collision_value {q r k : ℝ} (hq : 0<q) (qr : q<r) (r1 : r<1)
    (Q : D k q=0) (R : D k r=0) :
    k = (2*(q*coeff q-r*coeff r))/(q^4-r^4) := by
  have nz : q^4-r^4 ≠ 0 := (sub_neg.mpr (pow_lt_pow_left₀ qr hq.le (by decide : 4≠0))).ne
  have kn : k ≠ 0 := ((zero_lt_one.trans (root_gt_one hq (qr.trans r1) Q))).ne'
  rw [eq_div_iff nz]
  apply mul_left_cancel₀ kn
  unfold D at Q R
  unfold coeff
  linear_combination (R-Q)/3

#print axioms disc_eq
#print axioms quartic_shape
#print axioms rational_branch_iff
#print axioms norm_param_identity
#print axioms chord
#print axioms root_gt_one
#print axioms outside_window
#print axioms common_branch
#print axioms compatible_no_collision
#print axioms collision_value

end OMA.SemiMagicCubes.SlopeQuarticReverse

