import WholeSquareCofactorStepPhase

/-! Bounded integral coefficients cannot cancel all first-order
profiles at two distinct phase centers. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorCenterWeights

open ResearchClaims
open WholeSquareCofactorStepPhase (phase)
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

/-- Row and column cancellations required for all independent
first-order additive perturbations in a phase frame. -/
def Cancels (N w : ℤ) (a : Grid ℤ) : Prop :=
  (∀ i, N ∣ ∑ j, a i j*phase w i j) ∧
    ∀ j, N ∣ ∑ i, a i j*phase w i j

theorem cancels_of_profiles {N w : ℤ} {a : Grid ℤ}
    (h : ∀ u v : Fin 3 → ℤ, N ∣ ∑ i, ∑ j, a i j*phase w i j*(u i+v j)) :
    Cancels N w a := by
  constructor
  · intro i
    have e := h (fun k => if k=i then 1 else 0) (fun _ => 0)
    fin_cases i <;> simpa [Fin.sum_univ_three] using e
  · intro j
    have e := h (fun _ => 0) (fun k => if k=j then 1 else 0)
    fin_cases j <;> simpa [Fin.sum_univ_three] using e

private theorem flat_sum_zero {N H a b c : ℤ} (Hpos : 0 < H) (large : 12*H^2 < N)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (d : N ∣ a+b+c) : a+b+c=0 := by
  have ha := abs_le.mp ha
  have hb := abs_le.mp hb
  have hc := abs_le.mp hc
  have small : |a+b+c|≤3*H := abs_le.mpr ⟨by omega,by omega⟩
  by_contra ne
  have le := Int.le_of_dvd (abs_pos.mpr ne) (show N ∣ |a+b+c| from by simpa only [dvd_abs] using d)
  have hH : 1≤H := by omega
  have h := mul_nonneg (show 0≤H-1 by omega) Hpos.le
  nlinarith only [le,small,large,h,hH]

private theorem angled_equal {N H w a b c : ℤ} (large : 12*H^2 < N)
    (hw : N ∣ w^2+w+1) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H)
    (d : N ∣ a+b*w+c*w^2) : a=c ∧ b=c := by
  let u := a-c
  let v := b-c
  have dv : N ∣ u+v*w := by
    have e : u+v*w=(a+b*w+c*w^2)-c*(w^2+w+1) := by dsimp [u,v]; ring
    rw [e]
    exact dvd_sub d (hw.mul_left c)
  have nn : N ∣ u^2-u*v+v^2 := by
    have e : u^2-u*v+v^2 = (u+v*w)*(u-v-v*w)+v^2*(w^2+w+1) := by ring
    rw [e]
    exact dvd_add (dv.mul_right _) (hw.mul_left _)
  have au : |u|≤2*H := by
    obtain ⟨al,ah⟩ := abs_le.mp ha
    obtain ⟨cl,ch⟩ := abs_le.mp hc
    dsimp [u]
    exact abs_le.mpr ⟨by omega,by omega⟩
  have av : |v|≤2*H := by
    obtain ⟨bl,bh⟩ := abs_le.mp hb
    obtain ⟨cl,ch⟩ := abs_le.mp hc
    dsimp [v]
    exact abs_le.mpr ⟨by omega,by omega⟩
  have u2 : u^2≤(2*H)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) au 2
  have v2 : v^2≤(2*H)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) av 2
  have uv : |u*v|≤(2*H)*(2*H) := by
    rw [abs_mul]
    exact mul_le_mul au av (abs_nonneg v) ((abs_nonneg u).trans au)
  have lo : 0≤u^2-u*v+v^2 := by nlinarith only [sq_nonneg (2*u-v),sq_nonneg v]
  have hi : u^2-u*v+v^2≤12*H^2 := by
    nlinarith only [u2,v2,uv,neg_abs_le (u*v)]
  have zero : u^2-u*v+v^2=0 := by
    by_contra ne
    exact (not_le_of_gt (hi.trans_lt large)) (Int.le_of_dvd (lt_of_le_of_ne lo (Ne.symm ne)) nn)
  have vz : v=0 := eq_zero_of_pow_eq_zero (show v^2=0 by
    nlinarith only [zero,sq_nonneg (2*u-v),sq_nonneg v])
  have uz : u=0 := eq_zero_of_pow_eq_zero (show u^2=0 by simpa only [vz,mul_zero,sub_zero,zero_pow (by decide : 2≠0),add_zero] using zero)
  exact ⟨sub_eq_zero.mp uz,sub_eq_zero.mp vz⟩

/-- Below the square-root precision threshold, the only weights
that cancel the first-order profiles are the centered-sum weights. -/
theorem one_center_small {N H w : ℤ} {a : Grid ℤ}
    (Hpos : 0 < H) (large : 12*H^2 < N) (hw : N ∣ w^2+w+1)
    (small : ∀ i j, |a i j|≤H) (h : Cancels N w a) :
    ∃ t : ℤ, ∀ i j, a i j = if (i,j)=((0,0):Cell) then -2*t else t := by
  have r₀ : a 0 0+a 0 1+a 0 2=0 := flat_sum_zero Hpos large (small _ _) (small _ _) (small _ _)
    (by simpa [phase,Fin.sum_univ_three] using h.1 0)
  have r₁ := angled_equal large hw (small 1 0) (small 1 1) (small 1 2)
    (by simpa [phase,Fin.sum_univ_three] using h.1 1)
  have r₂ := angled_equal large hw (small 2 0) (small 2 2) (small 2 1)
    (by simpa [phase,Fin.sum_univ_three,add_assoc,add_left_comm,add_comm] using h.1 2)
  have c₁ := angled_equal large hw (small 0 1) (small 1 1) (small 2 1)
    (by simpa [phase,Fin.sum_univ_three] using h.2 1)
  have c₂ := angled_equal large hw (small 0 2) (small 2 2) (small 1 2)
    (by simpa [phase,Fin.sum_univ_three,add_assoc,add_left_comm,add_comm] using h.2 2)
  refine ⟨a 1 1,fun i j => ?_⟩
  have r₁a := r₁.1
  have r₁b := r₁.2
  have r₂a := r₂.1
  have r₂b := r₂.2
  have c₁a := c₁.1
  have c₁b := c₁.2
  have c₂a := c₂.1
  obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
  all_goals
    obtain rfl | rfl | rfl : j=0 ∨ j=1 ∨ j=2 := by omega
    all_goals norm_num <;> omega

def reindex (a : Grid ℤ) (r c : Equiv.Perm (Fin 3)) : Grid ℤ := fun i j => a (r i) (c j)

private theorem recover {a : Grid ℤ} (r c : Equiv.Perm (Fin 3)) {t : ℤ}
    (h : ∀ i j, reindex a r c i j = if (i,j)=((0,0):Cell) then -2*t else t) :
    ∀ i j, a i j = if (i,j)=(r 0,c 0) then -2*t else t := by
  intro i j
  have e : (r.symm i,c.symm j)=((0,0):Cell) ↔ (i,j)=(r 0,c 0) := by
    constructor
    · intro h
      simpa using congrArg (fun q : Cell => (r q.1,c q.2)) h
    · intro h
      simpa using congrArg (fun q : Cell => (r.symm q.1,c.symm q.2)) h
  simpa only [reindex,Equiv.apply_symm_apply,e] using h (r.symm i) (c.symm j)

/-- A nonzero integer weight vector meeting both independent profile
tests has a coefficient at least on the square-root scale of one modulus. -/
theorem two_centers_small_zero {M N H x y : ℤ} {a : Grid ℤ}
    (Hpos : 0<H) (m : 12*H^2<M) (n : 12*H^2<N)
    (hx : M ∣ x^2+x+1) (hy : N ∣ y^2+y+1) (small : ∀ i j, |a i j|≤H)
    (r c s t : Equiv.Perm (Fin 3)) (different : (r 0,c 0)≠(s 0,t 0))
    (first : Cancels M x (reindex a r c)) (second : Cancels N y (reindex a s t)) :
    a=fun _ _ => 0 := by
  obtain ⟨A,hA⟩ := one_center_small Hpos m hx (fun i j => small (r i) (c j)) first
  obtain ⟨B,hB⟩ := one_center_small Hpos n hy (fun i j => small (s i) (t j)) second
  have ha := recover r c hA
  have hb := recover s t hB
  have other : ∀ u v : Cell, ∃ d : Cell, d≠u ∧ d≠v := by decide
  obtain ⟨d,hd,he⟩ := other (r 0,c 0) (s 0,t 0)
  have Aeq : a d.1 d.2=A := by simpa only [if_neg hd] using ha d.1 d.2
  have Beq : a d.1 d.2=B := by simpa only [if_neg he] using hb d.1 d.2
  have AB : A=B := Aeq.symm.trans Beq
  have ca : a (r 0) (c 0)= -2*A := by simpa using ha (r 0) (c 0)
  have cb : a (r 0) (c 0)=B := by simpa only [if_neg different] using hb (r 0) (c 0)
  have zero : A=0 := by omega
  funext i j
  rw [ha i j,zero]
  split_ifs <;> norm_num

#print axioms cancels_of_profiles
#print axioms one_center_small
#print axioms two_centers_small_zero

end OMA.SemiMagicCubes.WholeSquareCofactorCenterWeights
