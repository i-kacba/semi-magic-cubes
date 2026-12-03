import WholeSquarePartialPencil
import WholeSquareRepeatedPhaseHeight
import WholeSquareCoupledSecants
import WholeSquareDoubleLineCofactorAspect

/-! Two simultaneous mixed-column determinants at a repeated split phase. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedColumnCarrier

open ResearchClaims WholeSquareSplitPhase
open scoped BigOperators
open WholeSquareRectangleContent (blockPair)
open WholeSquarePartialPencil (detRows)

section Ring

variable {R : Type*} [CommRing R]

def w (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]

def A (x u v : Fin 3 → R) : R := detRows u v (fun i => x i*u i)
def B (x u v : Fin 3 → R) : R := detRows u v (fun i => x i*v i)

theorem expand (u v z : Fin 3 → R) :
    detRows u v z = w u v 0*z 0+w u v 1*z 1+w u v 2*z 2 := by
  simp only [detRows,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ring

theorem cancel_columns (x u v : Fin 3 → R) (i : Fin 3) :
    u i*B x u v-v i*A x u v =
      w u v (i+1)*w u v (i+2)*(x (i+1)-x (i+2)) := by
  fin_cases i
  · change u 0*B x u v-v 0*A x u v = w u v 1*w u v 2*(x 1-x 2)
    simp only [A,B,detRows,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  · change u 1*B x u v-v 1*A x u v = w u v 2*w u v 0*(x 2-x 0)
    simp only [A,B,detRows,w,Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  · change u 2*B x u v-v 2*A x u v = w u v 0*w u v 1*(x 0-x 1)
    simp only [A,B,detRows,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons]
    ring

private theorem shifted {x u v : Fin 3 → R} (i : Fin 3) :
    A x u v = w u v i*u i*(x i-x (i+2))+
      w u v (i+1)*u (i+1)*(x (i+1)-x (i+2)) ∧
    B x u v = w u v i*v i*(x i-x (i+2))+
      w u v (i+1)*v (i+1)*(x (i+1)-x (i+2)) := by
  fin_cases i
  · change A x u v = w u v 0*u 0*(x 0-x 2)+w u v 1*u 1*(x 1-x 2) ∧
      B x u v = w u v 0*v 0*(x 0-x 2)+w u v 1*v 1*(x 1-x 2)
    constructor <;> simp only [A,B,detRows,w,Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring
  · change A x u v = w u v 1*u 1*(x 1-x 0)+w u v 2*u 2*(x 2-x 0) ∧
      B x u v = w u v 1*v 1*(x 1-x 0)+w u v 2*v 2*(x 2-x 0)
    constructor <;> simp only [A,B,detRows,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring
  · change A x u v = w u v 2*u 2*(x 2-x 1)+w u v 0*u 0*(x 0-x 1) ∧
      B x u v = w u v 2*v 2*(x 2-x 1)+w u v 0*v 0*(x 0-x 1)
    constructor <;> simp only [A,B,detRows,w,Matrix.cons_val_zero,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

private theorem cyclic_minor (u v : Fin 3 → R) (i : Fin 3) :
    w u v (i+1) = u (i+2)*v i-u i*v (i+2) := by
  fin_cases i <;> rfl

end Ring

private theorem cancel_power {p : ℕ} (hp : p.Prime) {n : ℕ} {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (d : (p : ℤ)^n ∣ b*a) : (p : ℤ)^n ∣ b :=
  ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left.dvd_of_dvd_mul_right d

/-- This holds at every depth, including zero, and only needs the three
stated units. The two entries at the exceptional row need no separate assumption. -/
theorem joint_power_iff {p : ℕ} (hp : p.Prime) (x u v : Fin 3 → ℤ) (i : Fin 3)
    (hj : ¬ (p : ℤ) ∣ w u v (i+1)) (hk : ¬ (p : ℤ) ∣ w u v (i+2))
    (hstep : ¬ (p : ℤ) ∣ x (i+2)-x i) (n : ℕ) :
    ((p : ℤ)^n ∣ A x u v) ∧ ((p : ℤ)^n ∣ B x u v) ↔
      ((p : ℤ)^n ∣ w u v i) ∧ ((p : ℤ)^n ∣ x (i+1)-x (i+2)) := by
  obtain ⟨eqA,eqB⟩ := shifted (x := x) (u := u) (v := v) i
  have dunit : ¬ (p : ℤ) ∣ x i-x (i+2) := by
    rw [show x i-x (i+2) = -(x (i+2)-x i) by ring,dvd_neg]
    exact hstep
  constructor
  · rintro ⟨da,db⟩
    have d := dvd_sub (dvd_mul_of_dvd_right db (u i)) (dvd_mul_of_dvd_right da (v i))
    rw [cancel_columns x u v i, mul_comm (w u v (i+1)*w u v (i+2))] at d
    have cp : ¬ (p : ℤ) ∣ w u v (i+1)*w u v (i+2) :=
      fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim hj hk
    have dx := cancel_power hp cp d
    have du : (p : ℤ)^n ∣ w u v i*u i := by
      apply cancel_power hp dunit
      have h := dvd_sub da (dvd_mul_of_dvd_right dx (w u v (i+1)*u (i+1)))
      simpa only [eqA,add_sub_cancel_right] using h
    have dv : (p : ℤ)^n ∣ w u v i*v i := by
      apply cancel_power hp dunit
      have h := dvd_sub db (dvd_mul_of_dvd_right dx (w u v (i+1)*v (i+1)))
      simpa only [eqB,add_sub_cancel_right] using h
    have prod := dvd_sub (dvd_mul_of_dvd_left dv (u (i+2))) (dvd_mul_of_dvd_left du (v (i+2)))
    have form : w u v i*v i*u (i+2)-w u v i*u i*v (i+2) =
        w u v i*w u v (i+1) := by rw [cyclic_minor]; ring
    rw [form] at prod
    exact ⟨cancel_power hp hj prod,dx⟩
  · rintro ⟨dw,dx⟩
    rw [eqA,eqB]
    exact ⟨dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dw _) _)
      (dvd_mul_of_dvd_right dx _),dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dw _) _)
      (dvd_mul_of_dvd_right dx _)⟩

open WholeSquareRepeatedPhase (crossMinor cross_identity cross_bounds equal_phase_dvd)

def ordinary (g : Grid ℤ) (c : Fin 3) : Fin 3 → ℤ := fun i => g i c
def lower (g : Grid ℤ) (c : Fin 3) : Fin 3 → ℤ := fun i => g i (indexPair (blockPair c)).1
def upper (g : Grid ℤ) (c : Fin 3) : Fin 3 → ℤ := fun i => g i (indexPair (blockPair c)).2

theorem cofactor_sign (g : Grid ℤ) (c i : Fin 3) :
    w (lower g c) (upper g c) i =
      if i=1 then crossMinor g (blockPair i) (blockPair c)
      else -crossMinor g (blockPair i) (blockPair c) := by
  have shape (r s : Fin 3) : crossMinor g r s =
      g (indexPair r).1 (indexPair s).2 * g (indexPair r).2 (indexPair s).1 -
        g (indexPair r).1 (indexPair s).1 * g (indexPair r).2 (indexPair s).2 := by
    unfold crossMinor
    cases (indexPair r) <;> cases (indexPair s) <;> rfl
  simp only [shape]
  fin_cases i
  · change w (lower g c) (upper g c) 0 = if (0 : Fin 3)=1 then _ else _
    rw [if_neg (by decide : (0 : Fin 3) ≠ 1)]
    change lower g c 1*upper g c 2-lower g c 2*upper g c 1 =
      -(upper g c 1*lower g c 2-lower g c 1*upper g c 2)
    ring
  · change w (lower g c) (upper g c) 1 = if (1 : Fin 3)=1 then _ else _
    rw [if_pos rfl]
    change lower g c 2*upper g c 0-lower g c 0*upper g c 2 =
      upper g c 0*lower g c 2-lower g c 0*upper g c 2
    ring
  · change w (lower g c) (upper g c) 2 = if (2 : Fin 3)=1 then _ else _
    rw [if_neg (by decide : (2 : Fin 3) ≠ 1)]
    change lower g c 0*upper g c 1-lower g c 1*upper g c 0 =
      -(upper g c 0*lower g c 1-lower g c 0*upper g c 1)
    ring

private theorem cube_gap_in_column {g : Grid ℤ} (hg : SortedRootGrid g) (s c : Fin 3) :
    SixGaps.gap g s = g (indexPair s).2 c^3-g (indexPair s).1 c^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair s).1 (indexPair s).2 0 c]

private theorem step_to_gap {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    (s c : Fin 3) (d : (p : ℤ) ∣ verticalStep g s c) : (p : ℤ) ∣ SixGaps.gap g s := by
  rw [cube_gap_in_column hg s c,← CompatibleGap.sub_mul_q]
  exact dvd_mul_of_dvd_left d _

/-- The unit requirements follow from the other five cube gaps, via the
rectangle product identity, independent of any local root branch. -/
theorem actual_units {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    (c i : Fin 3) (h : SingleRowCollision p g (blockPair i)) :
    let x := ordinary g c
    let u := lower g c
    let v := upper g c
    (¬ (p : ℤ) ∣ w u v (i+1)) ∧ (¬ (p : ℤ) ∣ w u v (i+2)) ∧
      ¬ (p : ℤ) ∣ x (i+2)-x i := by
  have bj : i+1 ≠ i := by fin_cases i <;> decide
  have bk : i+2 ≠ i := by fin_cases i <;> decide
  have ib : Function.Injective blockPair := by decide
  have ex (j : Fin 3) (hj : j ≠ i) : ¬ (p : ℤ) ∣ w (lower g c) (upper g c) j := by
    intro d
    rw [cofactor_sign] at d
    have m : (p : ℤ) ∣ crossMinor g (blockPair j) (blockPair c) := by
      split at d
      · exact d
      · exact dvd_neg.mp d
    have eq := cross_identity hg (blockPair j) (blockPair c)
    have bad : (p : ℤ) ∣ SixGaps.gap g (blockPair j)*
        SixGaps.gap (SixGaps.transpose g) (blockPair c) := by
      rw [← eq]
      exact dvd_mul_of_dvd_left m _
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd bad).elim
      (h.2.1 _ (ib.ne hj)) (h.2.2 _)
  refine ⟨ex _ bj,ex _ bk,?_⟩
  intro d
  have nd := h.2.1 (blockPair (i+1)) (ib.ne bj)
  apply nd
  apply step_to_gap hg _ c
  fin_cases i
  · exact d
  · change (p : ℤ) ∣ g 1 c-g 0 c
    change (p : ℤ) ∣ g 0 c-g 1 c at d
    simpa only [neg_sub] using dvd_neg.mpr d
  · change (p : ℤ) ∣ g 2 c-g 1 c
    change (p : ℤ) ∣ g 1 c-g 2 c at d
    simpa only [neg_sub] using dvd_neg.mpr d

theorem actual_joint_power {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (c i : Fin 3) (h : SingleRowCollision p g (blockPair i))
    (trivial : (p : ℤ) ∣ verticalStep g (blockPair i) c)
    (repeatPhase : ratio p g (blockPair i) (indexPair (blockPair c)).1 =
      ratio p g (blockPair i) (indexPair (blockPair c)).2) :
    let n := padicValInt p (SixGaps.gap g (blockPair i))
    let x := ordinary g c
    let u := lower g c
    let v := upper g c
    ((p : ℤ)^n ∣ A x u v) ∧ ((p : ℤ)^n ∣ B x u v) := by
  obtain ⟨hj,hk,hx⟩ := actual_units hp.out hg c i h
  refine (joint_power_iff hp.out _ _ _ i hj hk hx _).2 ⟨?_,?_⟩
  · rw [cofactor_sign]
    have d := equal_phase_dvd hp3 hg hu (blockPair i) (blockPair c) repeatPhase
    split
    · exact d
    · exact dvd_neg.mpr d
  · have d := gap_power_dvd_step hp3 hg (blockPair i) c (hu _ _) trivial
    fin_cases i
    · change _ ∣ g 1 c-g 2 c
      change _ ∣ g 2 c-g 1 c at d
      simpa only [neg_sub] using dvd_neg.mpr d
    · exact d
    · change _ ∣ g 0 c-g 1 c
      change _ ∣ g 1 c-g 0 c at d
      simpa only [neg_sub] using dvd_neg.mpr d


def content (g : Grid ℤ) (c : Fin 3) : ℤ :=
  Int.gcd (A (ordinary g c) (lower g c) (upper g c))
    (B (ordinary g c) (lower g c) (upper g c))

/-- The two determinants cannot vanish together on a sorted root grid. -/
theorem nonzero {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    A (ordinary g c) (lower g c) (upper g c) ≠ 0 ∨
      B (ordinary g c) (lower g c) (upper g c) ≠ 0 := by
  by_contra! h
  have e := cancel_columns (ordinary g c) (lower g c) (upper g c) 1
  change _ = w (lower g c) (upper g c) 2*w (lower g c) (upper g c) 0*
    (g 2 c-g 0 c) at e
  rw [h.1,h.2,mul_zero,mul_zero,sub_zero,cofactor_sign,cofactor_sign] at e
  have p := mul_pos (mul_pos (cross_bounds hg (blockPair 2) (blockPair c)).1
      (cross_bounds hg (blockPair 0) (blockPair c)).1)
    (sub_pos.mpr (hg.2.2.2.1 c (by decide : (0 : Fin 3) < 2)))
  simp only [show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
    if_false, neg_mul_neg] at e
  exact p.ne' e.symm

theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) : 0 < content g c := by
  unfold content
  rcases nonzero hg c with h | h
  · exact_mod_cast Int.gcd_pos_of_ne_zero_left _ h
  · exact_mod_cast Int.gcd_pos_of_ne_zero_right _ h

private theorem weighted_bound (x u v z : Fin 3 → ℤ) (hx : StrictMono x)
    (w0 : w u v 0 ≤ 0) (w2 : w u v 2 ≤ 0) (z0 : 0 ≤ z 0) (z2 : 0 ≤ z 2)
    (orth : detRows u v z = 0) :
    |detRows u v (fun i => x i*z i)| ≤ w u v 1*(x 2-x 0)*z 1 := by
  let a := -(w u v 0)*z 0
  let b := -(w u v 2)*z 2
  have ap : 0 ≤ a := mul_nonneg (neg_nonneg.mpr w0) z0
  have bp : 0 ≤ b := mul_nonneg (neg_nonneg.mpr w2) z2
  have hx01 := hx (show (0 : Fin 3)<1 by decide)
  have hx12 := hx (show (1 : Fin 3)<2 by decide)
  rw [expand] at orth
  have sum : a+b = w u v 1*z 1 := by dsimp [a,b]; linarith only [orth]
  have id : detRows u v (fun i => x i*z i) = a*(x 1-x 0)-b*(x 2-x 1) := by
    rw [expand]
    dsimp [a,b]
    linear_combination x 1*orth
  have lo : 0 ≤ a*(x 1-x 0) := mul_nonneg ap (sub_nonneg.mpr hx01.le)
  have hi : 0 ≤ b*(x 2-x 1) := mul_nonneg bp (sub_nonneg.mpr hx12.le)
  have amax := mul_le_mul_of_nonneg_left (show x 1-x 0 ≤ x 2-x 0 by linarith) ap
  have bmax := mul_le_mul_of_nonneg_left (show x 2-x 1 ≤ x 2-x 0 by linarith) bp
  rw [id,show w u v 1*(x 2-x 0)*z 1 = (a+b)*(x 2-x 0) by rw [sum]; ring]
  exact abs_le.mpr ⟨by linarith only [bmax,lo,mul_nonneg ap (sub_nonneg.mpr
      (hx (by decide : (0 : Fin 3)<2)).le)],
    by linarith only [amax,hi,mul_nonneg bp (sub_nonneg.mpr
      (hx (by decide : (0 : Fin 3)<2)).le)]⟩

/-- Height estimates with the exact outer cross minor. The difference
estimate is of use even when either single determinant vanishes. -/
theorem joint_height {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    let x := ordinary g c
    let u := lower g c
    let v := upper g c
    let m := crossMinor g 1 (blockPair c)
    let X := x 2-x 0
    |A x u v| ≤ m*X*u 1 ∧ |B x u v| ≤ m*X*v 1 ∧
      |B x u v-A x u v| ≤ m*X*(v 1-u 1) := by
  let x := ordinary g c
  let u := lower g c
  let v := upper g c
  have hx : StrictMono x := hg.2.2.2.1 c
  have h0 : w u v 0 ≤ 0 := by
    rw [cofactor_sign, if_neg (by decide : (0 : Fin 3) ≠ 1)]
    exact neg_nonpos.mpr (cross_bounds hg _ _).1.le
  have h2 : w u v 2 ≤ 0 := by
    rw [cofactor_sign, if_neg (by decide : (2 : Fin 3) ≠ 1)]
    exact neg_nonpos.mpr (cross_bounds hg _ _).1.le
  have h1 : w u v 1 = crossMinor g 1 (blockPair c) := by
    rw [cofactor_sign, if_pos rfl] <;> rfl
  have ord : (indexPair (blockPair c)).1 < (indexPair (blockPair c)).2 := by
    fin_cases c <;> decide
  have area (z : Fin 3 → ℤ) (hz : ∀ i, 0 ≤ z i) (h : detRows u v z = 0) :
      |detRows u v (fun i => x i*z i)| ≤ crossMinor g 1 (blockPair c)*(x 2-x 0)*z 1 := by
    rw [← h1]
    exact weighted_bound x u v z hx h0 h2 (hz 0) (hz 2) h
  refine ⟨area u (fun i => (hg.2.1 _ _).le) (by unfold detRows; ring),
    area v (fun i => (hg.2.1 _ _).le) (by unfold detRows; ring),?_⟩
  have eq : B x u v-A x u v = detRows u v (fun i => x i*(v i-u i)) := by
    unfold A B detRows
    ring
  rw [eq]
  exact area (fun i => v i-u i) (fun i => sub_nonneg.mpr (hg.2.2.1 i ord).le)
    (by unfold detRows; ring)

open WholeSquareCoupledSecants (ver hor rectangle_mixed_upper)

private theorem column_width {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    g 2 c-g 0 c ≤ ver g := by
  by_cases c₀ : c = 0
  · subst c
    rfl
  have h := mixed_difference_pos (g 0 0) (g 0 c) (g 2 0) (g 2 c)
    (hg.2.1 0 0) (hg.2.2.1 0 (by omega)) (hg.2.2.2.1 0 (by decide))
    (by linarith only [AxialSearch.rectangle hg 0 2 0 c])
  unfold ver
  linarith

private theorem outer_cross_width {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    crossMinor g 1 (blockPair c) < 3*(ver g*hor g) := by
  let j := (indexPair (blockPair c)).1
  let k := (indexPair (blockPair c)).2
  have jk : j < k := by dsimp [j,k]; fin_cases c <;> decide
  let a := g 0 j
  let b := g 0 k
  let c₁ := g 2 j
  let d := g 2 k
  let eta := b+c₁-a-d
  have ap : 0 < a := hg.2.1 _ _
  have ab : a < b := hg.2.2.1 0 jk
  have ac : a < c₁ := hg.2.2.2.1 j (by decide)
  have bd : b < d := hg.2.2.2.1 k (by decide)
  have id : a^3+d^3 = b^3+c₁^3 := by
    dsimp [a,b,c₁,d]
    linarith only [AxialSearch.rectangle hg 0 2 j k]
  have ep : 0 < eta := mixed_difference_pos a b c₁ d ap ab ac id
  have e := rectangle_mixed_upper ap ab ac bd id
  have de : a*eta ≤ d*eta := mul_le_mul_of_nonneg_right (ab.trans bd).le ep.le
  have hc : c₁-a ≤ ver g := column_width hg j
  have hb : b-a ≤ hor g := sub_le_sub
    ((hg.2.2.1 0).monotone (by omega : k ≤ 2))
    ((hg.2.2.1 0).monotone (by omega : 0 ≤ j))
  have h := mul_le_mul hb hc (sub_nonneg.mpr ac.le)
    (sub_nonneg.mpr (hg.2.2.1 0 (by decide : (0 : Fin 3)<2)).le)
  change b*c₁-a*d < _
  change d*eta < 2*((b-a)*(c₁-a)) at e
  rw [show b*c₁-a*d = (b-a)*(c₁-a)+a*eta by dsimp [eta]; ring]
  linarith only [h,e,de]

private theorem content_le_abs {a b : ℤ} (h : a ≠ 0) :
    (Int.gcd a b : ℤ) ≤ |a| := by
  rw [← Int.natCast_natAbs]
  exact Int.le_of_dvd (by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h))
    (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left a b))

theorem content_bound {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    content g c < 3*(ver g)^2*hor g*g 2 2 := by
  let x := ordinary g c
  let u := lower g c
  let v := upper g c
  let M := crossMinor g 1 (blockPair c)
  let X := x 2-x 0
  let Z := g 2 2
  have Mp : 0 < M := (cross_bounds hg _ _).1
  have Xp : 0 < X := sub_pos.mpr (hg.2.2.2.1 c (by decide))
  have Zp : 0 < Z := hg.2.1 _ _
  have hp : 0 < hor g := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have vp : 0 < ver g := sub_pos.mpr (hg.2.2.2.1 0 (by decide))
  have top (i j : Fin 3) : g i j ≤ Z :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  obtain ⟨a,b,_⟩ := joint_height hg c
  have le : content g c ≤ M*X*Z := by
    rcases nonzero hg c with ha | hb
    · exact (content_le_abs ha).trans (a.trans (mul_le_mul_of_nonneg_left (top _ _) (by positivity)))
    · have h := content_le_abs (b := A x u v) hb
      rw [Int.gcd_comm] at h
      exact h.trans (b.trans (mul_le_mul_of_nonneg_left (top _ _) (by positivity)))
  calc
    _ ≤ M*X*Z := le
    _ < (3*(ver g*hor g))*X*Z :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (outer_cross_width hg c) Xp) Zp
    _ ≤ (3*(ver g*hor g))*ver g*Z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (column_width hg c) (by positivity)) Zp.le
    _ = _ := by dsimp [Z]; ring


/-- The selected prime has a single axial collision. At the two complementary
columns it has one common phase, and at column `c` it has the ordinary phase. -/
def Pattern (p : ℕ) [Fact p.Prime] (g : Grid ℤ) (c : Fin 3) : Prop :=
  ∃ i : Fin 3, SingleRowCollision p g (blockPair i) ∧
    ((p : ℤ) ∣ verticalStep g (blockPair i) c) ∧
    ratio p g (blockPair i) (indexPair (blockPair c)).1 =
      ratio p g (blockPair i) (indexPair (blockPair c)).2

/-- Root Vandermonde in the ordinary column. -/
def columnVandermonde (g : Grid ℤ) (c : Fin 3) : ℤ :=
  (g 1 c-g 0 c)*(g 2 c-g 1 c)*(g 2 c-g 0 c)

theorem column_vandermonde_pos {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    0 < columnVandermonde g c :=
  mul_pos (mul_pos (sub_pos.mpr (hg.2.2.2.1 c (by decide : (0 : Fin 3)<1)))
    (sub_pos.mpr (hg.2.2.2.1 c (by decide : (1 : Fin 3)<2))))
    (sub_pos.mpr (hg.2.2.2.1 c (by decide : (0 : Fin 3)<2)))

theorem column_vandermonde_bound {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    4*columnVandermonde g c ≤ (ver g)^3 := by
  let d := g 2 c-g 0 c
  have dp : 0 ≤ d := sub_nonneg.mpr (hg.2.2.2.1 c (by decide : (0 : Fin 3)<2)).le
  have b : 4*(g 1 c-g 0 c)*(g 2 c-g 1 c) ≤ d^2 := by
    dsimp [d]
    nlinarith only [sq_nonneg ((g 1 c-g 0 c)-(g 2 c-g 1 c))]
  calc
    4*columnVandermonde g c = (4*(g 1 c-g 0 c)*(g 2 c-g 1 c))*d := by
      unfold columnVandermonde
      ring
    _ ≤ d^2*d := mul_le_mul_of_nonneg_right b dp
    _ = d^3 := by ring
    _ ≤ (ver g)^3 := pow_le_pow_left₀ dp (column_width hg c) 3

def columnContent (g : Grid ℤ) (c : Fin 3) : ℤ :=
  Int.gcd (content g c) (columnVandermonde g c)

private theorem column_content_pos {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    0 < columnContent g c := by
  unfold columnContent
  exact_mod_cast Int.gcd_pos_of_ne_zero_right (content g c) (column_vandermonde_pos hg c).ne'

private theorem local_content {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (c : Fin 3) (hit : Pattern p g c) :
    (p : ℤ)^padicValInt p N ∣ columnContent g c := by
  obtain ⟨i,h,trivial,rep⟩ := hit
  have e : padicValInt p (SixGaps.gapProduct g) =
      padicValInt p (SixGaps.gap g (blockPair i)) := by
    rw [ResidualGapProduct.val_gapProduct hg, Finset.sum_eq_single (blockPair i)]
    · simp only [fun j => padicValInt.eq_zero_of_not_dvd (h.2.2 j), Finset.sum_const_zero, add_zero]
    · intro j _ hj
      exact padicValInt.eq_zero_of_not_dvd (h.2.1 j hj)
    · simp
  have depth : padicValInt p N ≤ padicValInt p (SixGaps.gap g (blockPair i)) := by
    rw [← e]
    exact ((padicValInt_dvd_iff _ _).mp ((padicValInt_dvd N).trans hN)).resolve_left
      (ResidualGapProduct.gapProduct_pos hg).ne'
  obtain ⟨da,db⟩ := actual_joint_power hp3 hg hu c i h trivial rep
  apply (pow_dvd_pow (p : ℤ) depth).trans
  apply Int.dvd_coe_gcd (Int.dvd_coe_gcd da db)
  have ds := gap_power_dvd_step hp3 hg (blockPair i) c (hu _ _) trivial
  unfold columnVandermonde
  fin_cases i
  · change _ ∣ g 2 c-g 1 c at ds
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ds _) _
  · change _ ∣ g 2 c-g 0 c at ds
    exact dvd_mul_of_dvd_right ds _
  · change _ ∣ g 1 c-g 0 c at ds
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ds _) _


/-- When the ordinary column is fixed, all selected powers fit into one
cubic Vandermonde even if the colliding row pair varies. -/
theorem fixed_column_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (c : Fin 3) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hit : ∀ p (h : p ∈ S), @Pattern p ⟨hp p h⟩ g c) :
    selectedPart N S ∣ columnVandermonde g c := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  have p3 : p ≠ 3 := by have := hs p h; omega
  exact (local_content p3 hg (hu p h) hN c (hit p h)).trans (Int.gcd_dvd_right _ _)

def bothAxes (g : Grid ℤ) : ℤ :=
  (∏ c : Fin 3, columnContent g c)*(∏ c : Fin 3, columnContent (SixGaps.transpose g) c)

/-- The column and axis may depend on the prime. Every selected exponent
of any divisor of the six-gap product is included. -/
theorem aggregate {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (hs : ∀ p ∈ S, p % 3 = 1) (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hit : ∀ p (h : p ∈ S),
      (∃ c, @Pattern p ⟨hp p h⟩ g c) ∨
      (∃ c, @Pattern p ⟨hp p h⟩ (SixGaps.transpose g) c)) :
    selectedPart N S ∣ bothAxes g := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  have p3 : p ≠ 3 := by have := hs p h; omega
  rcases hit p h with ⟨c,hit⟩ | ⟨c,hit⟩
  · exact dvd_mul_of_dvd_left ((local_content p3 hg (hu p h) hN c hit).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))) _
  · have eq : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
    have d := local_content p3 (AxialSearch.transpose_grid hg) (fun i j => hu p h j i)
      (eq.symm ▸ hN) c hit
    exact dvd_mul_of_dvd_right (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))) _

theorem both_axes_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < bothAxes g ∧ bothAxes g < 3^6*(ver g*hor g)^9*(g 2 2)^6 := by
  have pos (f : Grid ℤ) (hf : SortedRootGrid f) :
      0 < ∏ c : Fin 3, columnContent f c := Finset.prod_pos fun c _ => column_content_pos hf c
  have axis (f : Grid ℤ) (hf : SortedRootGrid f) :
      (∏ c : Fin 3, columnContent f c) < (3*(ver f)^2*hor f*f 2 2)^3 := by
    calc
      _ < ∏ _c : Fin 3, 3*(ver f)^2*hor f*f 2 2 :=
        Finset.prod_lt_prod_of_nonempty (fun c _ => column_content_pos hf c)
          (fun c _ => (Int.le_of_dvd (content_pos hf c) (Int.gcd_dvd_left _ _)).trans_lt (content_bound hf c)) Finset.univ_nonempty
      _ = _ := by simp only [Fin.prod_univ_three]; ring
  let t := SixGaps.transpose g
  have ht := AxialSearch.transpose_grid hg
  refine ⟨mul_pos (pos g hg) (pos t ht),?_⟩
  calc
    bothAxes g < (3*(ver g)^2*hor g*g 2 2)^3*(3*(ver t)^2*hor t*t 2 2)^3 :=
      mul_lt_mul'' (axis g hg) (axis t ht) (pos g hg).le (pos t ht).le
    _ = _ := by change _ * (3*(hor g)^2*ver g*g 2 2)^3 = _; ring

/-- The direct integer step bound is also valid when labels vary at every prime. -/
theorem both_axes_step_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    4^6*bothAxes g ≤ (ver g*hor g)^9 := by
  have axis (f : Grid ℤ) (hf : SortedRootGrid f) :
      4^3*(∏ c : Fin 3, columnContent f c) ≤ (ver f)^9 := by
    calc
      _ = ∏ c : Fin 3, 4*columnContent f c := by
        simp only [Fin.prod_univ_three]
        ring
      _ ≤ ∏ _c : Fin 3, (ver f)^3 := Finset.prod_le_prod
        (fun c _ => mul_nonneg (by decide) (column_content_pos hf c).le)
        (fun c _ => (mul_le_mul_of_nonneg_left
          (Int.le_of_dvd (column_vandermonde_pos hf c) (Int.gcd_dvd_right _ _))
          (by decide : (0 : ℤ) ≤ 4)).trans (column_vandermonde_bound hf c))
      _ = _ := by simp only [Fin.prod_univ_three]; ring
  let t := SixGaps.transpose g
  have ht := AxialSearch.transpose_grid hg
  calc
    _ = (4^3*(∏ c : Fin 3, columnContent g c))*(4^3*(∏ c : Fin 3, columnContent t c)) := by
      unfold bothAxes t
      ring
    _ ≤ (ver g)^9*(ver t)^9 := mul_le_mul (axis g hg) (axis t ht)
      (mul_nonneg (by decide) (Finset.prod_nonneg fun c _ => (column_content_pos ht c).le))
      (pow_nonneg (sub_nonneg.mpr (hg.2.2.2.1 0 (by decide : (0 : Fin 3)<2)).le) _)
    _ = _ := by change (ver g)^9*(hor g)^9 = _; ring

theorem after_inert_dvd_gapProduct (g : Grid ℤ) (T : Finset ℕ) :
    WholeSquareDoubleLineCofactorAspect.afterInert g T ∣ SixGaps.gapProduct g := by
  open WholeSquareTwoAgreementResidual WholeSquareMixedVandermonde in
  calc
    _ ∣ cofactor g T := by
      rw [← WholeSquareDoubleLineCofactorAspect.after_inert_factor]
      exact dvd_mul_right _ _
    _ ∣ residual g := by
      unfold cofactor
      exact ⟨_,(Int.ediv_mul_cancel (Int.gcd_dvd_left (residual g) (multiplier g T))).symm⟩
    _ ∣ SixGaps.gapProduct g := ⟨captured g, by simpa only [mul_comm (captured g)] using residual_factor g⟩


/-- The full cofactor cannot be supported on this pattern in a single fixed
ordinary column. Both row pairs and prime depths remain unrestricted. -/
theorem after_inert_not_fixed_column {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {T : Finset ℕ}
    (ht : WholeSquareTwoAgreementResidual.Eligible g T) (c : Fin 3)
    (cover : ∀ (p : ℕ) (hp : p.Prime),
      (p : ℤ) ∣ WholeSquareDoubleLineCofactorAspect.afterInert g T →
      p % 3 = 1 ∧ (∀ i j, ¬ (p : ℤ) ∣ g i j) ∧ @Pattern p ⟨hp⟩ g c) : False := by
  let Q := WholeSquareDoubleLineCofactorAspect.afterInert g T
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 2 2
  have low : Z^88 < Q^27 := WholeSquareDoubleLineCofactorAspect.height_lower_after_inert hg prim ht
  have qp : 0 < Q := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 27)).lt_iff_lt.mp
    (by simpa only [zero_pow (by decide : (27 : ℕ) ≠ 0)] using (pow_pos zp 88).trans low)
  have fact : selectedPart Q Q.natAbs.primeFactors = Q := by
    have f := congrArg (fun m : ℕ => (m : ℤ))
      (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr qp.ne'))
    simp only [Nat.cast_prod,Nat.cast_pow,Int.natAbs_of_nonneg qp.le] at f
    unfold selectedPart
    refine (Finset.prod_congr rfl fun p hp => ?_).trans f.symm
    exact congrArg ((p : ℤ)^ ·) (Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)).symm
  have hp (p : ℕ) (h : p ∈ Q.natAbs.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors h
  have hd (p : ℕ) (h : p ∈ Q.natAbs.primeFactors) : (p : ℤ) ∣ Q := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using (Nat.mem_primeFactors.mp h).2.1
  have dv := fixed_column_dvd hg (after_inert_dvd_gapProduct g T) c Q.natAbs.primeFactors hp
    (fun p h => (cover p (hp p h) (hd p h)).1)
    (fun p h => (cover p (hp p h) (hd p h)).2.1)
    (fun p h => (cover p (hp p h) (hd p h)).2.2)
  change selectedPart Q Q.natAbs.primeFactors ∣ columnVandermonde g c at dv
  rw [fact] at dv
  have qle := Int.le_of_dvd (column_vandermonde_pos hg c) dv
  have vle : ver g ≤ Z := by
    have e := (hg.2.2.1 2).monotone (show (0 : Fin 3) ≤ 2 by decide)
    dsimp [ver,Z]
    linarith only [e,hg.2.1 0 0]
  have vp : 0 ≤ ver g := sub_nonneg.mpr (hg.2.2.2.1 0 (by decide : (0 : Fin 3)<2)).le
  have cap : Q ≤ Z^3 := by
    linarith only [qle,qp,column_vandermonde_bound hg c,pow_le_pow_left₀ vp vle 3]
  have up : Q^27 ≤ Z^81 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ qp.le cap 27
  exact (not_lt_of_ge ((pow_le_pow_right₀ (show 1 ≤ Z by omega) (by decide : (81 : ℕ) ≤ 88))))
    (low.trans_le up)

#print axioms expand
#print axioms cancel_columns
#print axioms joint_power_iff
#print axioms actual_units
#print axioms actual_joint_power
#print axioms nonzero
#print axioms joint_height
#print axioms content_bound
#print axioms aggregate
#print axioms both_axes_height
#print axioms fixed_column_dvd
#print axioms column_vandermonde_bound
#print axioms both_axes_step_bound
#print axioms after_inert_dvd_gapProduct
#print axioms after_inert_not_fixed_column

end OMA.SemiMagicCubes.WholeSquareMixedColumnCarrier
