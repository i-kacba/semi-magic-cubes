import WholeSquareAdjugateCofactorBudget
import RowPrimePatternControl

/-! A local split prime with two simultaneous axial collisions and all six affine minors units. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineJointCollision

open ResearchClaims WholeSquareMixedMinor WholeSquareUncreditedGapNorm
open SixGapSharpness (indexPair)
open scoped Matrix
abbrev I := Fin 3

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

@[local simp] private theorem pair_zero : indexPair 0 = (0,1) := rfl
@[local simp] private theorem pair_one : indexPair 1 = (0,2) := rfl
@[local simp] private theorem pair_two : indexPair 2 = (1,2) := rfl

def values (q : ℤ) : Grid ℤ :=
  fun i j => 29 + (![0,1,q] : I → ℤ) i + (![0,3,2*q] : I → ℤ) j

def seed : Grid ℤ := ![![11,1,11],![6,4,30],![11,5,24]]

private def res : Grid (ZMod 31) := fun i j => seed i j

private abbrev activeStep (i j : I) := i=1 ∧ j=0
private abbrev activeMinor (i j : I) := (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)

private def oppositeNorm {R : Type} [Ring R] (g : Grid R) (i j : I) : R :=
  quad (g (indexPair i).1 (indexPair j).2 * g (indexPair i).2 (indexPair j).1)
    (g (indexPair i).1 (indexPair j).1 * g (indexPair i).2 (indexPair j).2)

private theorem seed_readout :
    ((Matrix.of res).det ≠ 0 ∧ minor res ≠ 0) ∧
    (∀ i, colAffine res i ≠ 0 ∧ rowAffine res i ≠ 0) ∧
    (∀ i j,
      (step res i j = 0 ↔ activeStep i j) ∧
      (step (SixGaps.transpose res) i j = 0 ↔ activeStep i j) ∧
      (rectMinor res i j = 0 ↔ activeMinor i j)) ∧
    quad (res 0 0) (res 2 0) ≠ 0 ∧ quad (res 0 0) (res 0 2) ≠ 0 ∧
    oppositeNorm res 1 2 ≠ 0 ∧ oppositeNorm res 2 1 ≠ 0 := by
  unfold activeStep activeMinor
  decide +kernel

/-- The integer values have the advertised two colliding gaps, and all
nine values stay positive and pairwise distinct. -/
theorem value_data {q : ℤ} (hq : 31 ≤ q) :
    (∀ i j, 0 < values q i j) ∧
    Function.Injective2 (values q) ∧
    (∀ i, step (values q) i 0 = (![1,q,q-1] : I → ℤ) i) ∧
    (∀ i, step (SixGaps.transpose (values q)) i 0 = (![3,2*q,2*q-3] : I → ℤ) i) ∧
    (∀ i j, values q i j+values q 0 0=values q i 0+values q 0 j) ∧
    ¬ ∃ a : ℤ, a^3 = values q 0 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [values,Matrix.cons_val_two] <;> omega
  · intro i j k l e
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [values,Matrix.cons_val_two] at e ⊢ <;> omega
  · intro i
    fin_cases i <;> simp [values,step,Matrix.cons_val_two]
    all_goals ring
  · intro i
    fin_cases i <;> simp [values,step,SixGaps.transpose,Matrix.cons_val_two]
    all_goals ring
  · intro i j
    unfold values
    ring
  · rintro ⟨a,ha⟩
    have e : a^3 = 29 := by simpa [values] using ha
    by_cases h : a ≤ 3
    · have h' : a^3 ≤ (3:ℤ)^3 := by
        exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd (3:ℕ))).monotone h
      omega
    · have h' : (4:ℤ)^3 ≤ a^3 := by
        exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd (3:ℕ))).monotone (by omega)
      omega

private abbrev P := ℤ_[31]
private noncomputable abbrev red (x : P) := PadicInt.toZMod x

private theorem unit_order {x : P} (hx : red x ≠ 0) : x ≠ 0 ∧ x.valuation = 0 := by
  have x0 : x ≠ 0 := fun e => hx (by simp [e])
  refine ⟨x0,?_⟩
  by_contra v
  have t := (PadicInt.mem_span_pow_iff_le_valuation x x0 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at t
  apply hx
  rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

private theorem exact_factor {x y u : P} (h : x*y=((31:ℕ):P)^s*u)
    (hy : red y ≠ 0) (hu : red u ≠ 0) : x.valuation=s := by
  have n : x*y ≠ 0 := h ▸ mul_ne_zero (pow_ne_zero _ (by norm_num)) (unit_order hu).1
  have e := congrArg PadicInt.valuation h
  rw [PadicInt.valuation_mul (mul_ne_zero_iff.mp n).1 (unit_order hy).1,
    PadicInt.valuation_p_pow_mul s u (unit_order hu).1, (unit_order hy).2, (unit_order hu).2,
    add_zero,add_zero] at e
  exact e

private theorem step_cube {R : Type} [CommRing R] (g : Grid R) (i j : I) :
    step g i j * quad (g (indexPair i).1 j) (g (indexPair i).2 j) =
      g (indexPair i).2 j ^ 3 - g (indexPair i).1 j ^ 3 := by
  unfold step quad
  ring

private theorem rectangle_cube {R : Type} [CommRing R] (g v : Grid R)
    (c : ∀ i j, g i j^3=v i j)
    (ad : ∀ i k j l, v i j+v k l=v i l+v k j)
    (i j : I) :
    rectMinor g i j * oppositeNorm g i j =
      step v i (indexPair j).1 * step (SixGaps.transpose v) j (indexPair i).1 := by
  unfold rectMinor oppositeNorm quad step SixGaps.transpose
  calc
    _ = (g (indexPair i).1 (indexPair j).2)^3 * (g (indexPair i).2 (indexPair j).1)^3 -
        (g (indexPair i).1 (indexPair j).1)^3 * (g (indexPair i).2 (indexPair j).2)^3 := by ring
    _ = _ := by
      simp only [c]
      linear_combination -v (indexPair i).1 (indexPair j).1 *
        ad (indexPair i).1 (indexPair i).2 (indexPair j).1 (indexPair j).2

/-- Exact profile at every depth on one crossing of colliding axes. The
listed step and minor masks contain respectively one, one, and two entries. -/
theorem exact_local_profile {s : ℕ} (hs : 0 < s) :
    ∃ g : Grid P, let q := (31:ℤ)^s
      (∀ i j, g i j^3=(values q i j : P)) ∧
      (∀ i j, red (g i j) = res i j ∧ red (g i j) ≠ 0) ∧
      ((Matrix.of g).det).valuation=0 ∧ (minor g).valuation=0 ∧
      (∀ i, (colAffine g i).valuation=0 ∧ (rowAffine g i).valuation=0) ∧
      (∀ i j,
        (step g i j).valuation = if activeStep i j then s else 0) ∧
      (∀ i j,
        (step (SixGaps.transpose g) i j).valuation = if activeStep i j then s else 0) ∧
      (∀ i j, (rectMinor g i j).valuation = if activeMinor i j then s else 0) := by
  let q := (31:ℤ)^s
  have qz : (q : ZMod 31) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    (dvd_pow (dvd_refl 31) hs.ne')
  have same (i j : I) : (values q i j : ZMod 31) = (values 0 i j : ZMod 31) := by
    fin_cases i <;> fin_cases j <;> norm_num [values,Matrix.cons_val_two,qz]
  have rz : ∀ i j, res i j≠0 := by decide +kernel
  have r3 : ∀ i j, (res i j)^3=(values 0 i j : ZMod 31) := by decide +kernel
  have cell (i j : I) : ∃ t : P, t^3=(values q i j : P) ∧ red t=res i j := by
    apply RowPrimePatternControl.root_near (A:=seed i j)
    · push_cast
      exact mul_ne_zero (by decide) (pow_ne_zero 2 (rz i j))
    · push_cast
      rw [same,← r3,show (↑(seed i j):ZMod 31)=res i j from rfl,sub_self]
  choose g c r using cell
  let v : Grid P := fun i j => (values q i j : P)
  have hc : ∀ i j, g i j^3=v i j := c
  have qP : (q : P) = ((31:ℕ):P)^s := by simp [q]
  have ad (i k j l : I) : v i j+v k l=v i l+v k j := by
    simp [v,values]
    ring
  have rstep (i j : I) : red (step g i j)=step res i j := by simp [step,r]
  have rstepT (i j : I) : red (step (SixGaps.transpose g) i j)=step (SixGaps.transpose res) i j := by
    simp [step,SixGaps.transpose,r]
  have rminor (i j : I) : red (rectMinor g i j)=rectMinor res i j := by
    simp [rectMinor,r]
  obtain ⟨⟨d,k⟩,fa,read,nv,nh,na,nb⟩ := seed_readout
  refine ⟨g,c,fun i j => ⟨r i j,(r i j).symm ▸ rz i j⟩,?_,?_,?_,?_,?_,?_⟩
  · apply (unit_order ?_).2
    simpa [Matrix.det_fin_three,r] using d
  · apply (unit_order ?_).2
    simpa [minor,m,r] using k
  · intro i
    constructor
    · apply (unit_order ?_).2
      simpa [colAffine,step,r] using (fa i).1
    · apply (unit_order ?_).2
      simpa [rowAffine,colAffine,step,SixGaps.transpose,r] using (fa i).2
  · intro i j
    by_cases h : activeStep i j
    · obtain ⟨rfl,rfl⟩ := h
      rw [if_pos (show activeStep 1 0 from ⟨rfl,rfl⟩)]
      apply exact_factor (y:=quad (g 0 0) (g 2 0)) (u:=1)
      · have e := step_cube g 1 0
        simp only [pair_one,c] at e
        rw [e]
        simp [values,qP,Matrix.cons_val_two]
      · simpa [quad,r] using nv
      · simp [red]
    · rw [if_neg h]
      exact (unit_order (rstep i j ▸ ((read i j).1.not.mpr h))).2
  · intro i j
    by_cases h : activeStep i j
    · obtain ⟨rfl,rfl⟩ := h
      rw [if_pos (show activeStep 1 0 from ⟨rfl,rfl⟩)]
      apply exact_factor (y:=quad (g 0 0) (g 0 2)) (u:=2)
      · have e := step_cube (SixGaps.transpose g) 1 0
        simp only [pair_one,SixGaps.transpose,c] at e
        rw [e]
        simp [values,qP,Matrix.cons_val_two]
        ring
      · simpa [quad,r] using nh
      · change PadicInt.toZMod ((2:ℕ):P) ≠ 0
        rw [map_natCast]
        decide
    · rw [if_neg h]
      exact (unit_order (rstepT i j ▸ ((read i j).2.1.not.mpr h))).2
  · intro i j
    by_cases h : activeMinor i j
    · rw [if_pos h]
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · apply exact_factor (y:=oppositeNorm g 1 2) (u:=2*(q:P)-3)
        · rw [rectangle_cube g v hc ad]
          simp [step,SixGaps.transpose,v,values,Matrix.cons_val_two,qP]
        · simpa [oppositeNorm,quad,r] using na
        · have e : red (3:P)=(3:ZMod 31) := by
            change PadicInt.toZMod ((3:ℕ):P)=_
            rw [map_natCast]
            decide
          simp [map_intCast,qz,e]
          decide
      · apply exact_factor (y:=oppositeNorm g 2 1) (u:=2*((q:P)-1))
        · rw [rectangle_cube g v hc ad]
          simp [step,SixGaps.transpose,v,values,Matrix.cons_val_two,qP]
          ring
        · simpa [oppositeNorm,quad,r] using nb
        · have e : red (2:P)=(2:ZMod 31) := by
            change PadicInt.toZMod ((2:ℕ):P)=_
            rw [map_natCast]
            decide
          simp [map_intCast,qz,e]
          decide
    · rw [if_neg h]
      exact (unit_order (rminor i j ▸ ((read i j).2.2.not.mpr h))).2

/-- The least coefficient of this crossing profile in the reduced budget. -/
theorem crossing_minimum {L O w : ℚ}
    (h : 6 ≤ 7*L+3/2*O+w) (k : 4*L+3/2*O ≤ 3+w)
    (o : 0 ≤ O) : 3/11 ≤ w := by linarith

theorem crossing_balanced :
    let L : ℚ := 9/11
    let A : ℚ := 30/11
    let B : ℚ := 39/11
    let F : ℚ := 15/11
    let w : ℚ := 3/11
    12*L+A+B+F+2*w=18 ∧ 18*L+A+2*w=18 ∧
    12*L+B+3*F+2*w=18 ∧ 2*L+F=3 ∧ 13*L+F=12 := by
  decide +kernel

#print axioms value_data
#print axioms exact_local_profile
#print axioms crossing_minimum
#print axioms crossing_balanced

section UnitProfile

private abbrev Phases := I → I

private def zeroCount (v : Phases) : ℚ := ∑ i, if v i=0 then 1 else 0
private def eqCount (v : Phases) : ℚ :=
  ∑ j : I, if v (indexPair j).1=v (indexPair j).2 then 1 else 0
private def const (v : Phases) : Bool := decide (v 0=v 1 ∧ v 1=v 2)
private def twoZero (v : Phases) (j : I) : Bool :=
  decide (v (indexPair j).1=0 ∧ v (indexPair j).2=0)
private def collidingConstant (v : Phases) (j : I) : Bool := decide (j=1) && const v

private def mark (r c : Bool) (u v : ℚ) : ℚ :=
  max (if r then u else 0) (if c then v else 0)

def unitGapGain (r c : Phases) (u v : ℚ) : ℚ :=
  u*(zeroCount r+eqCount r-1) + v*(zeroCount c+eqCount c-1)

def unitDeterminantCharge (r c : Phases) (u v : ℚ) : ℚ := mark (const r) (const c) u v

def unitAffineCharge (r c : Phases) (u v : ℚ) : ℚ :=
  (∑ j : I, mark (collidingConstant r j) (twoZero c j) u v) +
  ∑ j : I, mark (twoZero r j) (collidingConstant c j) u v

private def score (r c : Phases) (u v : ℚ) : ℚ :=
  11*unitGapGain r c u v - 8*unitDeterminantCharge r c u v - 14*unitAffineCharge r c u v

private theorem score_corners :
    ∀ r c : Phases, score r c 1 0 ≤ 11 ∧ score r c 0 1 ≤ 11 ∧ score r c 1 1 ≤ 22 := by
  decide +kernel

private theorem mark_monotone_depth (r c : Bool) {u v : ℚ} (v0 : 0 ≤ v) (uv : v ≤ u) :
    mark r c u v = (u-v)*mark r c 1 0+v*mark r c 1 1 := by
  have u0 : 0 ≤ u := v0.trans uv
  cases r <;> cases c <;>
    norm_num [mark,max_eq_left, max_eq_right,u0,v0,uv]

private theorem mark_swap (r c : Bool) (u v : ℚ) : mark r c u v=mark c r v u := by
  unfold mark
  exact max_comm _ _

private theorem score_swap (r c : Phases) (u v : ℚ) : score r c u v=score c r v u := by
  simp only [score,unitGapGain,unitDeterminantCharge,unitAffineCharge,Fin.sum_univ_three]
  rw [mark_swap (const r) (const c)]
  rw [mark_swap (collidingConstant r 0) (twoZero c 0),
    mark_swap (collidingConstant r 1) (twoZero c 1),
    mark_swap (collidingConstant r 2) (twoZero c 2),
    mark_swap (twoZero r 0) (collidingConstant c 0),
    mark_swap (twoZero r 1) (collidingConstant c 1),
    mark_swap (twoZero r 2) (collidingConstant c 2)]
  ring

private theorem score_ordered (r c : Phases) {u v : ℚ} (v0 : 0 ≤ v) (uv : v ≤ u) :
    score r c u v ≤ 11*(u+v) := by
  have hin : score r c u v=(u-v)*score r c 1 0+v*score r c 1 1 := by
    simp only [score,unitGapGain,unitDeterminantCharge,unitAffineCharge,Fin.sum_univ_three,
      mark_monotone_depth _ _ v0 uv]
    ring
  rw [hin]
  have h := score_corners r c
  have a := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr uv)
  have b := mul_le_mul_of_nonneg_left h.2.2 v0
  linarith

/-- Exact sharp score cap for two single collisions at an all-unit split
place. The physical determinant and affine requirements may be larger. -/
theorem one_by_one_score (r c : Phases) {u v d a : ℚ} (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (det : unitDeterminantCharge r c u v ≤ d) (aff : unitAffineCharge r c u v ≤ a) :
    11*unitGapGain r c u v-8*d-14*a ≤ 11*(u+v) := by
  have h : score r c u v ≤ 11*(u+v) := by
    rcases le_total v u with uv | vu
    · exact score_ordered r c v0 uv
    · rw [score_swap, add_comm u v]
      exact score_ordered c r u0 vu
  unfold score at h
  linarith

theorem affine_missing_mass {L O X Y : ℚ}
    (h : 6 ≤ 7*L+3/2*O+X) (k : 4*L+3/2*O ≤ 3+Y) :
    3+9/2*O ≤ 4*X+7*Y := by linarith

theorem minimum_gap_mass {L O T d a G : ℚ}
    (h : 6 ≤ 7*L+3/2*O+T/2-d) (k : 4*L+3/2*O ≤ 3+T/2-a)
    (o : 0 ≤ O) (cap : 11*T-8*d-14*a ≤ 11*G) : 6/11 ≤ G := by linarith

/-- A lower bound for arbitrary complementary places. Each ordinary
step and rectangle minor product divides the cube of the gap product. -/
theorem arbitrary_gap_floor {L O S M G d a : ℚ}
    (h : 6 ≤ 7*L+3/2*O+(S+M-G)/2-d)
    (k : 4*L+3/2*O ≤ 3+(S+M-G)/2-a)
    (hs : S ≤ 3*G) (hm : M ≤ 3*G) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    (6+9*O)/55 ≤ G := by linarith

#print axioms arbitrary_gap_floor

end UnitProfile

#print axioms one_by_one_score
#print axioms affine_missing_mass
#print axioms minimum_gap_mass

end OMA.SemiMagicCubes.WholeSquareAffineJointCollision
