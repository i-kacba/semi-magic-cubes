import WholeSquareRamifiedNumerator
import WholeSquarePivotDenominatorBalance

/-! Phase-dependent branching of the ordinary-difference double cover. -/
namespace OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareRamifiedCofactor WholeSquareRamifiedNumerator
open WholeSquareBlackboard (padicValInt_pow)

abbrev Phase := Fin 3 → ZMod 3

/-- At a same-axis collision, a difference vanishes just when the
corresponding ratio of cube roots has phase zero. -/
def oddPhase (a : Phase) : Prop :=
  (Finset.univ.filter fun i => a i = 0).card % 2 = 1

instance (a : Phase) : Decidable (oddPhase a) := by
  unfold oddPhase
  infer_instance

theorem branch_phase_count :
    (Finset.univ.filter fun a : Phase => oddPhase a).card = 13 := by decide

theorem unbranched_phase_count :
    (Finset.univ.filter fun a : Phase => ¬ oddPhase a).card = 14 := by decide

/-- At the intersection of one row collision and one column collision,
the compatibility condition is equality of these two phase differences.
The chosen column phase has odd order and has two equal entries, so it
also intersects an all-zero row phase. -/
theorem connecting_phase (a : Phase) {i k : Fin 3} (ik : i ≠ k) (j l : Fin 3) :
    ∃ b : Phase, oddPhase b ∧ a l - a j = b k - b i ∧
      ∃ u v : Fin 3, u ≠ v ∧ b u = b v := by
  have third : ∀ i k : Fin 3, i ≠ k → ∃ t : Fin 3, t ≠ i ∧ t ≠ k := by decide
  obtain ⟨t, ti, tk⟩ := third i k ik
  let δ := a l - a j
  let b : Phase := fun r => if r = i then 0 else δ
  refine ⟨b, ?_, by simp [b, δ, ik.symm], ⟨k, t, tk.symm, by simp [b, ik.symm, ti]⟩⟩
  by_cases z : δ = 0
  · simp [oddPhase, b, z]
  · have support : (Finset.univ.filter fun r => b r = 0) = {i} := by
      ext r
      by_cases eq : r = i <;> simp [b, eq, z]
    simp [oddPhase, support]

private def colour (n i j : ℕ) : ℕ := n / 3^(3*i+j) % 3

private def equalPairs (a b c : ℕ) : ℕ :=
  (if a=b then 1 else 0)+(if a=c then 1 else 0)+(if b=c then 1 else 0)

private def oddInfinityOrder (n : ℕ) : Bool :=
  let c := colour n
  (equalPairs (c 0 0) (c 0 1) (c 0 2) +
   equalPairs (c 1 0) (c 1 1) (c 1 2) +
   equalPairs (c 2 0) (c 2 1) (c 2 2) +
   equalPairs (c 0 0) (c 1 0) (c 2 0) +
   equalPairs (c 0 1) (c 1 1) (c 2 1) +
   equalPairs (c 0 2) (c 1 2) (c 2 2)) % 2 == 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first eight base-three digits vary and the last colour is zero.
This represents phases modulo simultaneous rotation at infinity. -/
theorem infinity_branch_count : ((List.range (3^8)).filter oddInfinityOrder).length = 2980 := by
  decide +kernel

theorem translation_genus {g g' : ℤ} (old : 2*g-2=(3:ℤ)^8*4)
    (signed : 2*g'-2=2*(2*g-2)+2980) : g = 13123 ∧ g' = 27735 := by
  norm_num at old
  omega

/-- A change to a nonzero pivot removes the square of its ninth power. -/
theorem pivot_square_iff {F : Type*} [Field F] {J s t : F} (ht : t ≠ 0) :
    (∃ h : F, J=s*h^2) ↔ ∃ y : F, J=s*t^18*y^2 := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h/t^9, ?_⟩
    field_simp [ht]
  · rintro ⟨y, rfl⟩
    exact ⟨t^9*y, by ring⟩

/-- Positive real input has exactly the two indicated lifts. -/
theorem real_lifts {J s : ℝ} (jp : 0<J) (sp : 0<s) :
    ∃ r : ℝ, 0<r ∧ ∀ y : ℝ, J=s*y^2 ↔ y=r ∨ y = -r := by
  let r := Real.sqrt (J/s)
  have rp : 0<r := Real.sqrt_pos.2 (div_pos jp sp)
  have rs : r^2*s=J := (eq_div_iff sp.ne').mp (Real.sq_sqrt (div_pos jp sp).le)
  refine ⟨r, rp, fun y => ?_⟩
  constructor
  · intro eq
    have same : y^2*s=r^2*s := (mul_comm _ _).trans (eq.symm.trans rs.symm)
    have sq : y^2 = r^2 := mul_right_cancel₀ sp.ne' same
    have fact : (y-r)*(y+r)=0 := by linear_combination sq
    rcases mul_eq_zero.mp fact with zero | zero
    · exact Or.inl (sub_eq_zero.mp zero)
    · exact Or.inr (by linarith only [zero])
  · rintro (rfl | rfl) <;> nlinarith only [rs]

/-- Iterating the auxiliary factorization is impossible on any fixed
curve where the original map has positive degree. -/
theorem degree_iteration {d : ℕ} (dp : 0<d) (factor : ∀ n : ℕ, 4^n ∣ d) : False :=
  (not_le_of_gt (show d<4^d from Nat.lt_pow_self (by decide))) (Nat.le_of_dvd dp (factor d))

/-- For the split-prime control, the two nonzero linear terms in the
ordinary and mixed determinants come from the displayed phase. -/
theorem seed_coefficients_nonzero {F : Type*} [Field F] [CharZero F] {w : F}
    (root : w^2+w+1=0) : w^2-w ≠ 0 ∧ -103-140*w ≠ 0 := by
  constructor
  · intro eq
    have fact : w*(w-1)=0 := by linear_combination eq
    rcases mul_eq_zero.mp fact with z | z
    · norm_num [z] at root
    · norm_num [sub_eq_zero.mp z] at root
  · intro eq
    have wform : w=(-103/140 : F) :=
      (eq_div_iff (by norm_num : (140:F) ≠ 0)).mpr (by linear_combination -eq)
    rw [wform] at root
    norm_num at root

/-- At any prime the reduced denominator records only the excess depth of
the raw denominator. Fixing it gives no upper bound for excess numerator depth. -/
theorem denominator_depth {p : ℕ} [Fact p.Prime] {n d : ℤ} (hn : n ≠ 0) (hd : d ≠ 0) :
    padicValNat p (Rat.divInt n d).den = padicValInt p d - padicValInt p n :=
  WholeSquarePivotDenominatorBalance.depth hn hd

/-- The ramified credit forces nine powers of three into the reduced
denominator. Only the integer relation from clearing the fraction is used. -/
theorem denominator_at_three {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h) (sf : Squarefree s)
    (J : rootSteps g = (h:ℤ)^2*s) {A B : ℤ} (an : A ≠ 0) (bn : B ≠ 0)
    (cleared : B*SixGaps.gapProduct g = A*(3^9*minor g*(Matrix.of g).det*h)) :
    (3:ℤ)^9 ∣ B := by
  let v := padicValInt 3
  have hn : (h:ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have sn : (s:ℤ) ≠ 0 := by exact_mod_cast sf.ne_zero
  have kn := (minor_pos_int hg).ne'
  have dn := (RootDeterminant.det_pos_int hg).ne'
  have delta := (ResidualGapProduct.gapProduct_pos hg).ne'
  have three : padicValInt 3 ((3:ℤ)^9) = 9 := by decide +kernel
  have squarefreeValue : v (s:ℤ) ≤ 1 := by
    rw [show v (s:ℤ) = padicValInt 3 (s:ℤ) from rfl, padicValInt.of_nat,
      ← Nat.factorization_def _ (by decide : (3:ℕ).Prime)]
    exact sf.natFactorization_le_one 3
  have steps := congrArg v J
  change padicValInt 3 (rootSteps g) = padicValInt 3 ((h:ℤ)^2*s) at steps
  rw [padicValInt.mul (pow_ne_zero _ hn) sn, padicValInt_pow hn] at steps
  have e := congrArg (padicValInt 3) cleared
  have c : (3:ℤ)^9 ≠ 0 := by decide
  rw [padicValInt.mul bn delta,
    padicValInt.mul an (mul_ne_zero (mul_ne_zero (mul_ne_zero c kn) dn) hn),
    padicValInt.mul (mul_ne_zero (mul_ne_zero c kn) dn) hn,
    padicValInt.mul (mul_ne_zero c kn) dn, padicValInt.mul c kn, three] at e
  have ram := full_fit hg prim
  change 2*padicValInt 3 (SixGaps.gapProduct g) ≤ padicValInt 3 (rootSteps g)+
    2*(padicValInt 3 (minor g)+padicValInt 3 (Matrix.of g).det) at ram
  apply depth_dvd
  dsimp only [v] at squarefreeValue
  omega

/-- The critical quartic cap leaves a bounded menu rather than bounding the
largest root directly. -/
theorem quartic_menu {Z A B s C : ℤ} (zp : 0<Z) (ap : 0≤A)
    (floor : (4*Z^4*B)^2*s < (3^9*A)^2) (cap : A ≤ C*Z^4) :
    (4*B)^2*s < (3^9*C)^2 := by
  have upper := pow_le_pow_left₀ (mul_nonneg (by decide : (0:ℤ) ≤ 3^9) ap)
    (mul_le_mul_of_nonneg_left cap (by decide : (0:ℤ) ≤ 3^9)) 2
  apply lt_of_mul_lt_mul_right (a:=Z^8) _ (pow_nonneg zp.le _)
  calc
    _ = (4*Z^4*B)^2*s := by ring
    _ < (3^9*A)^2 := floor
    _ ≤ (3^9*(C*Z^4))^2 := upper
    _ = _ := by ring

theorem normalized_menu {b B s C : ℤ} (eq : B=3^9*b)
    (cap : (4*B)^2*s < (3^9*C)^2) : (4*b)^2*s < C^2 := by
  apply lt_of_mul_lt_mul_right (a:=(3:ℤ)^18) _ (by decide)
  calc
    _ = (4*B)^2*s := by rw [eq]; ring
    _ < (3^9*C)^2 := cap
    _ = _ := by ring

theorem menu_bounds {b s C : ℤ} (bp : 0<b) (sp : 0<s)
    (cap : (4*b)^2*s < C^2) : 16 < C^2 ∧ b < C^2 ∧ s < C^2 := by
  have s1 : 1 ≤ s := by omega
  have h16 : 16 ≤ (4*b)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 4) (show 4 ≤ 4*b by omega) 2
  have b2 : b ≤ (4*b)^2 := by nlinarith [mul_nonneg bp.le (show 0 ≤ b-1 by omega)]
  have h := mul_le_mul_of_nonneg_left s1 (sq_nonneg (4*b))
  rw [mul_one] at h
  have t := mul_le_mul_of_nonneg_right h16 sp.le
  exact ⟨(h16.trans h).trans_lt cap, (b2.trans h).trans_lt cap,
    (show s ≤ 16*s by omega).trans_lt (t.trans_lt cap)⟩

end OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover

#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.branch_phase_count
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.unbranched_phase_count
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.connecting_phase
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.infinity_branch_count
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.translation_genus
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.pivot_square_iff
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.real_lifts
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.degree_iteration
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.seed_coefficients_nonzero
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.denominator_depth
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.denominator_at_three
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.quartic_menu
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.normalized_menu
#print axioms OMA.SemiMagicCubes.WholeSquareOrdinaryStepCover.menu_bounds
