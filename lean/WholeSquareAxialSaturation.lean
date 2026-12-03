import WholeSquareAxialPolarization
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! Saturation of three marked points in the actual rational group. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSaturation

open WholeSquareAxialHeightBridge WholeSquareAxialPolarization

private theorem pair_sub_height {D : ℚ} (dn : D ≠ 0) (V P : Point D) :
    ratioCanonical dn (V-P) =
      ratioCanonical dn V + ratioCanonical dn P - 2*pair dn P V := by
  have h := parallelogram dn V P
  rw [pair_symm dn P V, pair]
  linarith

theorem shifted_sum {D : ℚ} (dn : D ≠ 0) (V P Q R : Point D) :
    ratioCanonical dn (V-P) + ratioCanonical dn (V-Q) + ratioCanonical dn (V-R) =
      3*ratioCanonical dn V + ratioCanonical dn P + ratioCanonical dn Q +
        ratioCanonical dn R - 2*pair dn (P+Q+R) V := by
  rw [pair_sub_height,pair_sub_height,pair_sub_height,pair_add_left,pair_add_left]
  ring

theorem half_sum_identity {D : ℚ} (dn : D ≠ 0) {V P Q R : Point D}
    (h : (2:ℤ) • V = P+Q+R) :
    ratioCanonical dn V + ratioCanonical dn (V-P) + ratioCanonical dn (V-Q) +
      ratioCanonical dn (V-R) =
    ratioCanonical dn P + ratioCanonical dn Q + ratioCanonical dn R := by
  have b := shifted_sum dn V P Q R
  rw [← h, ← pairing_apply, map_smul, LinearMap.smul_apply, pairing_self, zsmul_eq_mul] at b
  norm_num at b
  linarith

theorem third_sum_identity {D : ℚ} (dn : D ≠ 0) {V P Q R : Point D}
    (h : (3:ℤ) • V = P+Q+R) :
    3*ratioCanonical dn V + ratioCanonical dn (V-P) + ratioCanonical dn (V-Q) +
      ratioCanonical dn (V-R) =
    ratioCanonical dn P + ratioCanonical dn Q + ratioCanonical dn R := by
  have b := shifted_sum dn V P Q R
  rw [← h, ← pairing_apply, map_smul, LinearMap.smul_apply, pairing_self, zsmul_eq_mul] at b
  norm_num at b
  linarith

theorem half_pair_floor {D : ℚ} (dn : D ≠ 0) {V P Q R : Point D} {ell : ℝ}
    (h : (2:ℤ) • V = P+Q+R)
    (v : ell ≤ ratioCanonical dn V) (p : ell ≤ ratioCanonical dn (V-P))
    (q : ell ≤ ratioCanonical dn (V-Q)) (r : ell ≤ ratioCanonical dn (V-R)) :
    4*ell ≤ ratioCanonical dn (P+Q) + ratioCanonical dn R ∧
      4*ell ≤ ratioCanonical dn (P-Q) + ratioCanonical dn R := by
  have a : V+(V-R) = P+Q := by calc
    V+(V-R) = (2:ℤ) • V - R := by abel
    _ = P+Q := by rw [h, add_sub_cancel_right]
  have b : V-(V-R) = R := by abel
  have c : (V-Q)+(V-P) = R := by calc
    (V-Q)+(V-P) = (2:ℤ) • V - (P+Q) := by abel
    _ = R := by rw [h, add_sub_cancel_left]
  have d : (V-Q)-(V-P) = P-Q := by abel
  have first := parallelogram dn V (V-R)
  have second := parallelogram dn (V-Q) (V-P)
  rw [a,b] at first
  rw [c,d] at second
  constructor <;> linarith

theorem half_pairing_bound {D : ℚ} (dn : D ≠ 0) {V P Q R : Point D} {ell : ℝ}
    (h : (2:ℤ) • V = P+Q+R)
    (v : ell ≤ ratioCanonical dn V) (p : ell ≤ ratioCanonical dn (V-P))
    (q : ell ≤ ratioCanonical dn (V-Q)) (r : ell ≤ ratioCanonical dn (V-R)) :
    2*|pair dn P Q| ≤ ratioCanonical dn P + ratioCanonical dn Q +
      ratioCanonical dn R - 4*ell := by
  obtain ⟨plus,minus⟩ := half_pair_floor dn h v p q r
  have par := parallelogram dn P Q
  have eq := pair_sub_height dn P Q
  rw [pair_symm dn Q P] at eq
  rcases le_or_gt 0 (pair dn P Q) with pos|neg
  · rw [abs_of_nonneg pos]
    linarith
  · rw [abs_of_neg neg]
    linarith

def markedSpan {G : Type*} [AddCommGroup G] (P Q R : G) : AddSubgroup G where
  carrier := {X | ∃ a b c : ℤ, X = a • P + b • Q + c • R}
  zero_mem' := ⟨0,0,0,by simp⟩
  add_mem' := by
    rintro X Y ⟨a,b,c,rfl⟩ ⟨a',b',c',rfl⟩
    exact ⟨a+a',b+b',c+c',by simp only [add_zsmul]; abel⟩
  neg_mem' := by
    rintro X ⟨a,b,c,rfl⟩
    exact ⟨-a,-b,-c,by simp only [neg_zsmul]; abel⟩

private theorem mark_mem₀ {G : Type*} [AddCommGroup G] (P Q R : G) :
    P ∈ markedSpan P Q R := ⟨1,0,0,by simp⟩

private theorem mark_mem₁ {G : Type*} [AddCommGroup G] (P Q R : G) :
    Q ∈ markedSpan P Q R := ⟨0,1,0,by simp⟩

private theorem mark_mem₂ {G : Type*} [AddCommGroup G] (P Q R : G) :
    R ∈ markedSpan P Q R := ⟨0,0,1,by simp⟩

def saturation {G : Type*} [AddCommGroup G] (L : AddSubgroup G) : AddSubgroup G where
  carrier := {X | ∃ n : ℕ, 0 < n ∧ n • X ∈ L}
  zero_mem' := ⟨1, by decide, by simp⟩
  add_mem' := by
    rintro X Y ⟨n,hn,hnX⟩ ⟨m,hm,hmY⟩
    refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
    have x : (n*m) • X ∈ L := by
      rw [mul_nsmul]
      exact L.nsmul_mem hnX m
    have y : (n*m) • Y ∈ L := by
      rw [Nat.mul_comm, mul_nsmul]
      exact L.nsmul_mem hmY n
    simpa only [nsmul_add] using L.add_mem x y
  neg_mem' := by
    rintro X ⟨n,h,Xn⟩
    exact ⟨n,h,by simpa using L.neg_mem Xn⟩

theorem le_saturation {G : Type*} [AddCommGroup G] (L : AddSubgroup G) :
    L ≤ saturation L := fun {_} h => ⟨1,by decide,by simpa using h⟩

noncomputable def saturationIndex {G : Type*} [AddCommGroup G] (L : AddSubgroup G) : ℕ :=
  L.relIndex (saturation L)

theorem saturationIndex_eq_det {G : Type*} [AddCommGroup G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (L : AddSubgroup G) (b : Module.Basis ι ℤ (saturation L))
    (bL : Module.Basis ι ℤ (L.addSubgroupOf (saturation L))) :
    saturationIndex L = (b.det (bL ·)).natAbs :=
  AddSubgroup.index_eq_natAbs_det b _ bL

private theorem shift_not_mem {G : Type*} [AddCommGroup G] {L : AddSubgroup G}
    {V X : G} (v : V ∉ L) (x : X ∈ L) : V-X ∉ L :=
  fun h => v (by simpa using L.add_mem h x)

private theorem shift_ne_zero {G : Type*} [AddCommGroup G] {L : AddSubgroup G}
    {V : G} (v : V ∉ L) : V ≠ 0 := fun h => v (h ▸ L.zero_mem)

private theorem reduced_coset {G : Type*} [AddCommGroup G] {P Q R V : G}
    {n : ℤ} (np : 0 < n) (v : V ∉ markedSpan P Q R)
    (h : n • V ∈ markedSpan P Q R) (k : ℤ) :
    ∃ (W : G) (a b c : ℤ), W ∉ markedSpan P Q R ∧ V-W ∈ markedSpan P Q R ∧
      0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n ∧ 0 ≤ c ∧ c < n ∧
      n • W = (a-k) • P + (b-k) • Q + (c-k) • R := by
  obtain ⟨a,b,c,e⟩ := h
  let x := (a+k)/n
  let y := (b+k)/n
  let z := (c+k)/n
  refine ⟨V-(x • P+y • Q+z • R), (a+k)%n, (b+k)%n, (c+k)%n,
    shift_not_mem v ⟨x,y,z,rfl⟩, ⟨x,y,z,by abel⟩, Int.emod_nonneg _ np.ne',
    Int.emod_lt_of_pos _ np, Int.emod_nonneg _ np.ne', Int.emod_lt_of_pos _ np,
    Int.emod_nonneg _ np.ne', Int.emod_lt_of_pos _ np, ?_⟩
  have A : (a+k)%n-k = a-n*x := by simp only [Int.emod_def,x]; ring
  have B : (b+k)%n-k = b-n*y := by simp only [Int.emod_def,y]; ring
  have C : (c+k)%n-k = c-n*z := by simp only [Int.emod_def,z]; ring
  rw [A,B,C,smul_sub,e]
  simp only [smul_add, smul_smul, sub_zsmul]
  abel

/-- Every nonzero order-three coset of the marked lattice costs at least six
times the systole in the sum of the three marked heights. -/
theorem third_coset_floor {D : ℚ} (dn : D ≠ 0) {P Q R V : Point D} {ell : ℝ}
    (ell0 : 0 ≤ ell)
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (v : V ∉ markedSpan P Q R) (h : (3:ℤ) • V ∈ markedSpan P Q R) :
    6*ell ≤ ratioCanonical dn P + ratioCanonical dn Q + ratioCanonical dn R := by
  obtain ⟨W,a,b,c,w,_,a0,a3,b0,b3,c0,c3,e⟩ := reduced_coset (by decide) v h 1
  have u := third_sum_identity dn e
  have W0 := floor W (shift_ne_zero w)
  have A := floor _ (shift_ne_zero (shift_not_mem w
    ((markedSpan P Q R).zsmul_mem (mark_mem₀ P Q R) (a-1))))
  have B := floor _ (shift_ne_zero (shift_not_mem w
    ((markedSpan P Q R).zsmul_mem (mark_mem₁ P Q R) (b-1))))
  have C := floor _ (shift_ne_zero (shift_not_mem w
    ((markedSpan P Q R).zsmul_mem (mark_mem₂ P Q R) (c-1))))
  have cap (i : ℤ) (i0 : 0 ≤ i) (i3 : i < 3) (T : Point D) :
      ratioCanonical dn ((i-1) • T) ≤ ratioCanonical dn T := by
    have nonneg : 0 ≤ ratioCanonical dn T := by
      by_cases t : T = 0
      · simp [t]
      · exact ell0.trans (floor T t)
    rw [ratio_zsmul]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> norm_num [nonneg]
  linarith only [u,W0,A,B,C,cap a a0 a3 P,cap b b0 b3 Q,cap c c0 c3 R]

theorem half_coset_parity {D : ℚ} (dn : D ≠ 0) {P Q R V : Point D} {ell M : ℝ}
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M)
    (v : V ∉ markedSpan P Q R) (h : (2:ℤ) • V ∈ markedSpan P Q R) :
    ∃ W ∉ markedSpan P Q R, V-W ∈ markedSpan P Q R ∧ (2:ℤ) • W = P+Q+R := by
  obtain ⟨W,a,b,c,w,shift,a0,a2,b0,b2,c0,c2,e⟩ := reduced_coset (by decide) v h 0
  simp only [sub_zero] at e
  have u := half_sum_identity dn e
  have W0 := floor W (shift_ne_zero w)
  have A := floor _ (shift_ne_zero (shift_not_mem w
    ((markedSpan P Q R).zsmul_mem (mark_mem₀ P Q R) a)))
  have B := floor _ (shift_ne_zero (shift_not_mem w
    ((markedSpan P Q R).zsmul_mem (mark_mem₁ P Q R) b)))
  have C := floor _ (shift_ne_zero (shift_not_mem w
    ((markedSpan P Q R).zsmul_mem (mark_mem₂ P Q R) c)))
  have budget := show 4*ell ≤ ratioCanonical dn (a • P) + ratioCanonical dn (b • Q) +
      ratioCanonical dn (c • R) by linarith only [u,W0,A,B,C]
  have a01 : a = 0 ∨ a = 1 := by omega
  have b01 : b = 0 ∨ b = 1 := by omega
  have c01 : c = 0 ∨ c = 1 := by omega
  rcases a01 with rfl|rfl <;> rcases b01 with rfl|rfl <;> rcases c01 with rfl|rfl <;>
    simp only [zero_zsmul, one_zsmul, ratio_zero] at budget e
  all_goals first | exact ⟨W,w,shift,e⟩ | exfalso; linarith only [budget,M0,short,p,q,r]

theorem saturationIndex_eq_one {G : Type*} [AddCommGroup G] (L : AddSubgroup G) :
    saturationIndex L = 1 ↔ saturation L = L := by
  unfold saturationIndex AddSubgroup.relIndex
  rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top, le_antisymm_iff]
  simp [le_saturation]

private theorem outside_of_index_ne_one {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    (h : saturationIndex L ≠ 1) : ∃ V ∈ saturation L, V ∉ L := by
  by_contra! hV
  exact h ((saturationIndex_eq_one L).mpr (le_antisymm hV (le_saturation L)))

theorem index_ne_three {D : ℚ} (dn : D ≠ 0) {P Q R : Point D} {ell M : ℝ}
    (ell0 : 0 ≤ ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M) : saturationIndex (markedSpan P Q R) ≠ 3 := by
  intro index
  obtain ⟨V,v,w⟩ := outside_of_index_ne_one (markedSpan P Q R) (by omega)
  have three := (markedSpan P Q R).nsmul_relIndex_mem v
  change saturationIndex (markedSpan P Q R) • V ∈ markedSpan P Q R at three
  rw [index] at three
  have h := third_coset_floor dn ell0 floor w (by exact_mod_cast three)
  linarith only [h,short,p,q,r]

private theorem half_outside {G : Type*} [AddCommGroup G] {P Q R W : G}
    (ind : ∀ a b c : ℤ, a • P+b • Q+c • R = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (eq : (2:ℤ) • W = P+Q+R) : W ∉ markedSpan P Q R := by
  rintro ⟨a,b,c,rfl⟩
  have e : (2*a-1) • P+(2*b-1) • Q+(2*c-1) • R = 0 := by
    rw [← sub_self (P+Q+R)]
    nth_rw 1 [← eq]
    simp only [sub_zsmul, one_zsmul, smul_add, smul_smul]
    abel
  have h := (ind _ _ _ e).1
  omega

theorem index_two_iff {D : ℚ} (dn : D ≠ 0) {P Q R : Point D} {ell M : ℝ}
    (ell0 : 0 ≤ ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M)
    (ind : ∀ a b c : ℤ, a • P+b • Q+c • R = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (finite : 0 < saturationIndex (markedSpan P Q R))
    (lt_four : saturationIndex (markedSpan P Q R) < 4) :
    saturationIndex (markedSpan P Q R) = 2 ↔ ∃ W, (2:ℤ) • W = P+Q+R := by
  constructor
  · intro index
    obtain ⟨V,v,w⟩ := outside_of_index_ne_one (markedSpan P Q R) (by omega)
    have two := (markedSpan P Q R).nsmul_relIndex_mem v
    change saturationIndex (markedSpan P Q R) • V ∈ markedSpan P Q R at two
    rw [index] at two
    obtain ⟨W,_,_,e⟩ := half_coset_parity dn floor M0 short p q r w (by exact_mod_cast two)
    exact ⟨W,e⟩
  · rintro ⟨W,eq⟩
    have out := half_outside ind eq
    have inSat : W ∈ saturation (markedSpan P Q R) := ⟨2,by decide,by
      have h : (2:ℤ) • W ∈ markedSpan P Q R := ⟨1,1,1,by simpa using eq⟩
      exact_mod_cast h⟩
    have n1 : saturationIndex (markedSpan P Q R) ≠ 1 := fun h =>
      out ((saturationIndex_eq_one _).mp h ▸ inSat)
    have n3 := index_ne_three dn ell0 floor short p q r
    omega

theorem half_height_cost_of_outside {D : ℚ} (dn : D ≠ 0) {P Q R W : Point D} {ell : ℝ}
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (w : W ∉ markedSpan P Q R)
    (h : (2:ℤ) • W = P+Q+R) :
    4*ell ≤ ratioCanonical dn P + ratioCanonical dn Q + ratioCanonical dn R := by
  have A := floor W (shift_ne_zero w)
  have B := floor _ (shift_ne_zero (shift_not_mem w (mark_mem₀ P Q R)))
  have C := floor _ (shift_ne_zero (shift_not_mem w (mark_mem₁ P Q R)))
  have E := floor _ (shift_ne_zero (shift_not_mem w (mark_mem₂ P Q R)))
  linarith only [A,B,C,E,half_sum_identity dn h]

theorem half_height_cost {D : ℚ} (dn : D ≠ 0) {P Q R W : Point D} {ell : ℝ}
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (ind : ∀ a b c : ℤ, a • P+b • Q+c • R = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (h : (2:ℤ) • W = P+Q+R) :
    4*ell ≤ ratioCanonical dn P + ratioCanonical dn Q + ratioCanonical dn R :=
  half_height_cost_of_outside dn floor (half_outside ind h) h

/-- The weighted coset identity uses the l¹ norm of the reduced coefficients. -/
theorem weighted_coset_floor {D : ℚ} (dn : D ≠ 0)
    {L : AddSubgroup (Point D)} {V P Q R : Point D} {ell M : ℝ} {a b c n : ℤ}
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (v : V ∉ L) (pL : P ∈ L) (qL : Q ∈ L) (rL : R ∈ L)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M)
    (h : n • V = a • P+b • Q+c • R) (size : |a|+|b|+|c| ≤ 2*n) :
    2*(n:ℝ)*ell ≤ ((|a|:ℤ)+(|b|:ℤ)+(|c|:ℤ):ℤ) * M := by
  have one (i : ℤ) (X : Point D) (xL : X ∈ L) (x : ratioCanonical dn X ≤ M) :
      (|i|:ℤ)*(ell-ratioCanonical dn V) ≤ (|i|:ℤ)*M - 2*pair dn (i • X) V := by
    by_cases ip : 0 ≤ i
    · have lo := floor _ (shift_ne_zero (shift_not_mem v xL))
      rw [pair_sub_height dn V X] at lo
      rw [abs_of_nonneg ip, ←pairing_apply, map_smul, LinearMap.smul_apply, pairing_apply,
        zsmul_eq_mul]
      have ir : (0:ℝ) ≤ i := by exact_mod_cast ip
      exact (mul_le_mul_of_nonneg_left (show ell-ratioCanonical dn V ≤
        M-2*pair dn X V by linarith only [lo,x]) ir).trans_eq (by ring)
    · have lo := floor _ (shift_ne_zero (shift_not_mem v (L.neg_mem xL)))
      rw [pair_sub_height, ratio_neg, pair_neg_left] at lo
      rw [abs_of_neg (lt_of_not_ge ip), ←pairing_apply, map_smul, LinearMap.smul_apply,
        pairing_apply, zsmul_eq_mul, Int.cast_neg]
      have ir : (0:ℝ) ≤ -(i:ℝ) := by exact_mod_cast neg_nonneg.mpr (le_of_not_ge ip)
      exact (mul_le_mul_of_nonneg_left (show ell-ratioCanonical dn V ≤
        M+2*pair dn X V by linarith only [lo,x]) ir).trans_eq (by ring)
  have coeff : (|a|:ℝ)+(|b|:ℝ)+(|c|:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast size
  have bil := congrArg (fun X => pair dn X V) h
  rw [←pairing_apply, map_smul, LinearMap.smul_apply, pairing_self, zsmul_eq_mul,
    pair_add_left,pair_add_left] at bil
  have extra := mul_le_mul_of_nonneg_left (floor V (shift_ne_zero v))
    (sub_nonneg.mpr coeff)
  have A := one a P pL p
  have B := one b Q qL q
  have C := one c R rL r
  push_cast at A B C ⊢
  nlinarith only [A,B,C,bil,extra]

private def folded (n a : ℤ) : ℤ :=
  if n < 4*a then 2*a-n else if 4*a < -n then 2*a+n else 2*a

private theorem folded_center (n a : ℤ) (a0 : 2*|a| ≤ n) :
    2*|a|+|folded n a| ≤ n ∧ 2*|folded n a| ≤ n := by
  have bounds : -n ≤ 2*a ∧ 2*a ≤ n := by
    have lo := neg_abs_le a
    have hi := le_abs_self a
    omega
  have main : |folded n a| ≤ n-2*|a| := by
    rw [abs_le]
    rcases le_or_gt 0 a with ha|ha
    · rw [abs_of_nonneg ha]
      unfold folded
      split_ifs <;> omega
    · rw [abs_of_neg ha]
      unfold folded
      split_ifs <;> omega
  refine ⟨by omega, ?_⟩
  have h : |folded n a| ≤ n/2 := by
    rw [abs_le]
    unfold folded
    split_ifs <;> omega
  omega

private theorem folded_shift (n a : ℤ) : ∃ k : ℤ, folded n a = 2*a-n*k := by
  unfold folded
  split_ifs
  · exact ⟨1,by ring⟩
  · exact ⟨-1,by ring⟩
  · exact ⟨0,by ring⟩

/-- In the short window the saturation quotient has exponent at most two.
The comparison uses representatives of the same coset and its double. -/
theorem double_mem_of_short {D : ℚ} (dn : D ≠ 0) {P Q R V : Point D} {ell M : ℝ}
    (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M) (v : V ∈ saturation (markedSpan P Q R)) :
    (2:ℤ) • V ∈ markedSpan P Q R := by
  let L := markedSpan P Q R
  change (2:ℤ) • V ∈ L
  by_contra v2
  have v0 : V ∉ L := fun w => v2 (L.zsmul_mem w 2)
  obtain ⟨N,Np,z⟩ := v
  let n : ℤ := N
  have np : 0 < n := by change (0:ℤ) < (N:ℤ); exact_mod_cast Np
  have nz : n • V ∈ L := by simpa [n] using z
  obtain ⟨W,a,b,c,w,shift,a0,an,b0,bn,c0,cn,e⟩ := reduced_coset np v0 nz (n/2)
  let i := a-n/2
  let j := b-n/2
  let k := c-n/2
  change n • W = i • P+j • Q+k • R at e
  have centered (x : ℤ) (h0 : 0 ≤ x) (hn : x < n) : 2*|x-n/2| ≤ n := by
    have h : |x-n/2| ≤ n/2 := by rw [abs_le]; omega
    omega
  have I := folded_center n i (centered a a0 an)
  have J := folded_center n j (centered b b0 bn)
  have K := folded_center n k (centered c c0 cn)
  have A : |i|+|j|+|k| ≤ 2*n := by
    have := centered a a0 an
    have := centered b b0 bn
    have := centered c c0 cn
    dsimp [i,j,k]
    omega
  have main := weighted_coset_floor dn floor w (mark_mem₀ P Q R)
    (mark_mem₁ P Q R) (mark_mem₂ P Q R) p q r e A
  obtain ⟨s,hs⟩ := folded_shift n i
  obtain ⟨t,ht⟩ := folded_shift n j
  obtain ⟨u,hu⟩ := folded_shift n k
  let X := (2:ℤ) • W - (s • P+t • Q+u • R)
  have w2 : (2:ℤ) • W ∉ L := by
    have h := L.zsmul_mem shift 2
    rw [zsmul_sub] at h
    exact fun w => v2 (by simpa using L.add_mem h w)
  have x0 : X ∉ L := shift_not_mem w2 ⟨s,t,u,rfl⟩
  have ex : n • X = folded n i • P+folded n j • Q+folded n k • R := by
    dsimp only [X]
    rw [zsmul_sub,smul_comm n (2:ℤ),e,hs,ht,hu]
    simp only [zsmul_add, ←mul_zsmul, sub_zsmul]
    abel
  have second := weighted_coset_floor dn floor x0 (mark_mem₀ P Q R)
    (mark_mem₁ P Q R) (mark_mem₂ P Q R) p q r ex (by omega)
  have total : (2*(|i|+|j|+|k|)+(|folded n i|+|folded n j|+|folded n k|):ℤ) ≤ 3*n := by
    omega
  have cost := mul_le_mul_of_nonneg_right
    (show ((2*(|i|+|j|+|k|)+(|folded n i|+|folded n j|+|folded n k|):ℤ):ℝ) ≤
      ((3*n:ℤ):ℝ) by exact_mod_cast total) M0
  have gap := mul_lt_mul_of_pos_left short (show (0:ℝ)<n by exact_mod_cast np)
  push_cast at main second cost
  linarith only [main,second,cost,gap]

private theorem half_unique {D : ℚ} (dn : D ≠ 0) {U W : Point D} {ell : ℝ}
    (e : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (same : (2:ℤ) • U = (2:ℤ) • W) : U = W := by
  by_contra h
  have cap := floor (U-W) (sub_ne_zero.mpr h)
  have sm : (2:ℤ) • (U-W) = 0 := by rw [zsmul_sub,same,sub_self]
  have hs := ratio_zsmul dn 2 (U-W)
  rw [sm,ratio_zero] at hs
  norm_num at hs
  linarith

/-- Every marked triple has saturation index one or two in the short window,
without any finite generation or regulator comparison as a hypothesis. -/
theorem index_one_or_two {D : ℚ} (dn : D ≠ 0) {P Q R : Point D} {ell M : ℝ}
    (e : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M) :
    saturationIndex (markedSpan P Q R) = 1 ∨
      ∃ W ∉ markedSpan P Q R, (2:ℤ) • W = P+Q+R ∧
        saturationIndex (markedSpan P Q R) = 2 := by
  let L := markedSpan P Q R
  change saturationIndex L = 1 ∨ ∃ W ∉ L, _ ∧ saturationIndex L = 2
  by_cases index : saturationIndex L = 1
  · exact Or.inl index
  · obtain ⟨V,v,w⟩ := outside_of_index_ne_one L index
    obtain ⟨W,wL,_,hW⟩ := half_coset_parity dn floor M0 short p q r w
      (double_mem_of_short dn floor M0 short p q r v)
    have wSat : W ∈ saturation L := ⟨2,by decide,by
      have h : (2:ℤ) • W ∈ L := ⟨1,1,1,by simpa using hW⟩
      exact_mod_cast h⟩
    refine Or.inr ⟨W,wL,hW, AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
      ⟨W,wSat,wL,?_⟩⟩
    intro X xSat
    by_cases x : X ∈ L
    · exact Or.inr x
    · obtain ⟨U,_,shift,hU⟩ := half_coset_parity dn floor M0 short p q r x
        (double_mem_of_short dn floor M0 short p q r xSat)
      rw [half_unique dn e floor (hU.trans hW.symm)] at shift
      have hh := L.add_mem shift (double_mem_of_short dn floor M0 short p q r wSat)
      exact Or.inl (by convert hh using 1; abel)

theorem index_one_of_very_short {D : ℚ} (dn : D ≠ 0) {P Q R : Point D} {ell M : ℝ}
    (e : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : 3*M < 4*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M) : saturationIndex (markedSpan P Q R) = 1 := by
  rcases index_one_or_two dn e floor M0 (by linarith) p q r with one|⟨W,w,h,_⟩
  · exact one
  · have := half_height_cost_of_outside dn floor w h
    linarith

theorem short_rank_three_index_two_iff {D : ℚ} (dn : D ≠ 0)
    {P Q R : Point D} {ell M : ℝ}
    (e : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M)
    (r : ratioCanonical dn R ≤ M)
    (ind : ∀ a b c : ℤ, a • P+b • Q+c • R = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    saturationIndex (markedSpan P Q R) = 2 ↔ ∃ W, (2:ℤ) • W = P+Q+R := by
  rcases index_one_or_two dn e floor M0 short p q r with one|⟨W,_,h,two⟩
  · constructor
    · omega
    · rintro ⟨W,h⟩
      have w : W ∈ saturation (markedSpan P Q R) := ⟨2,by decide,by
        have w : (2:ℤ) • W ∈ markedSpan P Q R := ⟨1,1,1,by simpa using h⟩
        exact_mod_cast w⟩
      exact (half_outside ind h ((saturationIndex_eq_one _).mp one ▸ w)).elim
  · exact ⟨fun _ => ⟨W,h⟩,fun _ => two⟩

/-- Two short generators span a saturated subgroup at the sharp threshold
`M < 2 ell`. This applies in particular to an independent marked pair. -/
theorem pair_index_one {D : ℚ} (dn : D ≠ 0) {P Q : Point D} {ell M : ℝ}
    (e : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X)
    (M0 : 0 ≤ M) (short : M < 2*ell)
    (p : ratioCanonical dn P ≤ M) (q : ratioCanonical dn Q ≤ M) :
    saturationIndex (markedSpan P Q 0) = 1 := by
  rcases index_one_or_two (R:=0) dn e floor M0 short p q (by simpa) with one|⟨W,w,h,_⟩
  · exact one
  · have cost := half_height_cost_of_outside dn floor w h
    rw [ratio_zero,add_zero] at cost
    linarith

#print axioms weighted_coset_floor
#print axioms double_mem_of_short
#print axioms index_one_or_two
#print axioms index_one_of_very_short
#print axioms short_rank_three_index_two_iff
#print axioms pair_index_one

/-- Convert the rank-three Hermite and Hadamard determinant estimates to a
normalized index bound. The two determinant comparisons are explicit inputs. -/
theorem rank_three_index_bound {I : ℕ} {ell M T detGram : ℝ}
    (e : 0 < ell) (M0 : 0 ≤ M) (cap : M ≤ T*ell)
    (hermite : (I:ℝ)^2*ell^3 ≤ 2*detGram) (hadamard : detGram ≤ M^3) :
    (I:ℝ)^2 ≤ 2*T^3 := by
  have T0 : 0 ≤ T := nonneg_of_mul_nonneg_left (M0.trans cap) e
  have h := pow_le_pow_left₀ M0 cap 3
  rw [mul_pow] at h
  apply (mul_le_mul_iff_right₀ (pow_pos e 3)).mp
  linarith only [hermite,hadamard,h]

theorem rank_three_index_lt_four {I : ℕ} {T : ℝ} (short : T < 2)
    (bound : (I:ℝ)^2 ≤ 2*T^3) : I < 4 := by
  have cub := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) short
  by_contra! h
  have j : (4:ℝ) ≤ I := by exact_mod_cast h
  nlinarith only [cub,bound,j,sq_nonneg ((I:ℝ)-4)]

#print axioms half_sum_identity
#print axioms third_sum_identity
#print axioms half_pair_floor
#print axioms half_pairing_bound
#print axioms saturationIndex_eq_det
#print axioms third_coset_floor
#print axioms half_coset_parity
#print axioms saturationIndex_eq_one
#print axioms index_ne_three
#print axioms index_two_iff
#print axioms half_height_cost
#print axioms rank_three_index_bound
#print axioms rank_three_index_lt_four

end OMA.SemiMagicCubes.WholeSquareAxialSaturation
