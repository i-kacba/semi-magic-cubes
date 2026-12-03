import WholeSquareSixShiftGlobal
import WholeSquareTranslationRepulsion

/-! Shifted rectangle masks and relative phases at a common-width prime. -/
namespace OMA.SemiMagicCubes.WholeSquarePhaseMaskTransfer
open ResearchClaims
open WholeSquareMixedCubicBand (lo hi ratio)
open WholeSquareSixShiftShared (cells remainder_digit)
open WholeSquareSixShiftGlobal (mask)
open WholeSquareParityRectangleShift (ShiftRep)
open scoped BigOperators
abbrev I := Fin 3

/-- The mask tests the cube-free digit of the reduced shifted numerator. -/
theorem mask_digit {g : Grid ℤ} (hg : g ∈ WholeSquarePrimitiveFiniteness.candidates)
    {p : ℕ} (hp : p.Prime) (i j : I) :
    (i,j) ∈ mask hg p ↔
      (Nat.factorization ((cells hg i j).a^3+2*(cells hg i j).b^3) p)%3 ≠ 0 := by
  have nz := (cells hg i j).d_ne
  have h : p ∣ (cells hg i j).d ↔ ((cells hg i j).d).factorization p ≠ 0 :=
    ⟨fun h => (hp.factorization_pos_of_dvd nz h).ne', Nat.dvd_of_factorization_pos⟩
  simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h]
  change (WholeSquareSixShiftShared.remainder _).factorization p ≠ 0 ↔ _
  rw [remainder_digit]
  rfl

/-- On the unit chart the mask digit is the valuation of the rational shift. -/
theorem representative_shift_value {p : ℕ} [Fact p.Prime] (x : ShiftRep) (unit : ¬p ∣ x.b) :
    padicValRat p (x.ratio^3+2) = ((x.a^3+2*x.b^3).factorization p : ℤ) := by
  have b : (x.b:ℚ) ≠ 0 := by exact_mod_cast x.b_pos.ne'
  have n : (0:ℚ) < (x.a:ℚ)^3+2*(x.b:ℚ)^3 := by positivity
  rw [WholeSquareSixShiftGlobal.cube_ratio]
  have e : (WholeSquareSixShiftGlobal.N x:ℚ)/WholeSquareSixShiftGlobal.D x+2 =
      ((x.a^3+2*x.b^3 : ℕ):ℚ)/(x.b:ℚ)^3 := by
    unfold WholeSquareSixShiftGlobal.N WholeSquareSixShiftGlobal.D
    push_cast
    field_simp
  rw [e, padicValRat.div (by push_cast; exact n.ne') (pow_ne_zero _ b),
    padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd unit]
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  simp

theorem physical_mask_value {g : Grid ℤ} (hg : g ∈ WholeSquarePrimitiveFiniteness.candidates)
    {p : ℕ} [Fact p.Prime] (i j : I) (unit : ¬p ∣ (cells hg i j).b) :
    (i,j) ∈ mask hg p ↔ padicValRat p ((ratio g i j)^3+2)%3 ≠ 0 := by
  have qr : (cells hg i j).ratio = ratio g i j := WholeSquareSixShiftShared.rep_ratio ..
  rw [←qr, representative_shift_value _ unit, mask_digit hg Fact.out i j]
  norm_cast

/-- The same oriented cross-ratio is used locally, without any real sign or
rationality assumption on its cube roots. -/
def rectangleRatio {F : Type} [Field F] (x : Grid F) (i j : I) : F :=
  x (lo i) (lo j)*x (hi i) (hi j)/(x (lo i) (hi j)*x (hi i) (lo j))

theorem cube_reading {F : Type} [Field F] (x : Grid F) (i j : I) :
    (rectangleRatio x i j)^3 = rectangleRatio (fun i j => x i j ^ 3) i j := by
  simp only [rectangleRatio, div_pow, mul_pow]

theorem ratio_bridge (g : Grid ℤ) (i j : I) :
    ratio g i j = rectangleRatio (fun u v => (g u v:ℚ)) i j := rfl

theorem reading_transpose {F : Type} [Field F] (x : Grid F) (i j : I) :
    rectangleRatio (fun u v => x v u) j i = rectangleRatio x i j := by
  unfold rectangleRatio
  congr 1
  apply mul_comm

/-- Exact transfer when the marked row is the first row of the pair.
Here `A,B` are primitive cube values and `U` is the first shifted cube value. -/
theorem marked_first {F : Type} [Field F] {A B D U V : F}
    (h : V = U+D*(B-A)) (b : B ≠ 0) (u : U ≠ 0) :
    A*V/(B*U)+2 = ((A+2*B)*U+A*D*(B-A))/(B*U) := by
  rw [h]
  field_simp
  ring

/-- When the marked row is later in the ordering, the cubic cross-ratio
is the reciprocal of the one with the marked row first. -/
theorem marked_last {F : Type} [Field F] {A B D U V : F}
    (h : V = U+D*(B-A)) (a : A ≠ 0) (v : V ≠ 0) :
    B*U/(A*V)+2 = ((B+2*A)*U+2*A*D*(B-A))/(A*V) := by
  field_simp
  rw [h]
  ring

theorem marked_first_physical {F : Type} [Field F] (X : Grid F) {A : I → F} {D : F}
    (mark : ∀ j, X 0 j = D*A j)
    (add : ∀ i c d, X i d-X i c = X 0 d-X 0 c)
    (dn : D ≠ 0) (an : ∀ j, A j ≠ 0) (un : ∀ i j, X i j ≠ 0)
    (i j : I) (hi0 : lo i = 0) :
    rectangleRatio X i j+2 =
      ((A (lo j)+2*A (hi j))*X (hi i) (lo j)+A (lo j)*D*(A (hi j)-A (lo j))) /
        (A (hi j)*X (hi i) (lo j)) := by
  have e := add (hi i) (lo j) (hi j)
  rw [mark,mark] at e
  have canc : rectangleRatio X i j = A (lo j)*X (hi i) (hi j)/(A (hi j)*X (hi i) (lo j)) := by
    rw [rectangleRatio, hi0, mark, mark]
    field_simp
  rw [canc]
  exact marked_first (by linear_combination e) (an _) (un _ _)

/-- Strictly below the correction depth, the shifted numerator has the
same valuation as the marked reading, independently of the partner row. -/
theorem stable_valuation {p : ℕ} [Fact p.Prime] {base corr denom : ℚ}
    (b : base ≠ 0) (c : corr ≠ 0) (d : denom ≠ 0)
    (lt : padicValRat p base < padicValRat p corr) (unit : padicValRat p denom = 0) :
    padicValRat p ((base+corr)/denom) = padicValRat p base := by
  have nz : base+corr ≠ 0 := by
    intro z
    have e : base = -corr := by linear_combination z
    rw [e, padicValRat.neg] at lt
    exact (lt_irrefl _ lt)
  rw [padicValRat.div nz d, padicValRat.add_eq_min nz b c lt.ne, min_eq_left lt.le, unit, sub_zero]

/-- At two unit cube values and below the correction depth, the exact
rational valuation is the marked linear combination of cubes. -/
theorem marked_first_valuation {p : ℕ} [Fact p.Prime] {A B D U V : ℚ}
    (h : V = U+D*(B-A)) (a : A ≠ 0) (b : B ≠ 0) (u : U ≠ 0) (d : D ≠ 0)
    (ab : B-A ≠ 0) (base : A+2*B ≠ 0)
    (va : padicValRat p A=0) (vb : padicValRat p B=0) (vu : padicValRat p U=0)
    (lt : padicValRat p (A+2*B) < padicValRat p D+padicValRat p (B-A)) :
    padicValRat p (A*V/(B*U)+2) = padicValRat p (A+2*B) := by
  have bv : padicValRat p ((A+2*B)*U) = padicValRat p (A+2*B) := by
    rw [padicValRat.mul base u,vu,add_zero]
  have cv : padicValRat p (A*D*(B-A)) = padicValRat p D+padicValRat p (B-A) := by
    rw [padicValRat.mul (mul_ne_zero a d) ab,padicValRat.mul a d,va,zero_add]
  have dv : padicValRat p (B*U) = 0 := by rw [padicValRat.mul b u,vb,vu,add_zero]
  rw [marked_first h b u, ← bv]
  apply stable_valuation (mul_ne_zero base u) (mul_ne_zero (mul_ne_zero a d) ab)
    (mul_ne_zero b u) _ dv
  rwa [bv,cv]

/-- All nine cubed readings survive arbitrary independent changes of root phase. -/
theorem phase_invariance {F : Type} [Field F] (x η : Grid F)
    (rot : ∀ i j, η i j ^ 3 = 1) (i j : I) :
    (rectangleRatio (fun i j => η i j*x i j) i j)^3+2 = (rectangleRatio x i j)^3+2 := by
  have e : (fun i j => (η i j*x i j)^3) = (fun i j => (x i j)^3) := by
    funext u v; rw [mul_pow, rot, one_mul]
  rw [cube_reading, cube_reading, e]

/-- A relative phase can be prescribed in every coordinate of the same
physical pair while keeping every cubed reading of the whole table. -/
theorem prescribe_pair {F : Type} [Field F] (x : Grid F) (η : I → F)
    (phase : ∀ j, η j^3=1) (same : ∀ j, x 2 j^3=x 1 j^3) :
    ∃ y : Grid F, (∀ i j, y i j^3=x i j^3) ∧
      (∀ j, y 1 j=x 1 j ∧ y 2 j=η j*y 1 j) ∧
      ∀ i j, (rectangleRatio y i j)^3+2=(rectangleRatio x i j)^3+2 := by
  let y (i j : I) := if i=2 then η j*x 1 j else x i j
  have c (i j : I) : y i j^3=x i j^3 := by
    unfold y
    split_ifs with h
    · rw [h,mul_pow,phase,one_mul,same]
    · rfl
  refine ⟨y,c,fun j => ⟨by simp [y],by simp [y]⟩,fun i j => ?_⟩
  have e : (fun u v => y u v^3)=(fun u v => x u v^3) := funext fun u => funext (c u)
  rw [cube_reading,cube_reading,e]

/-- Two marks have unit cross-readings with each other at a common-width
prime, after their row cubes have reduced to constant units. -/
theorem unit_pair_neutral {F : Type} [Field F] {u v : F}
    (un : u ≠ 0) (vn : v ≠ 0) (three : (3:F) ≠ 0) : u*v/(v*u)+2 ≠ 0 := by
  rw [mul_comm v u, div_self (mul_ne_zero un vn)]
  rwa [show (1:F)+2=3 by norm_num]

/-- A selected branch difference appears in every ordering of the opposite
sextic, with roles `H`, `K`, or `K-H`. -/
theorem opposite_six {u : I → ℤ} {D : ℤ} (h : D^3 ∣ u 2-u 1)
    (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let H := u j-u i
    let K := u k-u i
    D^9 ∣ 3^6*16^3*H^4*K^3*(K-H)^3 := by
  dsimp only
  have h' : D^3 ∣ u 1-u 2 := by simpa only [neg_sub] using dvd_neg.mpr h
  have hc {v : ℤ} (hh : D^3 ∣ v) : D^9 ∣ v^3 := by
    simpa only [← pow_mul] using pow_dvd_pow_of_dvd hh 3
  have H {v : ℤ} (hh : D^3 ∣ v) : D^9 ∣ v^4 := (hc hh).trans (pow_dvd_pow v (by decide))
  have drop (a b c : ℤ) : a ∣ b → a ∣ c*b := fun h => dvd_mul_of_dvd_right h c
  have diff (a b c : I) : u c-u a-(u b-u a) = u c-u b := by ring
  rw [diff]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals first
    | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (drop _ _ _ (H h)) _) _
    | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (drop _ _ _ (H h')) _) _
    | exact dvd_mul_of_dvd_left (drop _ _ _ (hc h)) _
    | exact dvd_mul_of_dvd_left (drop _ _ _ (hc h')) _
    | exact drop _ _ _ (hc h)
    | exact drop _ _ _ (hc h')

open WholeSquareSingleLineHeight (Line)

theorem physical_opposite_six {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (L : Line g) (M : Line (SixGaps.transpose g))
    {D : ℤ} (scale : D ∣ L.d) (gap : D^3 ∣ g 2 0^3-g 1 0^3)
    (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let H := M.a j^3-M.a i^3
    let K := M.a k^3-M.a i^3
    D^9 ∣ 3^6*16^3*H^4*K^3*(K-H)^3 := by
  exact opposite_six (u := fun i => M.a i^3)
    (WholeSquareTranslationRepulsion.transverse_branch_gap hg prim L M scale gap) i j k ij ik jk

/-- Cross-axis phase differences are the two directions of one array.
This constraint allows every relative triple on the active axis. -/
theorem phase_curl {A : Type} [AddCommGroup A] (x : Grid A) (c d : I) :
    (x 2 d-x 2 c)-(x 1 d-x 1 c)=(x 2 d-x 1 d)-(x 2 c-x 1 c) := by abel

theorem phase_curl_lift {A : Type} [AddCommGroup A] (α β : I → A) :
    ∃ x : Grid A, (∀ j, x 2 j-x 1 j=α j) ∧
      ∀ c d, x 1 d-x 1 c=β d-β c ∧
        x 2 d-x 2 c=(β d-β c)+(α d-α c) := by
  refine ⟨fun i j => if i=2 then β j+α j else β j, ?_, ?_⟩
  · intro j; simp
  · intro c d; simp; abel

/-- Opposite contents divide the same corner. Two bounded real start
windows at the first row and first column already bound the full height. -/
theorem corner_windows {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (L : Line g) (M : Line (SixGaps.transpose g))
    (lr : L.r=0) (mr : M.r=0) {R S : ℝ} (rp : 0 < R) (sp : 0 < S)
    (rh : (g 2 0:ℝ) ≤ R*L.d) (rv : (g 0 2:ℝ) ≤ S*M.d) :
    (M.d:ℝ) ≤ R ∧ (L.d:ℝ) ≤ S ∧ (g 2 2:ℝ)^3 ≤ 2*(R*S)^3 := by
  have col (i : I) : M.d ∣ g i 0 := by
    have e := M.eq i
    change g i M.r=M.d*M.a i at e
    rw [mr] at e
    exact ⟨_,e⟩
  have row : L.d ∣ g 0 0 := by
    have e := L.eq 0
    rw [lr] at e
    exact ⟨_,e⟩
  have cp := (WholeSquareRunge.Joint.perpendicular_divides hg prim L col).1
  have joint : L.d*M.d ∣ g 0 0 := cp.symm.mul_dvd row (col 0)
  have corner : (L.d:ℝ)*M.d ≤ (g 0 0:ℝ) := by
    exact_mod_cast Int.le_of_dvd (hg.2.1 0 0) joint
  have lowh : (g 0 0:ℝ) ≤ g 2 0 := by exact_mod_cast (hg.2.2.2.1 0 (by decide : (0:I)<2)).le
  have lowv : (g 0 0:ℝ) ≤ g 0 2 := by exact_mod_cast (hg.2.2.1 0 (by decide : (0:I)<2)).le
  have lp : (0:ℝ)<L.d := by exact_mod_cast L.pos
  have mp : (0:ℝ)<M.d := by exact_mod_cast M.pos
  have mh : (M.d:ℝ)≤R := (mul_le_mul_iff_right₀ lp).mp (by linarith only [corner,lowh,rh])
  have lv : (L.d:ℝ)≤S := (mul_le_mul_iff_right₀ mp).mp (by linarith only [corner,lowv,rv])
  have t₁ := rh.trans (mul_le_mul_of_nonneg_left lv rp.le)
  have t₂ : (g 0 2:ℝ)≤R*S := by
    rw [mul_comm R S]
    exact rv.trans (mul_le_mul_of_nonneg_left mh sp.le)
  have nonneg (i j : I) : (0:ℝ)≤g i j := by exact_mod_cast (hg.2.1 i j).le
  have rect : (g 2 2:ℝ)^3+(g 0 0:ℝ)^3= (g 0 2:ℝ)^3+(g 2 0:ℝ)^3 := by
    exact_mod_cast AxialSearch.rectangle hg 2 0 2 0
  refine ⟨mh,lv,?_⟩
  linarith only [rect,pow_le_pow_left₀ (nonneg 2 0) t₁ 3,
    pow_le_pow_left₀ (nonneg 0 2) t₂ 3,pow_nonneg (nonneg 0 0) 3]

/-- Contact depth four per unit of log-width cannot beat the joint
leading height budgets simultaneously at the first row and column. -/
theorem leading_corner_margins {u v θ φ : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v)
    (th : θ ≤ 1) (ph : φ ≤ 1) :
    ¬ ((22/9)*(u+v)<4*θ*u ∧ (22/9)*(u+v)<4*φ*v) := by
  rintro ⟨h,k⟩
  have a := mul_le_mul_of_nonneg_right th up
  have b := mul_le_mul_of_nonneg_right ph vp
  linarith only [a,b,h,k,up,vp]

/-- Integer representatives already give exact depth one at both hits. -/
theorem four_hit_seed :
    let a : I → ℤ := ![28,11,1]
    (31:ℤ) ∣ a 0^3+2*a 1^3 ∧ ¬(31:ℤ)^2 ∣ a 0^3+2*a 1^3 ∧
    (31:ℤ) ∣ a 1^3+2*a 2^3 ∧ ¬(31:ℤ)^2 ∣ a 1^3+2*a 2^3 ∧
    ¬(31:ℤ) ∣ a 0^3+2*a 2^3 := by decide

private def firstHit (a : I → ZMod 31) (i j : I) : Prop :=
  lo i=0 ∧ a (lo j)^3+2*a (hi j)^3=0

private def lastHit (a : I → ZMod 31) (i j : I) : Prop :=
  hi i=2 ∧ a (hi j)^3+2*a (lo j)^3=0

theorem first_and_last_profiles :
    (∀ i j, firstHit ![28,11,1] i j ↔ i≠0 ∧ j≠1) ∧
    (∀ i j, lastHit ![1,11,28] i j ↔ i≠2 ∧ j≠1) ∧
    (∀ i j, firstHit ![11,2,1] i j ↔ i≠0 ∧ j=1) := by
  unfold firstHit lastHit
  decide +kernel

theorem all_nine_profiles : ∀ i j,
    firstHit ![28,11,1] i j ∨ lastHit ![1,11,28] i j ∨
    firstHit ![28,11,1] j i ∨ lastHit ![1,11,28] j i ∨ firstHit ![11,2,1] i j := by
  intro i j
  simp only [first_and_last_profiles.1,first_and_last_profiles.2.1,first_and_last_profiles.2.2]
  fin_cases i <;> fin_cases j <;> decide

/-- The three quotient phases are independent reductions of the same
relative triple. In particular balancing the triple balances each quotient. -/
def quotientPhases (x : I → ZMod 3) : I → ZMod 3 :=
  ![x 0+x 1-x 2, x 0+x 2-x 1, x 1+x 2-x 0]

theorem quotient_phases_bijective : Function.Bijective quotientPhases := by decide

/-- The weights on both axes can have identical mass on each of the 27
labels. The mask profile and branch conditions are checked separately. -/
theorem uniform_profiles (W : Bool → ℝ) (pos : ∀ b, 0 < W b) :
    ∃ weight : Bool → (I → ZMod 3) → ℝ,
      (∀ b α, 0 < weight b α ∧ weight b α = W b/27) ∧
      (∀ b, ∑ α, weight b α = W b) ∧
      (∀ b α, weight b α < (11/18)*W b) := by
  classical
  refine ⟨fun b _ => W b/27, fun b _ => ⟨div_pos (pos b) (by norm_num), rfl⟩, ?_, ?_⟩
  · intro b
    have c : Fintype.card (I → ZMod 3) = 27 := by decide
    rw [Finset.sum_const,Finset.card_univ,c,nsmul_eq_mul]
    ring
  · intro b _; linarith [pos b]

/-- Perturbing equal weights by at most `E` preserves the stated upper
bound on the matched share. This applies after conjugate split weights
have been combined for each label. -/
theorem near_uniform_share (weight : (I → ZMod 3) → ℝ) {T E : ℝ} (tp : 0 < T)
    (low : ∀ α, T ≤ weight α) (high : ∀ α, weight α ≤ T+E) (α : I → ZMod 3) :
    weight α/(∑ β, weight β) ≤ (T+E)/(27*T) := by
  classical
  have c : Fintype.card (I → ZMod 3) = 27 := by decide
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun β (_ : β ∈ (Finset.univ : Finset (I → ZMod 3))) => low β)
  rw [Finset.sum_const,Finset.card_univ,c,nsmul_eq_mul] at h
  exact div_le_div_of_nonneg_right (high α) ((by positivity : 0 < (27:ℝ)*T).le.trans h)
    |>.trans (div_le_div_of_nonneg_left (tp.le.trans ((low α).trans (high α)))
      (by positivity) h)

#print axioms mask_digit
#print axioms representative_shift_value
#print axioms physical_mask_value
#print axioms cube_reading
#print axioms ratio_bridge
#print axioms reading_transpose
#print axioms marked_first
#print axioms marked_last
#print axioms marked_first_physical
#print axioms stable_valuation
#print axioms marked_first_valuation
#print axioms phase_invariance
#print axioms prescribe_pair
#print axioms unit_pair_neutral
#print axioms opposite_six
#print axioms physical_opposite_six
#print axioms phase_curl
#print axioms phase_curl_lift
#print axioms corner_windows
#print axioms leading_corner_margins
#print axioms four_hit_seed
#print axioms first_and_last_profiles
#print axioms all_nine_profiles
#print axioms quotient_phases_bijective
#print axioms uniform_profiles
#print axioms near_uniform_share
end OMA.SemiMagicCubes.WholeSquarePhaseMaskTransfer
