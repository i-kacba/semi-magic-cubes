import WholeSquareInertRectangleLossLocal
import WholeSquareLineResidual

/-! Exact prime-power loss at a rectangular nonunit block in any position. -/
namespace OMA.SemiMagicCubes.WholeSquareInertRectangleLoss

open ResearchClaims NonunitGapDeterminant WholeSquareMixedMinor WholeSquareMixedVandermonde

def relabel (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) : Grid ℤ :=
  fun i j => g (r i) (c j)

private theorem add_relabel {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Equiv.Perm (Fin 3)) :
    SixGaps.AdditiveCubes (relabel g r c) := by
  intro i j
  dsimp only [relabel]
  linear_combination AxialSearch.rectangle hg (r i) (r 0) (c j) (c 0)

private theorem inj_relabel {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Equiv.Perm (Fin 3)) :
    (relabel g r c).Injective2 := by
  intro i j k l h
  exact ⟨r.injective (hg.1 h).1, c.injective (hg.1 h).2⟩

private theorem minor_det (g : Grid ℤ) :
    minor g = (Matrix.of fun i j => g i j+1).det - (Matrix.of g).det := by
  simp only [minor, m, Matrix.det_fin_three, Matrix.of_apply,
    show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

private theorem minor_relabel (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) :
    minor (relabel g r c) = (Equiv.Perm.sign c : ℤˣ) * ((Equiv.Perm.sign r : ℤˣ) * minor g) := by
  have det_regrid (G : Grid ℤ) : (regrid G r c).det =
      (Equiv.Perm.sign c : ℤˣ) * ((Equiv.Perm.sign r : ℤˣ) * (Matrix.of G).det) := by
    rw [show regrid G r c = (((Matrix.of G).submatrix r id).submatrix id c) from rfl,
      Matrix.det_permute', Matrix.det_permute]
    simp
  rw [minor_det (relabel g r c), minor_det g]
  change (regrid (fun i j => g i j+1) r c).det - (regrid g r c).det = _
  rw [det_regrid, det_regrid, mul_sub, mul_sub]

private theorem relabel_minor_dvd (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) (n : ℤ) :
    n ∣ minor (relabel g r c) ↔ n ∣ minor g := by
  rw [minor_relabel]
  simp only [Units.dvd_mul_left]

private theorem gap_coordinates {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    SixGaps.gapProduct g = delta (fun a => g a j ^ 3) * delta (fun b => g i b ^ 3) := by
  have row (a b : Fin 3) : g b 0 ^ 3 - g a 0 ^ 3 = g b j ^ 3 - g a j ^ 3 := by
    linear_combination AxialSearch.rectangle hg a b j 0
  have col (a b : Fin 3) : g 0 b ^ 3 - g 0 a ^ 3 = g i b ^ 3 - g i a ^ 3 := by
    linear_combination AxialSearch.rectangle hg i 0 a b
  simp only [SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose, Fin.prod_univ_three,
    indexPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, delta, row 0 1, row 1 2, row 0 2,
    col 0 1, col 1 2, col 0 2]
  ring

variable {p : ℕ} [hp : Fact p.Prime]
local notation "v" => padicValInt p
local notation "π" => (p : ℤ)

omit hp in
private theorem delta_val_relabel (a : Fin 3 → ℤ) (r : Equiv.Perm (Fin 3)) :
    v (delta (a ∘ r)) = v (delta a) := by
  have e (b : Fin 3 → ℤ) : delta b = (Matrix.vandermonde b).det := by
    simp [delta, Matrix.vandermonde, Matrix.det_fin_three]
    ring
  rw [e, e, show Matrix.vandermonde (a ∘ r) = (Matrix.vandermonde a).submatrix r id from rfl,
    Matrix.det_permute]
  simp [padicValInt, Int.natAbs_mul]

private theorem delta_val {a : Fin 3 → ℤ} (inj : Function.Injective a) :
    delta a ≠ 0 ∧ v (delta a) = v (a 1-a 0)+v (a 2-a 1)+v (a 2-a 0) := by
  have nz {i k : Fin 3} (h : i ≠ k) : a i-a k ≠ 0 := sub_ne_zero.mpr (inj.ne h)
  have h₁ := nz (by decide : (1 : Fin 3) ≠ 0)
  have h₂ := nz (by decide : (2 : Fin 3) ≠ 1)
  have h₃ := nz (by decide : (2 : Fin 3) ≠ 0)
  refine ⟨mul_ne_zero (mul_ne_zero h₁ h₂) h₃, ?_⟩
  rw [delta, padicValInt.mul (mul_ne_zero h₁ h₂) h₃, padicValInt.mul h₁ h₂]

private theorem val_unit_gap {x y : ℤ} (hx : π ∣ x) (hy : ¬ π ∣ y) :
    v (y^3-x^3)=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro d
  have e : π ∣ y^3 := by
    simpa using dvd_add d (dvd_pow hx (by decide : (3 : ℕ) ≠ 0))
  exact hy ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow e)

/-- Only the two edges of the nonunit block contribute to the gap valuation. -/
theorem gap_valuation {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r c : Equiv.Perm (Fin 3)} (h : Block p (relabel g r c)) :
    v (SixGaps.gapProduct g) =
      v (diagonalDiff (relabel g r c)) + 2*diagonalDepth p (relabel g r c) := by
  let f := relabel g r c
  let a := fun i => g i (c 0)^3
  let b := fun j => g (r 0) j^3
  have cub : Function.Injective (fun x : ℤ => x^3) :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective
  have ha : Function.Injective a := fun _ _ he => (hg.1 (cub he)).1
  have hb : Function.Injective b := fun _ _ he => (hg.1 (cub he)).2
  rw [gap_coordinates hg (r 0) (c 0)]
  change v (delta a*delta b) = _
  rw [padicValInt.mul (delta_val (p := p) ha).1 (delta_val (p := p) hb).1,
    ← delta_val_relabel (p := p) a r, ← delta_val_relabel (p := p) b c,
    (delta_val (p := p) (ha.comp r.injective)).2, (delta_val (p := p) (hb.comp c.injective)).2]
  change v (vertical f) + v (f 2 0^3-f 1 0^3) + v (f 2 0^3-f 0 0^3) +
    (v (horizontal f) + v (f 0 2^3-f 0 1^3) + v (f 0 2^3-f 0 0^3)) = _
  have ar : π ∣ f 0 0 := h.inside 0 0
  have br : π ∣ f 0 1 := h.inside 0 1
  have cr : π ∣ f 1 0 := h.inside 1 0
  have ur : ¬ π ∣ f 0 2 := h.top 0
  have uc : ¬ π ∣ f 2 0 := h.left 0
  rw [val_unit_gap cr uc, val_unit_gap ar uc, val_unit_gap br ur, val_unit_gap ar ur]
  have e := (diagonal_gap_valuation (p := p) (add_relabel hg r c)
    (fun i j => hg.2.1 (r i) (c j)) (inj_relabel hg r c) hi).2
  change v (horizontal f)+v (vertical f) = v (diagonalDiff f)+2*diagonalDepth p f at e
  change v (vertical f)+0+0+(v (horizontal f)+0+0) = v (diagonalDiff f)+2*diagonalDepth p f
  simpa only [add_zero] using (add_comm (v (vertical f)) (v (horizontal f))).trans e

private theorem depth_le {z : ℤ} (hz : z ≠ 0) {n : ℕ} (dv : π^n ∣ z) : n ≤ v z :=
  ((padicValInt_dvd_iff _ _).mp dv).resolve_left hz

omit hp in
private theorem power_dvd {z : ℤ} {n : ℕ} (h : n ≤ v z) : π^n ∣ z :=
  (pow_dvd_pow _ h).trans (padicValInt_dvd _)

private theorem val_gcd {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (Int.gcd x y : ℤ) = min (v x) (v y) := by
  have hc : (Int.gcd x y : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  apply le_antisymm
  · exact le_min (depth_le hx ((padicValInt_dvd (Int.gcd x y : ℤ)).trans (Int.gcd_dvd_left _ _)))
      (depth_le hy ((padicValInt_dvd (Int.gcd x y : ℤ)).trans (Int.gcd_dvd_right _ _)))
  · exact depth_le hc (Int.dvd_coe_gcd (power_dvd (min_le_left _ _)) (power_dvd (min_le_right _ _)))

private theorem residual_val {g : Grid ℤ} (hg : SortedRootGrid g) :
    v (residual g) = v (SixGaps.gapProduct g)-min (v (SixGaps.gapProduct g)) (v (minor g)) := by
  have Δp := (ResidualGapProduct.gapProduct_pos hg).ne'
  have Kp := (minor_pos_int hg).ne'
  have cp : captured g ≠ 0 := by unfold captured; exact_mod_cast (Int.gcd_pos_of_ne_zero_left (minor g) Δp).ne'
  have e := congrArg (padicValInt p) (residual_factor g)
  rw [padicValInt.mul cp (residual_pos hg).ne'] at e
  have c := val_gcd (p := p) Δp Kp
  change v (captured g) = _ at c
  omega

/-- The diagonal loss plus the missing depth at the opposite corner bounds the residual. -/
theorem residual_valuation_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r c : Equiv.Perm (Fin 3)} (h : Block p (relabel g r c)) :
    v (residual g) ≤
      2*diagonalDepth p (relabel g r c) +
        (leastDepth p (relabel g r c)-oppositeDepth p (relabel g r c)) := by
  let f := relabel g r c
  let n := v (diagonalDiff f)
  let t := leastDepth p f
  let τ := oppositeDepth p f
  have close : π^(n-(t-τ)) ∣ minor f+diagonalDiff f :=
    (minor_congruence (add_relabel hg r c) (fun i j => hg.2.1 (r i) (c j)) (inj_relabel hg r c) hi h).1
  have dP : π^(n-(t-τ)) ∣ diagonalDiff f := power_dvd (Nat.sub_le _ _)
  have dK : π^(n-(t-τ)) ∣ minor g := by
    apply (relabel_minor_dvd g r c _).mp
    simpa using dvd_sub close dP
  have credit := depth_le (minor_pos_int hg).ne' dK
  have hΔ := gap_valuation hg hi h
  change v (SixGaps.gapProduct g) = n + 2 * diagonalDepth p f at hΔ
  rw [residual_val hg, hΔ]
  change _ ≤ 2*diagonalDepth p f+(t-τ)
  omega

/-- A deeper opposite corner leaves exactly the diagonal loss. -/
theorem exact_loss {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r c : Equiv.Perm (Fin 3)} (h : Block p (relabel g r c))
    (deep : leastDepth p (relabel g r c) < oppositeDepth p (relabel g r c)) :
    v (minor g) = v (SixGaps.gapProduct g)-2*diagonalDepth p (relabel g r c) ∧
      v (residual g) = 2*diagonalDepth p (relabel g r c) := by
  let f := relabel g r c
  let n := v (diagonalDiff f)
  have np := (diagonal_gap_valuation (p := p) (add_relabel hg r c)
    (fun i j => hg.2.1 (r i) (c j)) (inj_relabel hg r c) hi).1
  have close : π^(n+1) ∣ minor f+diagonalDiff f :=
    (minor_congruence (add_relabel hg r c) (fun i j => hg.2.1 (r i) (c j)) (inj_relabel hg r c) hi h).2 deep
  have dP : π^n ∣ diagonalDiff f := padicValInt_dvd _
  have dK : π^n ∣ minor g := by
    apply (relabel_minor_dvd g r c _).mp
    simpa using dvd_sub ((pow_dvd_pow π (Nat.le_succ n)).trans close) dP
  have dk : ¬ π^(n+1) ∣ minor g := by
    intro hd
    have d := dvd_sub close ((relabel_minor_dvd g r c _).mpr hd)
    have impossible := depth_le np (show π^(n+1) ∣ diagonalDiff f by simpa [f] using d)
    change n+1 ≤ n at impossible
    omega
  have lo := depth_le (minor_pos_int hg).ne' dK
  have up : ¬ n+1 ≤ v (minor g) := fun h => dk (power_dvd h)
  have vn : v (minor g) = n := by omega
  have hΔ := gap_valuation hg hi h
  change v (SixGaps.gapProduct g) = n + 2*diagonalDepth p f at hΔ
  change v (minor g) = v (SixGaps.gapProduct g)-2*diagonalDepth p f ∧
    v (residual g) = 2*diagonalDepth p f
  rw [vn, residual_val hg, vn, hΔ]
  omega

private theorem transpose_minor (g : Grid ℤ) :
    minor (SixGaps.transpose g) = minor g := by
  simp only [minor, m, SixGaps.transpose]
  ring

theorem residual_valuation_bound_transpose {g : Grid ℤ} (hg : SortedRootGrid g)
    (hi : p % 3 = 2) {r c : Equiv.Perm (Fin 3)} (h : Block p (relabel (SixGaps.transpose g) r c)) :
    v (residual g) ≤
      2*diagonalDepth p (relabel (SixGaps.transpose g) r c) +
        (leastDepth p (relabel (SixGaps.transpose g) r c)-oppositeDepth p (relabel (SixGaps.transpose g) r c)) := by
  rw [← WholeSquareLineResidual.residual_transpose g]
  exact residual_valuation_bound (AxialSearch.transpose_grid hg) hi h

theorem exact_loss_transpose {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r c : Equiv.Perm (Fin 3)} (h : Block p (relabel (SixGaps.transpose g) r c))
    (deep : leastDepth p (relabel (SixGaps.transpose g) r c) <
      oppositeDepth p (relabel (SixGaps.transpose g) r c)) :
    v (minor g) = v (SixGaps.gapProduct g)-2*diagonalDepth p (relabel (SixGaps.transpose g) r c) ∧
      v (residual g) = 2*diagonalDepth p (relabel (SixGaps.transpose g) r c) := by
  have gap : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
  have e := exact_loss (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg) hi h deep
  rwa [transpose_minor, gap, WholeSquareLineResidual.residual_transpose] at e

/-- At the inert prime 2 the opposite corner is itself nonunit. -/
theorem two_dvd_opposite {g : Grid ℤ} (hg : SortedRootGrid g) {r c : Equiv.Perm (Fin 3)}
    (h : Block 2 (relabel g r c)) : (2 : ℤ) ∣ relabel g r c 2 2 := by
  let f := relabel g r c
  have two (x : ℤ) : (x : ZMod 2) = 0 ↔ (2 : ℤ) ∣ x :=
    ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  have c3 (x : ZMod 2) : x^3=x := by revert x; decide
  have one (x : ZMod 2) (hx : x ≠ 0) : x=1 := by revert x; decide
  have h0 : (f 0 0 : ZMod 2) = 0 := (two _).mpr (h.inside 0 0)
  have h1 : (f 0 2 : ZMod 2) = 1 := one _ (fun e => h.top 0 ((two _).mp e))
  have h2 : (f 2 0 : ZMod 2) = 1 := one _ (fun e => h.left 0 ((two _).mp e))
  apply (two _).mp
  have h := add_relabel hg r c 2 2
  change f 2 2 ^3+f 0 0^3=f 2 0^3+f 0 2^3 at h
  have e := congrArg (Int.castRingHom (ZMod 2)) h
  change (↑(f 2 2^3+f 0 0^3) : ZMod 2) = ↑(f 2 0^3+f 0 2^3) at e
  push_cast at e
  simpa only [c3, h0, h1, h2, add_zero, show (1 : ZMod 2)+1=0 by decide] using e

/-- Gcd of the roots of the marked two by two rectangle. -/
def rectangleGcd (g : Grid ℤ) : ℤ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

/-- Gcd of the two opposite-corner products. -/
def diagonalGcd (g : Grid ℤ) : ℤ :=
  Int.gcd (g 0 0*g 1 1) (g 0 1*g 1 0)

def rectangleCharge (g : Grid ℤ) : ℤ :=
  (diagonalGcd g)^2 * (rectangleGcd g / (Int.gcd (rectangleGcd g) (g 2 2) : ℤ))

theorem rectangle_charge_valuation {g : Grid ℤ} (h : ∀ i j, 0 < g i j) :
    v (rectangleCharge g) = 2*diagonalDepth p g+(leastDepth p g-oppositeDepth p g) := by
  let A : ℤ := Int.gcd (g 0 0) (g 0 1)
  let B : ℤ := Int.gcd (g 1 0) (g 1 1)
  have Az : A ≠ 0 := by
    change (Int.gcd (g 0 0) (g 0 1) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (g 0 1) (h 0 0).ne').ne'
  have Bz : B ≠ 0 := by
    change (Int.gcd (g 1 0) (g 1 1) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (g 1 1) (h 1 0).ne').ne'
  have rz : rectangleGcd g ≠ 0 := by
    change (Int.gcd A B : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left B Az).ne'
  have va : v A = min (v (g 0 0)) (v (g 0 1)) := val_gcd (h 0 0).ne' (h 0 1).ne'
  have vb : v B = min (v (g 1 0)) (v (g 1 1)) := val_gcd (h 1 0).ne' (h 1 1).ne'
  have vr : v (rectangleGcd g) = leastDepth p g := by
    have e := val_gcd (p := p) Az Bz
    change v (rectangleGcd g) = min (v A) (v B) at e
    simpa only [va,vb,leastDepth] using e
  have ha := mul_ne_zero (h 0 0).ne' (h 1 1).ne'
  have hb := mul_ne_zero (h 0 1).ne' (h 1 0).ne'
  have dz : diagonalGcd g ≠ 0 := by
    change (Int.gcd (g 0 0*g 1 1) (g 0 1*g 1 0) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (g 0 1*g 1 0) ha).ne'
  have vd : v (diagonalGcd g) = diagonalDepth p g := val_gcd ha hb
  let C : ℤ := Int.gcd (rectangleGcd g) (g 2 2)
  let W : ℤ := rectangleGcd g / C
  have fac : C*W = rectangleGcd g := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have Cz : C ≠ 0 := by
    change (Int.gcd (rectangleGcd g) (g 2 2) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (g 2 2) rz).ne'
  have Wz : W ≠ 0 := fun hw => rz (by rw [← fac,hw,mul_zero])
  have cv : v C = min (leastDepth p g) (oppositeDepth p g) := by
    have e := val_gcd (p := p) rz (h 2 2).ne'
    change v C = min (v (rectangleGcd g)) (oppositeDepth p g) at e
    rwa [vr] at e
  have wv := congrArg (padicValInt p) fac
  rw [padicValInt.mul Cz Wz, cv, vr] at wv
  change v ((diagonalGcd g)^2*W) = _
  rw [padicValInt.mul (pow_ne_zero _ dz) Wz, WholeSquareBlackboard.padicValInt_pow dz, vd]
  omega

theorem rectangle_prime_power_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r c : Equiv.Perm (Fin 3)} (h : Block p (relabel g r c)) :
    π^v (residual g) ∣ rectangleCharge (relabel g r c) := by
  apply power_dvd
  rw [rectangle_charge_valuation (p := p) (g := relabel g r c) (fun i j => hg.2.1 (r i) (c j))]
  exact residual_valuation_bound hg hi h

/-- The lcm runs over the nine choices of rectangle, with both orders of its rows and columns. -/
def rectangleLCM (g : Grid ℤ) : ℤ :=
  Finset.univ.lcm fun rc : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
    rectangleCharge (relabel g rc.1 rc.2)

theorem rectangle_prime_part_dvd_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (support : ∀ p ∈ S, p.Prime ∧ p % 3 = 2 ∧
      ∃ r c : Equiv.Perm (Fin 3), Block p (relabel g r c)) :
    (∏ p ∈ S, (p : ℤ)^padicValInt p (residual g)) ∣ rectangleLCM g := by
  apply DeterminantCredit.combine_primes
  · exact fun p hp => (support p hp).1
  · intro p hp
    obtain ⟨prime,hi,r,c,h⟩ := support p hp
    let : Fact p.Prime := ⟨prime⟩
    exact (rectangle_prime_power_dvd hg hi h).trans (Finset.dvd_lcm (Finset.mem_univ (r,c)))

#print axioms gap_valuation
#print axioms residual_valuation_bound
#print axioms exact_loss
#print axioms residual_valuation_bound_transpose
#print axioms exact_loss_transpose
#print axioms two_dvd_opposite
#print axioms rectangle_charge_valuation
#print axioms rectangle_prime_power_dvd
#print axioms rectangle_prime_part_dvd_lcm

end OMA.SemiMagicCubes.WholeSquareInertRectangleLoss
