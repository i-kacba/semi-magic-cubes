import WholeSquareNumeratorNormMedian

/-! The exact reduced numerator in terms of all eighteen quadratic norms. -/
namespace OMA.SemiMagicCubes.WholeSquareNumeratorNormMedian

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareQuarticNumerator WholeSquareRamifiedCofactor WholeSquarePhasePartition
open WholeSquareOmittedGapNumerator (remainder_pos remainder_dvd same_remainder)
open WholeSquareGapRemainder (remainder)
open scoped BigOperators

private theorem both_pos {g : Grid ℤ} (hg : SortedRootGrid g) {a : Grid ℤ → Fin 3 → ℤ}
    (h : ∀ {f}, SortedRootGrid f → ∀ i, 0<a f i) : 0<both g a :=
  mul_pos (Finset.prod_pos fun i _ => h hg i)
    (Finset.prod_pos fun i _ => h (AxialSearch.transpose_grid hg) i)

theorem packet_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<packet g := by
  have e := full_step_balance hg
  have up : 0<stepGcds g := both_pos hg fun hf i => by
    exact_mod_cast Nat.pos_of_ne_zero (gcdThree_ne_zero (pair_nz hf i 0).1)
  exact pos_of_mul_pos_right (e ▸ mul_pos (pow_pos (ResidualGapProduct.gapProduct_pos hg) 2) up)
    (steps_pos hg).le

theorem numerator_eq {g : Grid ℤ} (hg : SortedRootGrid g) (V : ℤ) (vn : V≠0) :
    numerator g (V^2)=remainder (packet g) (charge g V) := by
  have dp := ResidualGapProduct.gapProduct_pos hg
  have kp := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have wp : 0<weight g := mul_pos (pow_pos kp 2) (steps_pos hg)
  have up : 0<stepGcds g := both_pos hg fun hf i => by
    exact_mod_cast Nat.pos_of_ne_zero (gcdThree_ne_zero (pair_nz hf i 0).1)
  apply same_remainder (pow_pos dp 2) (packet_pos hg) _ (mul_ne_zero (pow_ne_zero _ vn) wp.ne')
    (mul_ne_zero up.ne' (pow_ne_zero _ (mul_ne_zero kp.ne' vn)))
  simp only [weight]
  linear_combination (minor g * (Matrix.of g).det * V)^2 * full_step_balance hg

theorem residual_eq {g : Grid ℤ} (hg : SortedRootGrid g) {V : ℤ} (vn : V≠0) :
    remainder (numerator g 1) (V^2) = remainder (packet g) (charge g V) := by
  rw [← numerator_eq hg V vn]
  have dp := pow_pos (ResidualGapProduct.gapProduct_pos hg) 2
  have np : 0<numerator g 1 := remainder_pos dp
  have nv : 0<numerator g (V^2) := remainder_pos dp
  have h (k : ℤ) : remainder (numerator g 1) (V^2) ∣ k ↔ numerator g (V^2) ∣ k := by
    rw [remainder_dvd np]
    unfold numerator
    rw [remainder_dvd dp,remainder_dvd dp,one_mul]
    ring_nf
  exact le_antisymm (Int.le_of_dvd nv ((h _).mpr dvd_rfl))
    (Int.le_of_dvd (remainder_pos np) ((h _).mp dvd_rfl))

def cancelled (g : Grid ℤ) (V : ℤ) : ℤ := Int.gcd (packet g) (charge g V)

theorem actual_balance {g : Grid ℤ} (hg : SortedRootGrid g) {V : ℤ} (vn : V≠0) :
    (numerator g (V^2) * cancelled g V)^2 * medianQuotient g = allNorms g * normGcds g := by
  rw [numerator_eq hg V vn]
  unfold remainder cancelled
  rw [Int.ediv_mul_cancel (Int.gcd_dvd_left ..)]
  exact (full_norm_balance hg).symm

theorem norm_cap {g : Grid ℤ} (hg : SortedRootGrid g) : allNorms g ≤ (3*(g 2 2)^2)^18 := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      (∏ i : Fin 3, ∏ j : Fin 3, (q f i j : ℤ)) ≤ (3*(f 2 2)^2)^9 := by
    have top (i j : Fin 3) : f i j≤f 2 2 :=
      ((hf.2.2.1 i).monotone (by omega)).trans ((hf.2.2.2.1 2).monotone (by omega))
    have cap (i j : Fin 3) : (q f i j : ℤ) ≤ 3*(f 2 2)^2 := by
      rw [q_cast hf]
      let a := (SixGapSharpness.indexPair i).1
      let b := (SixGapSharpness.indexPair i).2
      change f a j ^2 + f a j*f b j+f b j^2 ≤ _
      nlinarith only [pow_le_pow_left₀ (hf.2.1 a j).le (top a j) 2,
        pow_le_pow_left₀ (hf.2.1 b j).le (top b j) 2,
        mul_le_mul (top a j) (top b j) (hf.2.1 b j).le (hf.2.1 2 2).le]
    calc
      _ ≤ ∏ _i : Fin 3, ∏ _j : Fin 3, 3*(f 2 2)^2 := Finset.prod_le_prod
        (fun i _ => Finset.prod_nonneg (fun _ _ => Int.natCast_nonneg _))
        (fun i _ => Finset.prod_le_prod (fun _ _ => Int.natCast_nonneg _) (fun j _ => cap i j))
      _ = _ := by simp only [Fin.prod_univ_three]; ring
  have nn : 0≤∏ i : Fin 3, ∏ j : Fin 3, (q (SixGaps.transpose g) i j : ℤ) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _
  calc
    _ ≤ (3*(g 2 2)^2)^9 * (3*(g 2 2)^2)^9 :=
      mul_le_mul (axis hg) (axis (f:=SixGaps.transpose g) (AxialSearch.transpose_grid hg)) nn (by positivity)
    _ = _ := by ring

/-- All six triples share the joint primitive norm saving. -/
theorem whole_saving {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {V : ℤ} (vn : V≠0) :
    16*(numerator g (V^2)*cancelled g V)^10 * medianQuotient g ^5 <
      3^120*(g 2 2)^239 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have pnorm : normGcds g=WholeSquareRootPairSieve.axisNormPart g *
      WholeSquareRootPairSieve.axisNormPart (SixGaps.transpose g) := by
    have axis (f : Grid ℤ) : (∏ i, (n f i : ℤ))=WholeSquareRootPairSieve.axisNormPart f := by
      have h := WholeSquarePhaseSize.norm_certificate_eq f
      change (N0 f : ℤ)=WholeSquareRootPairSieve.axisNormPart f at h
      simpa only [N0,Nat.cast_prod] using h
    exact congrArg₂ (· * ·) (axis g) (axis (SixGaps.transpose g))
  have p := WholeSquareRootPairSieve.joint_norm_height hg prim
  rw [←pnorm] at p
  have non : 0≤allNorms g := by
    unfold allNorms both
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
  have pc := pow_le_pow_left₀ non (norm_cap hg) 5
  have q := lt_of_le_of_lt (mul_le_mul_of_nonneg_right pc (show 0≤16*Z*(normGcds g)^5 by
    have n : 0≤normGcds g := by
      unfold normGcds both
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _) (Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
    positivity)) (mul_lt_mul_of_pos_left p (show 0<((3*Z^2)^18)^5 by positivity))
  apply lt_of_mul_lt_mul_left (a:=Z) _ zp.le
  calc
    _ = (allNorms g)^5*(16*Z*(normGcds g)^5) := by
      have eq := congrArg (fun x : ℤ => x^5) (actual_balance hg vn)
      linear_combination 16*Z * eq
    _ < _ := q
    _ = _ := by change _ = Z*(3^120*Z^239); ring

#print axioms packet_pos
#print axioms numerator_eq
#print axioms residual_eq
#print axioms actual_balance
#print axioms norm_cap
#print axioms whole_saving

end OMA.SemiMagicCubes.WholeSquareNumeratorNormMedian
