import WholeSquareHeronTransversalIsogeny

/-! Height and spacing inequalities for the physical transversal marks. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankHeight

open WholeSquareHeronTransversalIsogeny (H N D H_positive torsion_window symmetric_discriminant)

theorem raw_coordinate_budget (a b c z : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (az : a ≤ z) (bz : b ≤ z) (cz : c ≤ z) :
    12 * H a b c ≤ 72 * z^2 ∧ |D a b c| < (H a b c)^3 := by
  have hz : 0 ≤ z := ha.le.trans az
  have aa := mul_le_mul az az ha.le hz
  have bb := mul_le_mul bz bz hb.le hz
  have cc := mul_le_mul cz cz hc.le hz
  have ab := mul_le_mul az bz hb.le hz
  have bc := mul_le_mul bz cz hc.le hz
  have ca := mul_le_mul cz az ha.le hz
  have hH := H_positive a b c ha hb hc
  obtain ⟨hl,hu⟩ := torsion_window a b c ha hb hc
  constructor
  · unfold H WholeSquareHeronTransversalIsogeny.s₁ WholeSquareHeronTransversalIsogeny.s₂
    nlinarith only [aa,bb,cc,ab,bc,ca]
  · rw [abs_lt, symmetric_discriminant]
    constructor <;> linarith only [hl,hu,pow_pos hH 3]

theorem normalized_abscissa {F : Type*} [Field F] (X δ d : F)
    (twist : δ^6 = d) : (X/δ^2)^3 = X^3/d := by
  rw [← twist, div_pow]
  ring

theorem twist_from_one_mark {F : Type*} [Field F] (X Y δ d : F)
    (hn : δ ≠ 0) (hy : Y ≠ 0) (twist : δ^6 = d) :
    ((X/δ^2)/(Y/δ^3))^6 = d*(X/Y)^6 := by
  rw [← twist]
  field_simp [hn,hy]

theorem height_twist_budget (μ B c L ℓ C₀ C₁ credit k : ℝ)
    (hl : c*ℓ-C₁ ≤ μ) (hu : B ≤ 2*L+C₀-credit)
    (repulsion : k^2*μ ≤ B) :
    k^2*(c*ℓ-C₁)+credit ≤ 2*L+C₀ := by
  have h := mul_le_mul_of_nonneg_left hl (sq_nonneg k)
  linarith

/-- Distinct nonzero absolute multipliers cost quadratically in rank one. -/
theorem rank_one_spacing (multipliers : Finset ℕ) (nonempty : multipliers.Nonempty)
    (nz : 0 ∉ multipliers) (μ B : ℝ) (μ0 : 0 ≤ μ)
    (height : ∀ n ∈ multipliers, (n:ℝ)^2*μ ≤ B) :
    (multipliers.card:ℝ)^2*μ ≤ B := by
  let k := multipliers.max' nonempty
  have hit : k ∈ multipliers := Finset.max'_mem _ _
  have sub : multipliers ⊆ Finset.Icc 1 k := by
    intro n hn
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.one_le_iff_ne_zero.mpr (fun e => nz (e ▸ hn)),
      Finset.le_max' _ _ hn⟩
  have count : multipliers.card ≤ k := by
    simpa using Finset.card_le_card sub
  have cast : (multipliers.card:ℝ) ≤ k := by exact_mod_cast count
  exact (mul_le_mul_of_nonneg_right
    (by simpa only [sq] using mul_le_mul cast cast (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    μ0).trans (height k hit)

theorem rank_one_multiplier (μ B c L ℓ ε C₀ C₁ m n : ℝ)
    (m0 : 0 ≤ m) (μ0 : 0 < μ) (c0 : 0 ≤ c)
    (hl : c*ℓ-C₁ ≤ μ) (hu : B ≤ 2*L+C₀) (large : ε*L ≤ ℓ)
    (height : n^2*μ ≤ B)
    (cut : C₀+m^2*C₁ < (m^2*c*ε-2)*L) : |n| < m := by
  by_contra! hn
  have square := mul_le_mul hn hn m0 (abs_nonneg n)
  rw [← sq, ← sq, sq_abs] at square
  have hspace := mul_le_mul_of_nonneg_right square μ0.le
  have hclass := mul_le_mul_of_nonneg_left large c0
  have hl' : c*ε*L-C₁ ≤ μ := by nlinarith only [hl,hclass]
  have h := height_twist_budget μ B c L (ε*L) C₀ C₁ 0 m
    (by simpa only [mul_assoc] using hl') (by simpa only [sub_zero] using hu)
    (hspace.trans height)
  nlinarith only [h,cut]

theorem negative_two_torsion_arc (z : ℝ) (hz : 2 < z) : -1+3/(z+1)<0 := by
  have hd : 0 < z+1 := by linarith
  have h : 3/(z+1)<1 := (div_lt_iff₀ hd).mpr (by linarith)
  linarith

theorem negative_three_torsion_arc (z s : ℝ) (hz : 2 < z) (hs : 0 ≤ s)
    (curve : s^2=z^3+1) :
    2*(1+s)/z^2<2 ∧ 2*(1-s)/z^2<0 := by
  have z0 : 0 < z := by linarith
  have z2 : 0 < z^2 := pow_pos z0 _
  have t : 0 < z-2 := by linarith
  have p := mul_pos (mul_pos z2 (show 0<z+1 by linarith)) t
  have fact : (z^2-1-s)*(z^2-1+s) = z^2*(z+1)*(z-2) := by
    linear_combination -curve
  have g : 0 ≤ z^2-1+s := by nlinarith only [hz,sq_nonneg (z-2),hs]
  have f : 0 < z^2-1-s := by
    by_contra! nonpos
    have q := mul_nonpos_of_nonpos_of_nonneg nonpos g
    linarith only [p,fact,q]
  have t₁ : 1 < s := by
    by_contra! bound
    have e := mul_le_mul bound bound hs (by norm_num : (0:ℝ)≤1)
    nlinarith only [curve,e,pow_pos z0 3]
  constructor
  · exact (div_lt_iff₀ z2).mpr (by linarith only [f])
  · exact (div_lt_iff₀ z2).mpr (by linarith only [t₁])

#print axioms raw_coordinate_budget
#print axioms normalized_abscissa
#print axioms twist_from_one_mark
#print axioms height_twist_budget
#print axioms rank_one_spacing
#print axioms rank_one_multiplier
#print axioms negative_two_torsion_arc
#print axioms negative_three_torsion_arc

end OMA.SemiMagicCubes.WholeSquareHeronRankHeight
