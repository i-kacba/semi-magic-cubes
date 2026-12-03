import WholeSquareHeronFixedTwist
import WholeSquareHeronSixShapes
import WholeSquareHeronTransversalIsogeny

/-! Arithmetic and finite transfer for the large sextic class cyclic packet. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCyclicPacket

open WholeSquareHeronSixShapes (signedHeron signedHeron_scale)
open WholeSquareHeronTransversalIsogeny (D)

theorem rectangle_budget (a b c L : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haL : a ≤ L) (hbL : b ≤ L) (hcL : c ≤ L) :
    (4*a*b)^3 ≤ 64*L^6 ∧ |D a b c| ≤ 4*L^6 := by
  have hL : 0 ≤ L := ha.trans haL
  have hab := mul_le_mul haL hbL hb hL
  have ap := pow_le_pow_left₀ ha haL 3
  have bp := pow_le_pow_left₀ hb hbL 3
  have cp := pow_le_pow_left₀ hc hcL 3
  have hp := mul_le_mul ap bp (pow_nonneg hb _) (pow_nonneg hL _)
  have ht : |a^3+b^3-c^3| ≤ 2*L^3 := by
    rw [abs_le]
    constructor <;> linarith only [ap,bp,cp,pow_nonneg ha 3,pow_nonneg hb 3,
      pow_nonneg hc 3,pow_nonneg hL 3]
  have hts := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hts
  constructor
  · have h := pow_le_pow_left₀ (mul_nonneg ha hb) hab 3
    nlinarith only [h]
  · rw [abs_le]
    unfold D
    constructor <;> nlinarith only [hts,hp,sq_nonneg (a^3+b^3-c^3),
      pow_nonneg (mul_nonneg ha hb) 3]

theorem normalized_trace {F : Type*} [Field F] (y₁ y₂ y₃ δ d : F)
    (δ0 : δ ≠ 0) (root : δ^6 = d)
    (trace : y₁*y₂+y₁*y₃+y₂*y₃ = -16*d) :
    (y₁/δ^3)*(y₂/δ^3) + (y₁/δ^3)*(y₃/δ^3) + (y₂/δ^3)*(y₃/δ^3) = -16 := by
  rw [← root] at trace
  field_simp [δ0]
  linear_combination trace

theorem reciprocal_ratios {F : Type*} [Field F] [CharZero F] (a b c δ : F)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (δ0 : δ ≠ 0) :
    (4*b*c/δ^2)/(4*a*c/δ^2)=b/a ∧ (4*b*c/δ^2)/(4*a*b/δ^2)=c/a := by
  constructor <;> field_simp [a0,b0,c0,δ0]

theorem reciprocal_signed_class (a b c d u : ℚ) (a0 : a ≠ 0)
    (raw : signedHeron ![a,b,c] = d*u^6) :
    signedHeron ![1,b/a,c/a] = d*(u/a)^6 := by
  have scale : (![1,b/a,c/a] : Fin 3 → ℚ) = fun j => a⁻¹ * (![a,b,c] : Fin 3 → ℚ) j := by
    funext j
    fin_cases j <;> simp [div_eq_mul_inv,mul_comm,a0]
  rw [scale,signedHeron_scale,raw,div_pow,div_eq_mul_inv,inv_pow]
  ring

theorem packet_multiplier_bound (ε L ℓ μ B n : ℝ)
    (ε0 : 0 < ε) (L2 : 2 ≤ L) (Llarge : 144 ≤ ε*L)
    (class_large : ε*L ≤ ℓ) (gap : ℓ/36-2 < μ) (cap : B ≤ 2*L+2)
    (height : n^2*μ ≤ B) :
    n^2 < 216/ε := by
  by_contra! h
  have m : ε*L/72 < μ := by linarith only [Llarge,class_large,gap]
  have n0 : 0 < n^2 := (div_pos (by norm_num) ε0).trans_le h
  have L0 : 0 ≤ ε*L/72 := by positivity
  have g : (216/ε)*(ε*L/72) = 3*L := by field_simp [ε0.ne']; ring
  have hlo := mul_le_mul_of_nonneg_right h L0
  have hhi := mul_lt_mul_of_pos_left m n0
  linarith only [g,hlo,hhi,height,cap,L2]

theorem finite_open_intersections {I P : Type*} [Finite I]
    (openPart : Set P) (curves : I → Set P)
    (proper : ∀ i, (openPart ∩ curves i).Finite) :
    (openPart ∩ ⋃ i, curves i).Finite := by
  rw [Set.inter_iUnion]
  exact Set.finite_iUnion proper

theorem finite_class_transfer {G P C : Type*} (slice : Set G) (points : Set P)
    (read : P → Option C) (packet : G → P) (label : G → C) (finite : points.Finite)
    (correct : ∀ g ∈ slice, packet g ∈ points ∧ read (packet g) = some (label g)) :
    (label '' slice).Finite := by
  apply Set.Finite.of_finite_image (f := some) ?_ (Option.some_injective C).injOn
  apply (finite.image read).subset
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact ⟨packet g, (correct g hg).1, (correct g hg).2⟩

theorem cutoff_transfer (Z d cap limit p q : ℕ) (p0 : p ≠ 0)
    (large : Z^p ≤ d^q) (bound : d ≤ cap) (power : cap^q ≤ limit^p) :
    Z ≤ limit := by
  apply (Nat.pow_le_pow_iff_left p0).mp
  exact large.trans ((pow_le_pow_left₀ (Nat.zero_le _) bound q).trans power)

theorem surviving_dichotomy {I : Type*} (rank : I → ℕ) (Z limit : ℕ)
    (large : Prop) (cut : ∀ i, rank i ≤ 1 → large → Z ≤ limit) (above : limit < Z) :
    ¬ large ∨ ∀ i, 2 ≤ rank i := by
  by_cases h : large
  · right
    intro i
    by_contra! bad
    exact (not_le_of_gt above) (cut i (by omega) h)
  · exact Or.inl h

#print axioms rectangle_budget
#print axioms normalized_trace
#print axioms reciprocal_ratios
#print axioms reciprocal_signed_class
#print axioms packet_multiplier_bound
#print axioms finite_open_intersections
#print axioms finite_class_transfer
#print axioms cutoff_transfer
#print axioms surviving_dichotomy

end OMA.SemiMagicCubes.WholeSquareHeronCyclicPacket
