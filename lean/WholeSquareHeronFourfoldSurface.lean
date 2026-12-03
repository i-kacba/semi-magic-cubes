import WholeSquareHeronTerminalOffset

/-! Gauss-map algebra and rank constraints for physical surfaces in four-dimensional translates. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFourfoldSurface

/-- Rational intermediate coordinate of the fixed-centre Gauss map. -/
theorem gauss_intermediate {F : Type*} [Field F] {c u t : F}
    (un : u ≠ 0) (eq : c * u^3 = t^2) :
    (t/u)^2 = c*u ∧ (t/u)^3 = c*t := by
  constructor
  · rw [div_pow, ← eq, div_eq_iff (pow_ne_zero _ un)]
    ring
  · rw [div_pow, show t^3 = t^2*t by ring, ← eq, div_eq_iff (pow_ne_zero _ un)]
    ring

/-- Changing the order of the two arms reciprocates their Gauss ratio. -/
theorem opposite_gauss_ratio {F : Type*} [Field F] {x y : F} :
    (x/y)⁻¹ = y/x := by rw [inv_div]

def MatchPair {F : Type*} (a b c d : F) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem reciprocal_branch_scale_sq {F : Type*} [Field F] {a b k : F}
    (an : a ≠ 0) (bn : b ≠ 0) (pair : MatchPair a a⁻¹ (k*b) (k*b⁻¹)) :
    k^2 = 1 := by
  have prod : a*a⁻¹ = (k*b)*(k*b⁻¹) := by
    rcases pair with ⟨eq₁, eq₂⟩ | ⟨eq₁, eq₂⟩
    · rw [eq₂, eq₁]
    · rw [eq₂, eq₁]
      ac_rfl
  rw [mul_inv_cancel₀ an] at prod
  calc
    k^2 = (k*b)*(k*b⁻¹) := by field_simp
    _ = 1 := prod.symm

/-- Matching the two cubic branch triples up to a rescaling. -/
theorem reciprocal_branch_square {F : Type*} [Field F] {a b k : F}
    (an : a ≠ 0) (bn : b ≠ 0) (pair : MatchPair a a⁻¹ (k*b) (k*b⁻¹)) :
    a^2 = b^2 ∨ a^2 = (b⁻¹)^2 := by
  have scale := reciprocal_branch_scale_sq an bn pair
  rcases pair with ⟨eq, _⟩ | ⟨eq, _⟩
  · left
    rw [eq, mul_pow, scale, one_mul]
  · right
    rw [eq, mul_pow, scale, one_mul]

/-- Three reciprocal branch pairs and the top packet product force a sixth root of unity. -/
theorem reciprocal_packet_sixth {F : Type*} [Field F] {c a b : F} (cn : c ≠ 0)
    (packet : c*a*b = 1)
    (ha : a^2 = c^2 ∨ a^2 = (c⁻¹)^2)
    (hb : b^2 = c^2 ∨ b^2 = (c⁻¹)^2) :
    c^6 = 1 := by
  have prod : c^2*a^2*b^2 = 1 := calc
    c^2*a^2*b^2 = (c*a*b)^2 := by rw [mul_pow, mul_pow]
    _ = 1 := by rw [packet, one_pow]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at prod
  · linear_combination prod
  · field_simp at prod
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, prod, one_pow]
  · field_simp at prod
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, prod, one_pow]
  · field_simp at prod
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, ← prod, one_pow]

/-- For the same fixed centre, a generic reciprocal pair allows no nontrivial rescaling. -/
theorem fixed_centre_scale_one {F : Type*} [Field F] {c k : F}
    (cn : c ≠ 0) (generic : c^4 ≠ 1) (pair : MatchPair c c⁻¹ (k*c) (k*c⁻¹)) :
    k = 1 := by
  have sq := reciprocal_branch_scale_sq cn cn pair
  rcases pair with ⟨eq, _⟩ | ⟨eq, _⟩
  · apply mul_right_cancel₀ cn
    simpa using eq.symm
  · have eqk : k = c^2 := by
      calc
        k = (k*c⁻¹)*c := by field_simp
        _ = c^2 := by rw [← eq, pow_two]
    rw [eqk, ← pow_mul] at sq
    exact (generic sq).elim

/-- A negative match of the two cubic branch levels forces the exceptional value `c = -1`. -/
theorem negative_branch_level {F : Type*} [Field F] [CharZero F] {c : F}
    (cn : c ≠ 0) (levels : -c = c ∨ -c = c^2) : c = -1 := by
  rcases levels with h | h
  · have zero : 2*c = 0 := by linear_combination -h
    exact False.elim (mul_ne_zero (by norm_num) cn zero)
  · apply mul_right_cancel₀ cn
    linear_combination -h

/-- A rank-three packet on the fourfold has positive rank on a surface direction.
The exclusion of moving elliptic packet translates then gives rank two there. -/
theorem fibre_packet_rank_two {r : ℕ} (restriction : 3 ≤ r+2) (cap : r ≤ 2)
    (noEllipticPacket : r ≠ 1) : r = 2 := by omega

theorem perpendicular_full_rank_intersection {i : ℕ} (dimension : 3+3 = 4+i) :
    i = 2 := by omega

/-- Two scalar-fixed tangent constraints in the two-dimensional fibre
direction must be dependent when there is a nonzero fibre tangent. -/
theorem fixed_tangent_minor {F : Type*} [Field F] {a b c d u v : F}
    (nonzero : u ≠ 0 ∨ v ≠ 0) (one : a*u+b*v = 0) (two : c*u+d*v = 0) :
    a*d-b*c = 0 := by
  rcases nonzero with h | h
  · refine (mul_eq_zero.mp (show (a*d-b*c)*u = 0 by linear_combination d*one - b*two)).resolve_right h
  · refine (mul_eq_zero.mp (show (a*d-b*c)*v = 0 by linear_combination a*two - c*one)).resolve_right h

/-- The projective inverse of the Gauss coordinates is the packet sextic cover. -/
def packetSextic {F : Type*} [CommRing F] (a b c : F) :=
  (a^3+b^3+c^3)^2 - 4*(a^3*b^3+a^3*c^3+b^3*c^3)

theorem packet_gauss_inverse {F : Type*} [Field F] {a b c δ : F}
    (δn : δ ≠ 0) (root : δ^6 = packetSextic a b c) :
    let x := 4*b*c/δ^2
    let y := 4*(b^3+c^3-a^3)/δ^3
    let z := 4*(c^3+a^3-b^3)/δ^3
    let t := 4*(a^3+b^3-c^3)/δ^3
    y^2 = x^3+16 ∧ y*z+y*t+z*t = -16 := by
  dsimp only
  unfold packetSextic at root
  constructor
  · field_simp
    linear_combination -16 * root
  · field_simp
    linear_combination 16 * root

theorem packet_sextic_axis_form {F : Type*} [CommRing F] (a b c : F) :
    packetSextic a b c = (b^3-c^3)^2 + a^3*(a^3-2*(b^3+c^3)) := by
  unfold packetSextic
  ring

/-- The determinant of three cusp readings from three different axes
cannot vanish, since their nonzero entries are cube roots of unity. -/
theorem three_axis_cusp_determinant {F : Type*} [Field F] [CharZero F] {a b c : F}
    (ha : a^3 = 1) (hb : b^3 = 1) (hc : c^3 = 1) : 1+a*b*c ≠ 0 := by
  intro eq
  have neg : a*b*c = -1 := by linear_combination eq
  have cube : (a*b*c)^3 = 1 := by rw [mul_pow, mul_pow, ha, hb, hc]; ring
  rw [neg] at cube
  norm_num at cube

#print axioms gauss_intermediate
#print axioms opposite_gauss_ratio
#print axioms reciprocal_branch_scale_sq
#print axioms reciprocal_branch_square
#print axioms reciprocal_packet_sixth
#print axioms fixed_centre_scale_one
#print axioms negative_branch_level
#print axioms fibre_packet_rank_two
#print axioms perpendicular_full_rank_intersection
#print axioms fixed_tangent_minor
#print axioms packet_gauss_inverse
#print axioms packet_sextic_axis_form
#print axioms three_axis_cusp_determinant

end OMA.SemiMagicCubes.WholeSquareHeronFourfoldSurface
