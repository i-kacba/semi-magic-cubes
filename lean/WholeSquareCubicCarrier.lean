import WholeSquareCubicCarrierControls
import WholeSquareCubicCarrierData

/-! Degree-at-most-three evaluation on unit, single-collision cube grids at 31. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicCarrier

open ResearchClaims WholeSquareMixedMinor SixGapSharpness
open scoped BigOperators Matrix

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private def scale (a : F) (g : Grid F) : Grid F := fun i j => a * g i j

private theorem scale_control {a : F} (ha : a ≠ 0) {g : Grid F} (hg : Control g) :
    Control (scale a g) := by
  have row {u : Grid F} {t : Fin 3} (h : RowCollision u t) : RowCollision (scale a u) t := by
    have hl (k : Fin 3) : leftGap (cubes (scale a u)) k = a^3 * leftGap (cubes u) k := by
      simp [leftGap, cubes, scale, mul_pow, mul_sub]
    have ht (k : Fin 3) : topGap (cubes (scale a u)) k = a^3 * topGap (cubes u) k := by
      simp [topGap, cubes, scale, mul_pow, mul_sub]
    refine ⟨fun k => ?_, fun k => ?_, fun j k hj hk => ?_⟩
    · rw [hl, mul_eq_zero, or_iff_right (pow_ne_zero _ ha), h.1 k]
    · rw [ht]; exact mul_ne_zero (pow_ne_zero _ ha) (h.2.1 k)
    · exact h.2.2 _ _ (mul_left_cancel₀ ha hj) (mul_left_cancel₀ ha hk)
  obtain ⟨hu, hr, hK, hD, hcoll⟩ := hg
  refine ⟨fun i j => mul_ne_zero ha (hu i j), fun i j => ?_, ?_, ?_, ?_⟩
  · simp only [scale, mul_pow, ← mul_add, hr i j]
  · have eq : (Matrix.of (scale a g)).det = a^3 * (Matrix.of g).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, scale]
      ring
    rw [eq]; exact mul_ne_zero (pow_ne_zero _ ha) hK
  · have eq : minor (scale a g) = a^2 * minor g := by
      simp only [minor, m, scale]
      ring
    rw [eq]; exact mul_ne_zero (pow_ne_zero _ ha) hD
  · rcases hcoll with ⟨t, h⟩ | ⟨t, h⟩
    · exact Or.inl ⟨t, row h⟩
    · exact Or.inr ⟨t, row h⟩

/-- Row-major variables, with the four interior pure cubes eliminated. -/
def monomials (d : Fin 4) : List (List (Fin 9)) :=
  let xs := List.finRange 9
  match d.val with
  | 0 => [[]]
  | 1 => xs.map fun i => [i]
  | 2 => xs.flatMap fun i => (xs.filter fun j => i ≤ j).map fun j => [i,j]
  | _ => xs.flatMap fun i => (xs.filter fun j => i ≤ j).flatMap fun j =>
      (xs.filter fun k => j ≤ k && !(i == k && ([4,5,7,8] : List (Fin 9)).contains i)).map
        fun k => [i,j,k]

def dim (d : Fin 4) : ℕ := match d.val with | 0 => 1 | 1 => 9 | 2 => 45 | _ => 161

theorem normal_monomial_count (d : Fin 4) : (monomials d).length = dim d := by
  fin_cases d <;> decide +kernel

private theorem roster_homogeneous (d : Fin 4) (m : List (Fin 9)) (hm : m ∈ monomials d) :
    m.length = d.val := by
  fin_cases d
  · have eq : m = [] := by simpa [monomials] using hm
    rw [eq]; rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    rfl
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rfl
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    rfl

private def mon (d : Fin 4) (j : Fin (dim d)) : List (Fin 9) :=
  (monomials d)[j.val]?.getD []

private theorem mon_length (d : Fin 4) (j : Fin (dim d)) : (mon d j).length = d.val := by
  have hj : j.val < (monomials d).length := by rw [normal_monomial_count]; exact j.isLt
  simpa only [mon, List.getElem?_eq_getElem hj, Option.getD_some] using
    roster_homogeneous d _ (List.getElem_mem hj)

private def byDegree (d : Fin 4) (a b c e : α) : α :=
  match d.val with | 0 => a | 1 => b | 2 => c | _ => e

private def decode (row i : ℕ) : ℕ := row / 31^i % 31

private def rowSeed (d : Fin 4) (i : Fin (dim d)) : ℕ :=
  ((byDegree d seed0 seed1 seed2 seed3)[i.val]?).getD 0

private def row (k : Fin 9) : Fin 3 := ⟨k.val / 3, by omega⟩
private def col (k : Fin 9) : Fin 3 := ⟨k.val % 3, by omega⟩

private theorem flatten (k : Fin 9) : 3*(row k).val + (col k).val = k.val := by
  exact Nat.div_add_mod k.val 3

def seed (d : Fin 4) (i : Fin (dim d)) : Grid F :=
  fun r c => decode (rowSeed d i) (3 * r.val + c.val)

theorem seeds_are_controls : ∀ d i, Control (seed d i) := by
  decide +kernel

private def feature (d : Fin 4) (j : Fin (dim d)) (g : Grid F) : F :=
  ((mon d j).map fun k => g (row k) (col k)).prod

private def features (d : Fin 4) (i j : Fin (dim d)) : ℕ :=
  ((mon d j).map (fun k => decode (rowSeed d i) k.val)).prod % 31

private theorem cast_features (d : Fin 4) (i j : Fin (dim d)) :
    (features d i j : F) = feature d j (seed d i) := by
  simp only [features, feature, ZMod.natCast_mod, Nat.cast_list_prod, List.map_map, seed, flatten,
    Function.comp_def]

private def inverseRow (d : Fin 4) (i : Fin (dim d)) : ℕ :=
  ((byDegree d inverse0 inverse1 inverse2 inverse3)[i.val]?).getD 0

private def inv (d : Fin 4) (i j : Fin (dim d)) : ℕ := decode (inverseRow d i) j.val

private def base : ℕ := 31^4

private def pack {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ j, a j * base ^ j.val

private def digit (T j : ℕ) : ℕ := T / base^j % base

private theorem pack_cons {n : ℕ} (a : Fin (n+1) → ℕ) :
    pack a = a 0 + base * pack (fun k => a k.succ) := by
  rw [pack, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, pack, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.val_succ, pow_succ]
  ac_rfl

private theorem digit_pack {n : ℕ} (a : Fin n → ℕ) (h : ∀ j, a j < base) (j : Fin n) :
    digit (pack a) j.val = a j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [digit, pack_cons, Nat.mod_eq_of_lt (h 0)]
    · have hp : 0 < base := by decide
      rw [digit, pack_cons, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (h 0), zero_add]
      exact ih _ (fun k => h k.succ) k

private theorem pack_product {n : ℕ} (A B : Fin n → Fin n → ℕ) (i : Fin n) :
    (∑ k, A i k * pack (B k)) = pack (fun j => ∑ k, A i k * B k j) := by
  simp only [pack, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private def evalRows (d : Fin 4) : List ℕ :=
  (byDegree d packedEval0 packedEval1 packedEval2 packedEval3).toList

private def codedEval (d : Fin 4) (i : Fin (dim d)) : ℕ := (evalRows d)[i.val]?.getD 0

private def codedProduct (d : Fin 4) (i : Fin (dim d)) : ℕ :=
  ((byDegree d packedProduct0 packedProduct1 packedProduct2 packedProduct3)[i.val]?).getD 0

private def fastPack (xs : List ℕ) : ℕ := xs.foldr (fun x z => x + base*z) 0

private theorem fastPack_ofFn {n : ℕ} (f : Fin n → ℕ) : fastPack (List.ofFn f) = pack f := by
  induction n with
  | zero => simp [fastPack, pack]
  | succ n ih =>
    rw [List.ofFn_succ, pack_cons]
    change f 0 + base * fastPack (List.ofFn (fun k : Fin n => f k.succ)) = _
    rw [ih]

private theorem roster_ofFn (d : Fin 4) : List.ofFn (mon d) = monomials d := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using (normal_monomial_count d).symm
  · intro j h₁ h₂
    simp only [List.getElem_ofFn, mon, List.getElem?_eq_getElem h₂, Option.getD_some]

private def fastFeatures (d : Fin 4) (i : Fin (dim d)) : ℕ :=
  let line := rowSeed d i
  fastPack ((monomials d).map fun m => (m.map fun k => decode line k.val).prod % 31)

private theorem fastFeatures_eq (d : Fin 4) (i : Fin (dim d)) :
    fastFeatures d i = pack (features d i) := by
  rw [fastFeatures, ← roster_ofFn, List.map_ofFn, fastPack_ofFn]
  rfl

private def checkDigits (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, k, v => (v % base % 31 == (if i = k then 1 else 0)) &&
      checkDigits i n (k+1) (v / base)

private theorem checkDigits_correct {n i k v : ℕ} (h : checkDigits i n k v = true) (j : Fin n) :
    digit v j.val % 31 = if i = k+j.val then 1 else 0 := by
  induction n generalizing k v with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [checkDigits, Bool.and_eq_true] at h
    refine Fin.cases ?_ (fun t => ?_) j
    · simpa [digit] using (beq_iff_eq.mp h.1)
    · simpa only [digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_assoc, Nat.add_comm 1 t.val] using ih h.2 t

set_option maxHeartbeats 2000000 in
private theorem verify_eval_fast : ∀ d i, codedEval d i = fastFeatures d i := by
  decide +kernel

private theorem verify_eval (d : Fin 4) (i : Fin (dim d)) : codedEval d i = pack (features d i) :=
  (verify_eval_fast d i).trans (fastFeatures_eq d i)

private def fastDot (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => w % 31 * x + fastDot (w / 31) xs

private theorem fastDot_ofFn {n : ℕ} (w : ℕ) (f : Fin n → ℕ) :
    fastDot w (List.ofFn f) = ∑ j, decode w j.val * f j := by
  induction n generalizing w with
  | zero => simp [fastDot]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, fastDot, ih]
    simp only [decode, Fin.val_zero, Fin.val_succ, pow_zero, Nat.div_one,
      pow_succ', Nat.div_div_eq_div_mul]

private theorem evalRows_count (d : Fin 4) : (evalRows d).length = dim d := by
  fin_cases d <;> decide +kernel

private theorem evalRows_ofFn (d : Fin 4) : List.ofFn (codedEval d) = evalRows d := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using (evalRows_count d).symm
  · intro j h₁ h₂
    simp only [List.getElem_ofFn, codedEval, List.getElem?_eq_getElem h₂, Option.getD_some]

set_option maxHeartbeats 2000000 in
private theorem verify_product_fast :
    ∀ d i, codedProduct d i = fastDot (inverseRow d i) (evalRows d) := by
  decide +kernel

private theorem verify_product (d : Fin 4) (i : Fin (dim d)) :
    codedProduct d i = ∑ k, inv d i k * codedEval d k := by
  rw [verify_product_fast, ← evalRows_ofFn, fastDot_ofFn]
  rfl

set_option maxHeartbeats 2000000 in
private theorem verify_row :
    ∀ d i, checkDigits i.val (dim d) 0 (codedProduct d i) = true := by
  decide +kernel

private theorem verify_digits (d : Fin 4) (i j : Fin (dim d)) :
    digit (codedProduct d i) j.val % 31 = if i = j then 1 else 0 := by
  simpa only [zero_add, Fin.val_inj] using checkDigits_correct (verify_row d i) j

private def inverseMatrix (d : Fin 4) : Matrix (Fin (dim d)) (Fin (dim d)) F :=
  Matrix.of fun i j => inv d i j

private def evaluationMatrix (d : Fin 4) : Matrix (Fin (dim d)) (Fin (dim d)) F :=
  Matrix.of fun i j => feature d j (seed d i)

private theorem left_inverse (d : Fin 4) : inverseMatrix d * evaluationMatrix d = 1 := by
  ext i j
  have bounds (k l : Fin (dim d)) : inv d i k * features d k l ≤ 900 := by
    exact (Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 31)))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 31))))
  have dim_le : ∀ e : Fin 4, dim e ≤ 161 := by decide
  have noCarry (l : Fin (dim d)) : (∑ k, inv d i k * features d k l) < base := by
    calc
      _ ≤ ∑ _k : Fin (dim d), 900 := Finset.sum_le_sum fun k _ => bounds k l
      _ = 900 * dim d := by simp [Nat.mul_comm]
      _ < base := (Nat.mul_le_mul_left 900 (dim_le d)).trans_lt (by decide)
  have h := verify_digits d i j
  rw [verify_product, show (∑ k, inv d i k * codedEval d k) =
    ∑ k, inv d i k * pack (features d k) by simp only [verify_eval], pack_product, digit_pack _ noCarry] at h
  have cast := congrArg (fun x : ℕ => (x : F)) h
  simpa only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul, cast_features, Matrix.mul_apply,
    Matrix.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, inverseMatrix, evaluationMatrix,
    Matrix.of_apply] using cast

/-- Rank 1, 9, 45, or 161 on the indicated homogeneous normal monomials. -/
theorem homogeneous_injective (d : Fin 4) (c : Fin (dim d) → F)
    (hz : ∀ i, ∑ j, c j * feature d j (seed d i) = 0) : c = 0 := by
  let E := evaluationMatrix d
  let W := inverseMatrix d
  have hw : W * E = 1 := left_inverse d
  have hE : E *ᵥ c = 0 := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, E, evaluationMatrix, Matrix.of_apply, Pi.zero_apply, mul_comm] using hz i
  calc
    c = (W * E) *ᵥ c := by rw [hw, Matrix.one_mulVec]
    _ = W *ᵥ (E *ᵥ c) := (Matrix.mulVec_mulVec c W E).symm
    _ = 0 := by rw [hE, Matrix.mulVec_zero]

/-- A coefficient vector in all 216 normal monomials, including the constant. -/
abbrev Coefficients := (d : Fin 4) → Fin (dim d) → F

def eval (c : Coefficients) (g : Grid F) : F := ∑ d, ∑ j, c d j * feature d j g

private theorem feature_scale (d : Fin 4) (j : Fin (dim d)) (a : F) (g : Grid F) :
    feature d j (scale a g) = a^d.val * feature d j g := by
  unfold feature scale
  rw [← mon_length d j]
  generalize mon d j = w
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]; ring

private theorem scale_four (a : F) (v : Fin 4 → F) :
    ∑ k : Fin 4, a^k.val * v k = v 0 + a*v 1 + a^2*v 2 + a^3*v 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change a^0*v 0 + (a^1*v 1 + a^2*v 2 + a^3*v 3) = _
  ring

private theorem split_degrees {x₀ x₁ x₂ x₃ : F}
    (h₁ : x₀ + x₁ + x₂ + x₃ = 0)
    (h₂ : x₀ + 2*x₁ + 4*x₂ + 8*x₃ = 0)
    (h₃ : x₀ + 3*x₁ + 9*x₂ + 27*x₃ = 0)
    (h₄ : x₀ + 4*x₁ + 16*x₂ + 64*x₃ = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  have h : (6 : F)*x₃ = 0 := by linear_combination h₄ - 3*h₃ + 3*h₂ - h₁
  have z₃ := (mul_eq_zero.mp h).resolve_left (by decide : (6 : F) ≠ 0)
  have h : (2 : F)*x₂ = 0 := by linear_combination h₃ - 2*h₂ + h₁ - 12*z₃
  have z₂ := (mul_eq_zero.mp h).resolve_left (by decide : (2 : F) ≠ 0)
  have z₁ : x₁ = 0 := by linear_combination h₂ - h₁ - 3*z₂ - 7*z₃
  exact ⟨by linear_combination h₁ - z₁ - z₂ - z₃, z₁, z₂, z₃⟩

/-- Full rank on the quotient by the four additive cubic rectangle equations. -/
theorem normal_eval_injective (c : Coefficients)
    (h : ∀ g, Control g → eval c g = 0) : c = 0 := by
  have extract (g : Grid F) (hg : Control g) (d : Fin 4) :
      (∑ j, c d j * feature d j g) = 0 := by
    let v (k : Fin 4) : F := ∑ j, c k j * feature k j g
    have scaled (a : F) (ha : a ≠ 0) : ∑ k : Fin 4, a^k.val * v k = 0 := by
      have he := h _ (scale_control ha hg)
      simpa only [eval, v, feature_scale, Finset.mul_sum, mul_left_comm] using he
    have h₁ := scaled 1 (by decide)
    have h₂ := scaled 2 (by decide)
    have h₃ := scaled 3 (by decide)
    have h₄ := scaled 4 (by decide)
    rw [scale_four] at h₁ h₂ h₃ h₄
    have zz := split_degrees (x₀ := v 0) (x₁ := v 1) (x₂ := v 2) (x₃ := v 3)
      (by linear_combination h₁) (by linear_combination h₂) (by linear_combination h₃)
      (by linear_combination h₄)
    fin_cases d
    · exact zz.1
    · exact zz.2.1
    · exact zz.2.2.1
    · exact zz.2.2.2
  funext d
  exact homogeneous_injective d (c d) (fun i => extract _ (seeds_are_controls d i) d)

#print axioms normal_monomial_count
#print axioms seeds_are_controls
#print axioms homogeneous_injective
#print axioms normal_eval_injective

end OMA.SemiMagicCubes.WholeSquareCubicCarrier
