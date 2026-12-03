import WholeSquareRectangleDefectShape
import Mathlib.Algebra.Module.ZMod

/-! A finite obstruction to embedding nine positive roots into three ternary phase
coordinates with reflection of all product equalities. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPhaseDimension

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareRectangleDefectShape (gapGcd rowGap colGap)
open WholeSquareMixedCubicBand (lo hi)

abbrev Phase := ZMod 3 × ZMod 3 × ZMod 3
abbrev Cell := Fin 3 × Fin 3

private def allowed (t a : Phase) (s : List Phase) : Bool :=
  (s.all fun b => decide (a ≠ b ∧ a-b ≠ t ∧ b-a ≠ t)) &&
  (s.all fun b => s.all fun c => decide (b=c ∨ a+b+c≠0))

private def possible (t : Phase) : List Phase → List Phase → ℕ → Bool
  | _, _, 0 => true
  | [], _, _+1 => false
  | a::as, s, n+1 =>
      (allowed t a s && possible t as (a::s) n) || possible t as s (n+1)

private def Good (t : Phase) (U : Finset Phase) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c → a+b+c ≠ 0) ∧
  (∀ a ∈ U, ∀ b ∈ U, a-b=t → a=t ∧ b=0)

private theorem possible_complete (t : Phase) (remaining chosen : List Phase)
    (U : Finset Phase) (h : Good t U) (n : ℕ)
    (htc : t ∈ chosen) (hzc : 0 ∈ chosen)
    (hc : ∀ a ∈ chosen, a ∈ U) (hr : ∀ a ∈ U, a ∈ chosen ∨ a ∈ remaining)
    (hn : chosen.length+n ≤ U.card) :
    possible t remaining chosen n = true := by
  induction remaining generalizing chosen n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n =>
      have hs : U ⊆ chosen.toFinset := by
        intro a ha
        simpa using hr a ha
      have hcard := (Finset.card_le_card hs).trans (List.toFinset_card_le chosen)
      omega
  | cons a rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases ha : a ∈ U ∧ a ∉ chosen
      · have hall : allowed t a chosen = true := by
          simp only [allowed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          constructor
          · intro b hb
            have ab : a ≠ b := fun e => ha.2 (e ▸ hb)
            refine ⟨ab, ?_, ?_⟩
            · intro e
              exact ha.2 ((h.2 a ha.1 b (hc b hb) e).1.symm ▸ htc)
            · intro e
              exact ha.2 ((h.2 b (hc b hb) a ha.1 e).2.symm ▸ hzc)
          · intro b hb c hcm
            by_cases bc : b=c
            · exact Or.inl bc
            · exact Or.inr (h.1 a ha.1 b (hc b hb) c (hc c hcm)
                (fun e => ha.2 (e ▸ hb)) (fun e => ha.2 (e ▸ hcm)) bc)
        have hrec : possible t rest (a::chosen) n = true := by
          apply ih (a::chosen) n (List.mem_cons_of_mem _ htc) (List.mem_cons_of_mem _ hzc)
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ha.1
            · exact hc b hb
          · intro b hb
            rcases hr b hb with hb | hb
            · exact Or.inl (List.mem_cons_of_mem _ hb)
            · rcases List.mem_cons.mp hb with rfl | hb
              · exact Or.inl (by simp)
              · exact Or.inr hb
          · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
        simp [possible, hall, hrec]
      · have hrec : possible t rest chosen (n+1) = true := by
          apply ih chosen (n+1) htc hzc hc _ hn
          intro b hU
          rcases hr b hU with hb | hb
          · exact Or.inl hb
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact Or.inl (not_not.mp (fun hn => ha ⟨hU, hn⟩))
            · exact Or.inr hb
        simp [possible, hrec]

private def phaseList : List Phase :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).map fun c => (a.val, b.val, c.val)

private theorem mem_phaseList : ∀ a : Phase, a ∈ phaseList := by decide +kernel

private def normalize (t v : Phase) : Phase :=
  if t.1 ≠ 0 then (v.1/t.1, v.2.1-t.2.1*(v.1/t.1), v.2.2-t.2.2*(v.1/t.1))
  else if t.2.1 ≠ 0 then (v.2.1/t.2.1, v.1, v.2.2-t.2.2*(v.2.1/t.2.1))
  else (v.2.2/t.2.2, v.1, v.2.1)

private def direction : Phase := (1,0,0)

private theorem normalize_add (t v w : Phase) :
    normalize t (v+w) = normalize t v + normalize t w := by
  by_cases h : t.1 ≠ 0
  · simp [normalize, h, add_div, mul_add, add_sub_add_comm]
  · by_cases k : t.2.1 ≠ 0
    · simp [normalize, h, k, add_div, mul_add, add_sub_add_comm]
    · simp [normalize, h, k, add_div]

private theorem normalize_zero (t : Phase) : normalize t 0 = 0 := by
  unfold normalize
  split_ifs <;> simp

private theorem normalize_self (t : Phase) (ht : t ≠ 0) : normalize t t = direction := by
  by_cases h : t.1 ≠ 0
  · simp [normalize, direction, h]
  · by_cases k : t.2.1 ≠ 0
    · simp [normalize, direction, k, not_ne_iff.mp h]
    · have l : t.2.2 ≠ 0 := fun l => ht (Prod.ext (by simpa using h)
          (Prod.ext (by simpa using k) l))
      simp [normalize, direction, l, not_ne_iff.mp h, not_ne_iff.mp k]

private theorem normalize_injective (t : Phase) (ht : t ≠ 0) :
    Function.Injective (normalize t) := by
  intro v w e
  have div_inj {x y z : ZMod 3} (hz : z ≠ 0) (e : x/z=y/z) : x=y := by
    exact (div_left_inj' hz).mp e
  by_cases h : t.1 ≠ 0
  · simp only [normalize, if_pos h, Prod.mk.injEq] at e
    obtain ⟨e, y, z⟩ := e
    rw [e] at y z
    exact Prod.ext (div_inj h e) (Prod.ext (sub_left_injective y) (sub_left_injective z))
  · by_cases k : t.2.1 ≠ 0
    · simp only [normalize, if_neg h, if_pos k, Prod.mk.injEq] at e
      obtain ⟨e, x, z⟩ := e
      rw [e] at z
      exact Prod.ext x (Prod.ext (div_inj k e) (sub_left_injective z))
    · have l : t.2.2 ≠ 0 := fun l => ht (Prod.ext (by simpa using h)
          (Prod.ext (by simpa using k) l))
      simp only [normalize, if_neg h, if_neg k, Prod.mk.injEq] at e
      exact Prod.ext e.2.1 (Prod.ext e.2.2 (div_inj l e.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certificate :
    possible direction phaseList [direction,0] 7 = false := by decide +kernel

private theorem card_lt_nine {U : Finset Phase}
    (h : Good direction U) (h0 : 0 ∈ U) (hx : direction ∈ U) : U.card < 9 := by
  by_contra! hcard
  have hc : ∀ a ∈ [direction,0], a ∈ U := by simpa [or_imp, forall_and] using And.intro hx h0
  have done := possible_complete direction phaseList [direction,0] U h 7 (by simp) (by simp) hc
    (fun a _ => Or.inr (mem_phaseList a)) hcard
  exact Bool.false_ne_true (certificate.symm.trans done)

/-- Nine distinct positive roots admit no phase map into three ternary
coordinates that reflects every equality of products. -/
theorem no_product_reflection (x : Cell → ℤ) (phase : Cell → Phase)
    (pos : ∀ i, 0 < x i) (inj : Function.Injective x)
    (bounds : ∀ i, x (0,0) ≤ x i ∧ x i ≤ x (2,2))
    (reflect : ∀ i j k l, phase i + phase j = phase k + phase l → x i * x j = x k * x l) :
    False := by
  let a : Cell := (0,0)
  let b : Cell := (2,2)
  let f₀ (i : Cell) := phase i - phase a
  let t := f₀ b
  have hf₀ : Function.Injective f₀ := by
    intro i j e
    apply inj
    have ep : phase i + phase a = phase j + phase a := by
      have h := sub_left_injective e
      rw [h]
    have h := reflect i a j a ep
    exact mul_right_cancel₀ (pos a).ne' h
  have hfa₀ : f₀ a = 0 := sub_self _
  have ht : t ≠ 0 := fun h => (by decide : b ≠ a) (hf₀ (h.trans hfa₀.symm))
  let f := normalize t ∘ f₀
  have hf := (normalize_injective t ht).comp hf₀
  have hfa : f a = 0 := (congrArg (normalize t) hfa₀).trans (normalize_zero t)
  have hfb : f b = direction := normalize_self t ht
  let U := Finset.univ.image f
  have h0 : 0 ∈ U := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hfa⟩
  have hx : direction ∈ U := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hfb⟩
  have hsum (i j k l : Cell) (h : f i + f j = f k + f l) : x i * x j = x k * x l := by
    apply reflect
    change normalize t (f₀ i) + normalize t (f₀ j) =
      normalize t (f₀ k) + normalize t (f₀ l) at h
    rw [← normalize_add, ← normalize_add] at h
    have e := normalize_injective t ht h
    dsimp [f₀] at e
    rw [sub_add_sub_comm, sub_add_sub_comm] at e
    exact sub_left_injective e
  have hg : Good direction U := by
    constructor
    · intro u hu v hv w hw uv _ vw eq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      have triple : ∀ v : Phase, v+v+v=0 := by decide +kernel
      have diag (p q r : Phase) (e : p+q+r=0) : p+q=r+r := by
        have h := triple r
        exact add_right_cancel (e.trans h.symm)
      have e₁ := hsum i j k k (diag _ _ _ eq)
      have e₂ := hsum j k i i (diag _ _ _ (by simpa [add_assoc, add_comm, add_left_comm] using eq))
      have em : (x i - x k) * (x i * x i + x i * x k + x k * x k) = 0 := by
        linear_combination x k * e₁ - x i * e₂
      have hp : 0 < x i * x i + x i * x k + x k * x k := by
        have hi := pos i
        have hk := pos k
        positivity
      have e : x i = x k := sub_eq_zero.mp ((mul_eq_zero.mp em).resolve_right hp.ne')
      have e' : x j = x k := mul_left_cancel₀ (pos k).ne' (by simpa [e] using e₁)
      exact vw (congrArg f (inj e'))
    · intro u hu v hv eq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hh : f i + f a = f b + f j := by
        rw [hfa, add_zero, hfb, ← eq]
        exact (sub_add_cancel _ _).symm
      have e := hsum i a b j hh
      have hi : x i = x b := by
        by_contra ne
        have lt : x i < x b := lt_of_le_of_ne (bounds i).2 ne
        have v := mul_lt_mul_of_pos_right lt (pos a)
        have hm : x a ≤ x j := (bounds j).1
        have w := mul_le_mul_of_nonneg_left hm (pos b).le
        omega
      have hj : x j = x a := by
        rw [hi] at e
        exact mul_left_cancel₀ (pos b).ne' e.symm
      exact ⟨(congrArg f (inj hi)).trans hfb, (congrArg f (inj hj)).trans hfa⟩
  have hcard := card_lt_nine hg h0 hx
  have size : U.card = 9 := by
    rw [Finset.card_image_of_injective _ hf]
    decide
  omega


private theorem row_dvd (g : Grid ℤ) (i : Fin 3) : gapGcd g ∣ rowGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd, Int.natAbs_natCast]
  exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem col_dvd (g : Grid ℤ) (i : Fin 3) : gapGcd g ∣ colGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd, Int.natAbs_natCast]
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem axis_dvd (g : Grid ℤ) :
    (∀ i, gapGcd g ∣ g i 0 ^ 3 - g 0 0 ^ 3) ∧
    (∀ j, gapGcd g ∣ g 0 j ^ 3 - g 0 0 ^ 3) := by
  constructor
  · intro i
    fin_cases i
    · simp
    · exact row_dvd g 2
    · exact row_dvd g 1
  · intro j
    fin_cases j
    · simp
    · exact col_dvd g 2
    · exact col_dvd g 1

/-- All nine cubes have the same residue modulo any divisor of the six gaps. -/
theorem common_cube {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i j : Fin 3) :
    (g i j : ZMod L)^3 = (g 0 0 : ZMod L)^3 := by
  rw [← Int.cast_pow, ← Int.cast_pow]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mpr
  apply dvd_neg.mp
  rw [neg_sub, show g i j^3-g 0 0^3 =
      (g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) by linarith only [hg.2.2.2.2 i j]]
  exact hL.trans (dvd_add ((axis_dvd g).1 i) ((axis_dvd g).2 j))

/-- Primitivity makes every root a unit modulo each common modulus. -/
theorem root_coprime {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i j : Fin 3) : IsCoprime (L : ℤ) (g i j) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp dp
  have h := dp.trans hL
  exact PrimitiveRoots.primitive_units_of_gap_content hg.1 hg.2 hp
    (fun r => h.trans ((axis_dvd g).1 r)) (fun c => h.trans ((axis_dvd g).2 c)) i j

private theorem root_isUnit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i j : Fin 3) : IsUnit (g i j : ZMod L) := by
  have eq : ((g i j).natAbs : ℤ) = g i j := Int.natAbs_of_nonneg (hg.1.2.1 i j).le
  have h : Nat.Coprime (g i j).natAbs L := by
    change Int.gcd (g i j) (L : ℤ) = 1
    exact Int.isCoprime_iff_gcd_eq_one.mp (root_coprime hg hL i j).symm
  rw [← eq, Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr h

noncomputable def rootUnit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i : Cell) : (ZMod L)ˣ :=
  (root_isUnit hg hL i.1 i.2).unit

@[simp] theorem coe_rootUnit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i : Cell) : (rootUnit hg hL i : ZMod L) = g i.1 i.2 :=
  (root_isUnit hg hL i.1 i.2).unit_spec

noncomputable def residuePhase {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i : Cell) : (ZMod L)ˣ :=
  rootUnit hg hL i / rootUnit hg hL (0,0)

theorem residuePhase_cube {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i : Cell) :
    residuePhase hg hL i ^ 3 = 1 := by
  rw [residuePhase, div_pow, div_eq_one]
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, coe_rootUnit] using common_cube hg.1 hL i.1 i.2

private theorem root_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 0 0 ≤ g i j ∧ g i j ≤ g 2 2 :=
  ⟨((hg.2.2.2.1 0).monotone (by omega)).trans ((hg.2.2.1 i).monotone (by omega)),
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))⟩

/-- The sharp interval test for both products and cross-multiplied quotients. -/
theorem product_eq_of_congruent {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℕ}
    (large : g 2 2 ^ 2 - g 0 0 ^ 2 < (L : ℤ)) (i j k l : Cell)
    (cong : (g i.1 i.2 : ZMod L) * g j.1 j.2 = (g k.1 k.2 : ZMod L) * g l.1 l.2) :
    g i.1 i.2 * g j.1 j.2 = g k.1 k.2 * g l.1 l.2 := by
  have between (a b : Cell) :
      g 0 0 ^ 2 ≤ g a.1 a.2 * g b.1 b.2 ∧ g a.1 a.2 * g b.1 b.2 ≤ g 2 2 ^ 2 := by
    have ha := root_bounds hg a.1 a.2
    have hb := root_bounds hg b.1 b.2
    have hpa := (hg.2.1 a.1 a.2).le
    have hpb := (hg.2.1 b.1 b.2).le
    have hm := (hg.2.1 0 0).le
    have hZ := (hg.2.1 2 2).le
    simpa [pow_two] using
      And.intro (mul_le_mul ha.1 hb.1 hm hpa) (mul_le_mul ha.2 hb.2 hpb hZ)
  have div := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (g i.1 i.2 * g j.1 j.2) (g k.1 k.2 * g l.1 l.2) L).mp
    (by simpa only [Int.cast_mul] using cong)
  rcases div with ⟨n, hn⟩
  have h₁ := between i j
  have h₂ := between k l
  have leWidth := (between (0,0) (0,0)).2
  have width : g 0 0 ^ 2 ≤ g 2 2 ^ 2 := by simpa [pow_two] using leWidth
  have lp : 0 < (L : ℤ) := by omega
  by_cases hn0 : n = 0
  · simp [hn0] at hn
    omega
  · rcases lt_or_gt_of_ne hn0 with neg | pos
    · have h := mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) lp.le
      simp only [mul_neg, mul_one] at h
      omega
    · have h := mul_le_mul_of_nonneg_left (show 1 ≤ n by omega) lp.le
      simp only [mul_one] at h
      omega

/-- Any ternary chart for the normalized phase subgroup needs at least four
coordinates if the divisor exceeds the whole product interval. -/
theorem no_three_phase_chart {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (large : g 2 2^2 - g 0 0^2 < (L : ℤ))
    (phase : Cell → Phase) (decode : Multiplicative Phase →* (ZMod L)ˣ)
    (valid : ∀ i, decode (Multiplicative.ofAdd (phase i)) = residuePhase hg hL i) :
    False := by
  apply no_product_reflection (fun i => g i.1 i.2) phase (fun i => hg.1.2.1 i.1 i.2)
  · intro a b h
    obtain ⟨e, f⟩ := hg.1.1 h
    exact Prod.ext e f
  · exact fun i => root_bounds hg.1 i.1 i.2
  · intro i j k l h
    apply product_eq_of_congruent hg.1 large
    have mulPhase (a b : Cell) : decode (Multiplicative.ofAdd (phase a + phase b)) =
        residuePhase hg hL a * residuePhase hg hL b := by
      change decode (Multiplicative.ofAdd (phase a) * Multiplicative.ofAdd (phase b)) = _
      rw [map_mul, valid, valid]
    have eq := (mulPhase i j).symm.trans ((congrArg (decode ∘ Multiplicative.ofAdd) h).trans (mulPhase k l))
    simp only [residuePhase, div_mul_div_comm] at eq
    have e := div_left_injective eq
    simpa only [Units.val_mul, coe_rootUnit] using congrArg (fun u : (ZMod L)ˣ => (u : ZMod L)) e


/-- The nonzero CRT phase vectors span this subgroup of the unit group. -/
noncomputable def phaseGroup {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) : Subgroup (ZMod L)ˣ :=
  Subgroup.closure (Set.range (residuePhase hg hL))

theorem phaseGroup_cube {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (u : phaseGroup hg hL) : u^3 = 1 := by
  apply Subtype.ext
  change (u.val)^3 = 1
  refine Subgroup.closure_induction (fun v ⟨i, hi⟩ => hi ▸ residuePhase_cube hg hL i)
    (by simp) (fun a b _ _ ha hb => by simp [mul_pow, ha, hb])
    (fun a _ ha => by simp [inv_pow, ha]) u.property

noncomputable instance phaseModule {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) : Module (ZMod 3) (Additive (phaseGroup hg hL)) :=
  AddCommGroup.zmodModule (fun u => phaseGroup_cube hg hL u.toMul)

private def coordinates : (Fin 3 → ZMod 3) ≃+ Phase where
  toFun f := (f 0, f 1, f 2)
  invFun v := ![v.1, v.2.1, v.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv v := rfl
  map_add' _ _ := rfl

/-- At every divisor above the product width, the normalized root phases
generate a vector space of dimension at least four. -/
theorem rank_four {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (large : g 2 2^2 - g 0 0^2 < (L : ℤ)) :
    4 ≤ Module.finrank (ZMod 3) (Additive (phaseGroup hg hL)) := by
  classical
  by_contra! h
  let V := Additive (phaseGroup hg hL)
  let : Finite V := by dsimp [V]; infer_instance
  let : Module.Finite (ZMod 3) V := Module.Finite.of_finite
  let d := Module.finrank (ZMod 3) V
  have hdim : d < 4 := h
  have hd : d ≤ 3 := by omega
  let e := (Module.finBasis (ZMod 3) V).repr
  let incl : Fin d → Fin 3 := Fin.castLE hd
  let retract : (Fin 3 → ZMod 3) →+ (Fin d →₀ ZMod 3) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 3) (ZMod 3) (Fin d)).symm.toAddMonoidHom.comp
      { toFun := fun f j => f (incl j), map_zero' := rfl, map_add' := fun _ _ => rfl }
  let f (i : Cell) : V := Additive.ofMul
    ⟨residuePhase hg hL i, Subgroup.subset_closure (Set.mem_range_self i)⟩
  let chart (i : Cell) : Phase := coordinates (fun j =>
    if hj : j.val < d then e (f i) ⟨j.val, hj⟩ else 0)
  let decode : Phase →+ Additive (ZMod L)ˣ :=
    (phaseGroup hg hL).subtype.toAdditive.comp
      (e.symm.toAddMonoidHom.comp (retract.comp coordinates.symm.toAddMonoidHom))
  apply no_three_phase_chart hg hL large chart decode.toMultiplicative
  intro i
  change decode (chart i) = Additive.ofMul (residuePhase hg hL i)
  have he : retract (coordinates.symm (chart i)) = e (f i) := by
    ext j
    simp [retract, chart, incl]
  change ((phaseGroup hg hL).subtype.toAdditive) (e.symm (retract (coordinates.symm (chart i)))) = _
  rw [he, e.symm_apply_apply]
  rfl

#print axioms phaseGroup_cube
#print axioms rank_four

#print axioms common_cube
#print axioms root_coprime
#print axioms coe_rootUnit
#print axioms residuePhase_cube
#print axioms product_eq_of_congruent
#print axioms no_three_phase_chart

#print axioms possible_complete
#print axioms certificate
#print axioms no_product_reflection

end OMA.SemiMagicCubes.WholeSquareRootPhaseDimension

