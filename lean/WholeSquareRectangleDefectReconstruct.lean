import WholeSquareRectangleDefectShape
import WholeSquareRectangleDefectBound

/-! An executable list of rational translations from rectangle defect comparisons. -/

namespace OMA.SemiMagicCubes.WholeSquareRectangleDefectReconstruct

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi ratio)
open WholeSquareRectangleDefectShape (Box upperRight lowerLeft)
open WholeSquareRectangleDefectBound (coefficients_nonzero square_discriminant)

abbrev Gaps := Fin 4 → ℕ

def rowTail (s : Gaps) : Fin 3 → ℤ := ![(s 0 : ℤ) + s 1, s 1, 0]
def colTail (s : Gaps) : Fin 3 → ℤ := ![(s 2 : ℤ) + s 3, s 3, 0]

def offset (s : Gaps) (p : Box) : ℤ := rowTail s p.1 + colTail s p.2

def mass (s : Gaps) (e : Box) : ℤ :=
  (rowTail s (lo e.1) - rowTail s (hi e.1)) *
    (colTail s (lo e.2) - colTail s (hi e.2))

structure Normalized (s : Gaps) : Prop where
  positive : ∀ i, 0 < s i
  distinct : Function.Injective (offset s)
  gcd_one : Finset.univ.gcd s = 1

structure Quadratic where
  lead : ℤ
  mid : ℤ
  constant : ℤ

def Quadratic.eval (p : Quadratic) (t : ℚ) : ℚ :=
  p.lead * t^2 - p.mid * t + p.constant

def Quadratic.disc (p : Quadratic) : ℤ := p.mid^2 - 4*p.lead*p.constant

/-- Solve the linear or quadratic equation using one integer square root.
A zero polynomial is handled separately by the nonzero-coefficient proof
for genuine comparisons. -/
def Quadratic.roots (p : Quadratic) : Finset ℚ :=
  if p.lead = 0 then
    if p.mid = 0 then ∅ else {(p.constant : ℚ) / p.mid}
  else
    let k := Nat.sqrt p.disc.toNat
    if (k : ℤ)^2 = p.disc then
      {((p.mid : ℚ) + k) / (2*p.lead), ((p.mid : ℚ) - k) / (2*p.lead)}
    else ∅

theorem Quadratic.roots_card (p : Quadratic) : p.roots.card ≤ 2 := by
  unfold Quadratic.roots
  split
  · split <;> simp
  · dsimp only
    split
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · simp

theorem Quadratic.eval_of_mem {p : Quadratic} {t : ℚ} (ht : t ∈ p.roots) :
    p.eval t = 0 := by
  unfold Quadratic.roots at ht
  split at ht
  next hlead =>
    split at ht
    · simp at ht
    next hmid =>
      simp only [Finset.mem_singleton] at ht
      subst t
      have hn : (p.mid : ℚ) ≠ 0 := by exact_mod_cast hmid
      simp only [Quadratic.eval, hlead, Int.cast_zero, zero_mul, zero_sub]
      field_simp [hn]
      ring
  next hlead =>
    dsimp only at ht
    split at ht
    next hk =>
      let k := Nat.sqrt p.disc.toNat
      have hi : (k : ℤ)^2 = p.mid^2-4*p.lead*p.constant := hk
      have hq : (k : ℚ)^2 = (p.mid : ℚ)^2-4*p.lead*p.constant := by exact_mod_cast hi
      have hn : (p.lead : ℚ) ≠ 0 := by exact_mod_cast hlead
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;>
        unfold Quadratic.eval <;>
        field_simp [hn] <;> linear_combination hq
    · simp at ht

theorem Quadratic.mem_of_eval {p : Quadratic} {t : ℚ}
    (hnz : p.lead ≠ 0 ∨ p.mid ≠ 0 ∨ p.constant ≠ 0)
    (ht : p.eval t = 0) (hs : ∃ k : ℤ, k^2 = p.disc) :
    t ∈ p.roots := by
  by_cases ha : p.lead = 0
  · have hb : p.mid ≠ 0 := by
      intro hb
      have hz : (p.constant : ℚ) = 0 := by simpa [Quadratic.eval, ha, hb] using ht
      have hci : p.constant = 0 := by exact_mod_cast hz
      exact hnz.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h hci))
    simp only [Quadratic.roots, ha, if_pos, hb, if_false, Finset.mem_singleton]
    have hb' : (p.mid : ℚ) ≠ 0 := by exact_mod_cast hb
    apply (eq_div_iff hb').mpr
    simp only [Quadratic.eval, ha, Int.cast_zero, zero_mul, zero_sub] at ht
    linarith
  obtain ⟨k, hk⟩ := hs
  let l := Nat.sqrt p.disc.toNat
  have hd : p.disc.toNat = k.natAbs^2 := by
    rw [← hk]
    have h₁ := Int.toNat_of_nonneg (sq_nonneg k)
    have h₂ : ((k.natAbs^2 : ℕ) : ℤ) = k^2 := by
      push_cast
      exact sq_abs k
    exact_mod_cast h₁.trans h₂.symm
  have hl : l = k.natAbs := by simp [l, hd]
  have hl' : (l : ℤ)^2 = p.disc := by
    rw [hl, Int.natCast_natAbs, sq_abs, hk]
  have hq : (l : ℚ)^2 = (p.mid : ℚ)^2-4*p.lead*p.constant := by
    exact_mod_cast hl'
  have sq : (2*(p.lead : ℚ)*t-p.mid)^2 = (l : ℚ)^2 := by
    unfold Quadratic.eval at ht
    linear_combination 4*(p.lead : ℚ)*ht - hq
  have hn : 2*(p.lead : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast ha)
  have he : (2*(p.lead : ℚ)*t-p.mid-(l:ℚ))*(2*(p.lead : ℚ)*t-p.mid+(l:ℚ)) = 0 := by
    linear_combination sq
  simp only [Quadratic.roots, ha, if_false]
  change t ∈ (if (l : ℤ)^2 = p.disc then
    {((p.mid : ℚ)+l)/(2*p.lead), ((p.mid : ℚ)-l)/(2*p.lead)} else ∅)
  simp only [hl', if_pos, Finset.mem_insert, Finset.mem_singleton]
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl ((eq_div_iff hn).mpr (by linarith))
  · exact Or.inr ((eq_div_iff hn).mpr (by linarith))

def comparison (s : Gaps) (a b : ℕ) (e f : Box) : Quadratic :=
  let U := (b : ℤ) * mass s e
  let V := (a : ℤ) * mass s f
  let u := offset s (upperRight e)
  let v := offset s (lowerLeft e)
  let w := offset s (upperRight f)
  let x := offset s (lowerLeft f)
  ⟨U-V, U*(w+x)-V*(u+v), U*w*x-V*u*v⟩

theorem comparison_eval (s : Gaps) (a b : ℕ) (e f : Box) (t : ℚ) :
    (comparison s a b e f).eval t =
      (b : ℚ) * (mass s e) * (t-offset s (upperRight f))*(t-offset s (lowerLeft f)) -
      (a : ℚ) * (mass s f) * (t-offset s (upperRight e))*(t-offset s (lowerLeft e)) := by
  simp only [comparison, Quadratic.eval, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  ring

def boxIndex (e : Box) : ℕ := 3 * e.1.val + e.2.val

def pairs : Finset (Box × Box) := Finset.univ.filter fun p => boxIndex p.1 < boxIndex p.2

theorem pairs_card : pairs.card = 36 := by decide +kernel

/-- There are at most two translations per pair and allowed reduced ratio.
The caller uses the desired orientation for nonsymmetric ratios. -/
def translationPool (s : Gaps) (menu : Finset (ℕ × ℕ)) : Finset ℚ :=
  pairs.biUnion fun p => menu.biUnion fun r => (comparison s r.1 r.2 p.1 p.2).roots

def repeatedPool (s : Gaps) : Finset ℚ := translationPool s {(1,1)}

theorem translationPool_card (s : Gaps) (menu : Finset (ℕ × ℕ)) :
    (translationPool s menu).card ≤ 72 * menu.card := by
  unfold translationPool
  calc
    _ ≤ ∑ p ∈ pairs, (menu.biUnion fun r => (comparison s r.1 r.2 p.1 p.2).roots).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, 2 * menu.card := by
      apply Finset.sum_le_sum
      intro p _
      calc
        _ ≤ ∑ r ∈ menu, (comparison s r.1 r.2 p.1 p.2).roots.card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ menu, 2 := Finset.sum_le_sum fun r _ => Quadratic.roots_card _
        _ = 2 * menu.card := by simp [Nat.mul_comm]
    _ = _ := by simp [pairs_card]; omega

theorem repeatedPool_card (s : Gaps) : (repeatedPool s).card ≤ 72 := by
  simpa [repeatedPool] using translationPool_card s {(1,1)}

private theorem row_anti {s : Gaps} (hs : Normalized s) : StrictAnti (rowTail s) := by
  intro i j hij
  have h₀ : (0 : ℤ) < s 0 := by exact_mod_cast hs.positive 0
  have h₁ : (0 : ℤ) < s 1 := by exact_mod_cast hs.positive 1
  fin_cases i <;> fin_cases j <;> simp [rowTail] at hij ⊢ <;> omega

private theorem col_anti {s : Gaps} (hs : Normalized s) : StrictAnti (colTail s) := by
  intro i j hij
  have h₂ : (0 : ℤ) < s 2 := by exact_mod_cast hs.positive 2
  have h₃ : (0 : ℤ) < s 3 := by exact_mod_cast hs.positive 3
  fin_cases i <;> fin_cases j <;> simp [colTail] at hij ⊢ <;> omega

private theorem ordered (i : Fin 3) : lo i < hi i := by fin_cases i <;> decide

private theorem mass_pos {s : Gaps} (hs : Normalized s) (e : Box) : 0 < mass s e :=
  mul_pos (sub_pos.mpr (row_anti hs (ordered _))) (sub_pos.mpr (col_anti hs (ordered _)))

private theorem different_corners :
    ∀ e f : Box, e ≠ f →
      ¬ ((upperRight e = upperRight f ∧ lowerLeft e = lowerLeft f) ∨
        (upperRight e = lowerLeft f ∧ lowerLeft e = upperRight f)) := by decide +kernel

theorem comparison_nonzero {s : Gaps} (hs : Normalized s)
    {a b : ℕ} (hb : 0 < b) {e f : Box} (hef : e ≠ f) :
    (comparison s a b e f).lead ≠ 0 ∨ (comparison s a b e f).mid ≠ 0 ∨
      (comparison s a b e f).constant ≠ 0 := by
  have different : ¬
      ((offset s (upperRight e) = offset s (upperRight f) ∧
        offset s (lowerLeft e) = offset s (lowerLeft f)) ∨
      (offset s (upperRight e) = offset s (lowerLeft f) ∧
        offset s (lowerLeft e) = offset s (upperRight f))) := by
    rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact different_corners e f hef (Or.inl ⟨hs.distinct h₁, hs.distinct h₂⟩)
    · exact different_corners e f hef (Or.inr ⟨hs.distinct h₁, hs.distinct h₂⟩)
  simpa only [comparison, mul_assoc] using coefficients_nonzero
    (V := (a:ℤ)*mass s f) (mul_pos (by exact_mod_cast hb) (mass_pos hs e)).ne' different

theorem mem_comparison_roots {s : Gaps} (hs : Normalized s)
    {a b : ℕ} (hb : 0 < b) {e f : Box} (hef : e ≠ f) {t : ℚ} :
    t ∈ (comparison s a b e f).roots ↔ (comparison s a b e f).eval t = 0 := by
  refine ⟨Quadratic.eval_of_mem, fun ht => ?_⟩
  apply Quadratic.mem_of_eval (comparison_nonzero hs hb hef) ht
  have ht' := ht
  rw [comparison_eval] at ht'
  have cross :
      (b : ℤ)*mass s e*(t.num-(t.den:ℤ)*offset s (upperRight f))*
        (t.num-(t.den:ℤ)*offset s (lowerLeft f)) =
      (a : ℤ)*mass s f*(t.num-(t.den:ℤ)*offset s (upperRight e))*
        (t.num-(t.den:ℤ)*offset s (lowerLeft e)) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← t.mul_den_eq_num]
    linear_combination (t.den:ℚ)^2 * ht'
  have h := square_discriminant (by exact_mod_cast t.den_nz : (t.den:ℤ) ≠ 0)
    (Rat.isCoprime_num_den t) cross
  simpa only [comparison, Quadratic.disc, mul_assoc] using h

/-- This predicate names the supplied shape in the actual integral grid,
with the positive common scale and the largest cube as numerator. -/
def HasShape (s : Gaps) (g : Grid ℤ) : Prop :=
  ∃ P G : ℤ, 0 < G ∧ ∀ i j, g i j ^ 3 = P - G * offset s (i,j)

/-- The four supplied cube gaps are precisely the shape used by the solver. -/
theorem shape_iff_adjacent {s : Gaps} {g : Grid ℤ} (hg : SortedRootGrid g) :
    HasShape s g ↔ ∃ G : ℤ, 0 < G ∧
      g 1 0^3 - g 0 0^3 = G*s 0 ∧ g 2 0^3 - g 1 0^3 = G*s 1 ∧
      g 0 1^3 - g 0 0^3 = G*s 2 ∧ g 0 2^3 - g 0 1^3 = G*s 3 := by
  constructor
  · rintro ⟨P,G,hG,fit⟩
    have e₀₀ := fit 0 0
    have e₁₀ := fit 1 0
    have e₂₀ := fit 2 0
    have e₀₁ := fit 0 1
    have e₀₂ := fit 0 2
    simp [offset,rowTail,colTail] at e₀₀ e₁₀ e₂₀ e₀₁ e₀₂
    exact ⟨G,hG,by linear_combination e₁₀-e₀₀,by linear_combination e₂₀-e₁₀,
      by linear_combination e₀₁-e₀₀,by linear_combination e₀₂-e₀₁⟩
  · rintro ⟨G,hG,h₀,h₁,h₂,h₃⟩
    have row (i : Fin 3) : g 2 0^3 - g i 0^3 = G * rowTail s i := by
      fin_cases i
      · change g 2 0^3 - g 0 0^3 = G * ((s 0 : ℤ) + s 1)
        linear_combination h₀+h₁
      · simpa [rowTail] using h₁
      · simp [rowTail]
    have col (j : Fin 3) : g 0 2^3 - g 0 j^3 = G * colTail s j := by
      fin_cases j
      · change g 0 2^3 - g 0 0^3 = G * ((s 2 : ℤ) + s 3)
        linear_combination h₂+h₃
      · simpa [colTail] using h₃
      · simp [colTail]
    refine ⟨g 2 2^3,G,hG,fun i j => ?_⟩
    unfold offset
    linear_combination hg.2.2.2.2 i j - hg.2.2.2.2 2 2 - row i - col j

def defectDen (s : Gaps) (t : ℚ) (e : Box) : ℚ :=
  (t-offset s (upperRight e))*(t-offset s (lowerLeft e))

private theorem shifted_pos {s : Gaps} {g : Grid ℤ} {G t : ℚ}
    (gp : 0 < G) (pos : ∀ i j, 0 < g i j)
    (fit : ∀ i j, (g i j : ℚ)^3 = G * (t-offset s (i,j))) (p : Box) :
    0 < t-offset s p := by
  have hr : (0 : ℚ) < g p.1 p.2 := by exact_mod_cast pos p.1 p.2
  exact pos_of_mul_pos_right (fit p.1 p.2 ▸ pow_pos hr 3) gp.le

theorem defect_formula {s : Gaps} {g : Grid ℤ} {G t : ℚ}
    (gp : 0 < G) (pos : ∀ i j, 0 < g i j)
    (fit : ∀ i j, (g i j : ℚ)^3 = G * (t-offset s (i,j))) (e : Box) :
    1-(ratio g e.1 e.2)^3 = (mass s e : ℚ) / defectDen s t e := by
  let i := lo e.1
  let j := lo e.2
  let k := hi e.1
  let l := hi e.2
  let a := t - (offset s (i,j) : ℚ)
  let b := t - (offset s (i,l) : ℚ)
  let c := t - (offset s (k,j) : ℚ)
  let d := t - (offset s (k,l) : ℚ)
  have hb : b ≠ 0 := (shifted_pos gp pos fit (i,l)).ne'
  have hc : c ≠ 0 := (shifted_pos gp pos fit (k,j)).ne'
  change 1-(((g i j : ℚ)*g k l)/((g i l : ℚ)*g k j))^3 = _
  rw [div_pow, mul_pow, mul_pow, fit, fit, fit, fit]
  change 1 - ((G*a)*(G*d))/((G*b)*(G*c)) = (mass s e : ℚ) / (b*c)
  have hmass : b*c-a*d = (mass s e : ℚ) := by
    dsimp [a,b,c,d,offset,mass,i,j,k,l]
    push_cast
    ring
  rw [← hmass]
  field_simp [gp.ne', hb, hc]

def ratioMatch (g : Grid ℤ) (a b : ℕ) (e f : Box) : Prop :=
  (b : ℚ)*(1-(ratio g e.1 e.2)^3) = (a : ℚ)*(1-(ratio g f.1 f.2)^3)

theorem comparison_iff_ratio {s : Gaps} {g : Grid ℤ} {G t : ℚ}
    (gp : 0 < G) (pos : ∀ i j, 0 < g i j)
    (fit : ∀ i j, (g i j : ℚ)^3 = G * (t-offset s (i,j))) (a b : ℕ) (e f : Box) :
    (comparison s a b e f).eval t = 0 ↔ ratioMatch g a b e f := by
  have dn (p : Box) : defectDen s t p ≠ 0 :=
    (mul_pos (shifted_pos gp pos fit _) (shifted_pos gp pos fit _)).ne'
  rw [comparison_eval, sub_eq_zero, ratioMatch, defect_formula gp pos fit, defect_formula gp pos fit]
  simp only [← mul_div_assoc]
  rw [div_eq_div_iff (dn e) (dn f)]
  simp only [defectDen, mul_assoc]

def cubeAt (s : Gaps) (t : ℚ) (i j : Fin 3) : ℤ :=
  t.num - (t.den : ℤ)*offset s (i,j)

def rootGrid (s : Gaps) (t : ℚ) : Grid ℤ :=
  fun i j => (Nat.nthRoot 3 (cubeAt s t i j).toNat : ℤ)

def allCubes (s : Gaps) (t : ℚ) : Prop :=
  ∀ p : Box, 0 < cubeAt s t p.1 p.2 ∧ rootGrid s t p.1 p.2^3 = cubeAt s t p.1 p.2

instance (s : Gaps) (t : ℚ) : Decidable (allCubes s t) :=
  inferInstanceAs (Decidable (∀ p : Box, 0 < cubeAt s t p.1 p.2 ∧
    rootGrid s t p.1 p.2^3 = cubeAt s t p.1 p.2))

def verified (s : Gaps) (menu : Finset (ℕ × ℕ)) : Finset ℚ :=
  (translationPool s menu).filter (allCubes s)

/-- Each translation passing the nine exact integer cube tests gives
the displayed integral root array. -/
def reconstruct (s : Gaps) (menu : Finset (ℕ × ℕ)) : Finset (Grid ℤ) :=
  (verified s menu).image (rootGrid s)

def reconstructRepeated (s : Gaps) : Finset (Grid ℤ) := reconstruct s {(1,1)}

theorem reconstruct_card (s : Gaps) (menu : Finset (ℕ × ℕ)) :
    (reconstruct s menu).card ≤ 72 * menu.card :=
  (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (translationPool_card s menu)

theorem reconstructRepeated_card (s : Gaps) : (reconstructRepeated s).card ≤ 72 := by
  simpa [reconstructRepeated] using reconstruct_card s {(1,1)}

private theorem denominator_pos (t : ℚ) : (0 : ℤ) < t.den := by exact_mod_cast t.pos

private theorem root_positive {s : Gaps} {t : ℚ} (h : allCubes s t) (i j : Fin 3) :
    0 < rootGrid s t i j := by
  apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).lt_iff_lt.mp
  rw [(h (i,j)).2]
  simpa using (h (i,j)).1

private theorem rationalFit {s : Gaps} {g : Grid ℤ} {P G : ℤ}
    (gp : 0 < G) (fit : ∀ i j, g i j ^ 3 = P - G * offset s (i,j)) (i j : Fin 3) :
    (g i j : ℚ)^3 = (G:ℚ)*((P:ℚ)/G-offset s (i,j)) := by
  have hc : (g i j : ℚ)^3 = (P : ℚ) - G * offset s (i,j) := by exact_mod_cast fit i j
  have hn : (G : ℚ) ≠ 0 := by exact_mod_cast gp.ne'
  rw [hc]
  field_simp [hn]

private theorem auditedFit {s : Gaps} {t : ℚ} (h : allCubes s t) (i j : Fin 3) :
    (rootGrid s t i j : ℚ)^3 = (t.den:ℚ)*(t-offset s (i,j)) := by
  have hc : (rootGrid s t i j : ℚ)^3 = (t.num : ℚ) - (t.den:ℚ)*offset s (i,j) := by
    exact_mod_cast (h (i,j)).2
  rw [hc, ← t.mul_den_eq_num]
  ring

theorem primitive_grid_of_cubes {s : Gaps} (hs : Normalized s) {t : ℚ} (h : allCubes s t) :
    rootGrid s t ∈ candidates := by
  let g := rootGrid s t
  have gp := denominator_pos t
  have eq (i j : Fin 3) : g i j ^ 3 = t.num - (t.den:ℤ)*offset s (i,j) := (h (i,j)).2
  have mono := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  constructor
  · refine ⟨?_, root_positive h, ?_, ?_, ?_⟩
    · intro i k j l he
      have hh := congrArg (fun z : ℤ => z^3) he
      change g i j^3 = g k l^3 at hh
      rw [eq,eq] at hh
      have diff : (t.den:ℤ)*offset s (i,j) = (t.den:ℤ)*offset s (k,l) := by linarith
      exact Prod.ext_iff.mp (hs.distinct (mul_left_cancel₀ gp.ne' diff))
    · intro i j k hjk
      apply mono.lt_iff_lt.mp
      rw [eq,eq]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left
        (add_lt_add_right (col_anti hs hjk) (rowTail s i)) gp) _
    · intro j i k hik
      apply mono.lt_iff_lt.mp
      rw [eq,eq]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left
        (add_lt_add_left (row_anti hs hik) (colTail s j)) gp) _
    · intro i j
      rw [eq,eq,eq,eq]
      unfold offset
      ring
  · intro p hp all
    have pp := Nat.prime_iff_prime_int.mp hp
    have cubeDiv (i j : Fin 3) : (p:ℤ) ∣ t.num - (t.den:ℤ)*offset s (i,j) := by
      rw [← eq]
      exact dvd_pow (all i j) (by decide : 3 ≠ 0)
    have pn : (p:ℤ) ∣ t.num := by simpa [offset,rowTail,colTail] using cubeDiv 2 2
    have pden : ¬ (p:ℤ) ∣ (t.den:ℤ) :=
      fun pd => pp.not_isUnit ((Rat.isCoprime_num_den t).isUnit_of_dvd' pn pd)
    have offDiv (i j : Fin 3) : (p:ℤ) ∣ offset s (i,j) := by
      have pd := dvd_sub pn (cubeDiv i j)
      rw [sub_sub_cancel] at pd
      exact (pp.dvd_mul.mp pd).resolve_left pden
    have gd (i : Fin 4) : (p:ℤ) ∣ (s i : ℤ) := by
      fin_cases i
      · simpa [offset,rowTail,colTail] using dvd_sub (offDiv 0 2) (offDiv 1 2)
      · simpa [offset,rowTail,colTail] using offDiv 1 2
      · simpa [offset,rowTail,colTail] using dvd_sub (offDiv 2 0) (offDiv 2 1)
      · simpa [offset,rowTail,colTail] using offDiv 2 1
    have d : p ∣ Finset.univ.gcd s :=
      Finset.dvd_gcd fun i _ => by exact_mod_cast gd i
    exact hp.ne_one (Nat.dvd_one.mp (hs.gcd_one ▸ d))

/-- The scale of any primitive witness is the reduced denominator of its
largest-cube translation, independently of the size of that denominator. -/
theorem primitive_reduced {s : Gaps} {g : Grid ℤ} (hg : g ∈ candidates) {P G : ℤ}
    (gp : 0 < G) (fit : ∀ i j, g i j ^ 3 = P - G * offset s (i,j)) :
    ((P:ℚ)/G).num = P ∧ (((P:ℚ)/G).den : ℤ) = G := by
  have cop : IsCoprime P G := by
    apply OMA.SemiMagicCubes.RationalGapDenominator.isCoprime_of_primes
    intro p hp pd gd
    apply hg.2 p hp
    intro i j
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    rw [fit]
    exact dvd_sub pd (gd.trans (dvd_mul_right _ _))
  have h := Int.isCoprime_iff_nat_coprime.mp cop
  exact ⟨Rat.num_div_eq_of_coprime gp h, Rat.den_div_eq_of_coprime gp h⟩

private theorem reconstruct_from_cubes {s : Gaps} {t : ℚ} {g : Grid ℤ}
    (pos : ∀ i j, 0 < g i j) (fit : ∀ i j, g i j ^ 3 = cubeAt s t i j) :
    rootGrid s t = g ∧ allCubes s t := by
  have ret : rootGrid s t = g := by
    funext i j
    have hz : 0 ≤ cubeAt s t i j := by rw [← fit]; exact pow_nonneg (pos i j).le _
    have hx : ((g i j).toNat : ℤ) = g i j := Int.toNat_of_nonneg (pos i j).le
    have hcast : ((cubeAt s t i j).toNat : ℤ) = ((g i j).toNat : ℤ)^3 := by
      rw [Int.toNat_of_nonneg hz, hx, fit]
    have hn : (cubeAt s t i j).toNat = (g i j).toNat^3 := by exact_mod_cast hcast
    simp only [rootGrid, hn, Nat.nthRoot_pow (by decide : 3 ≠ 0), hx]
  exact ⟨ret, fun p => ⟨by rw [← fit]; exact pow_pos (pos p.1 p.2) _, by rw [ret, fit]⟩⟩

def menuMatch (menu : Finset (ℕ × ℕ)) (g : Grid ℤ) : Prop :=
  ∃ p ∈ pairs, ∃ ab ∈ menu, ratioMatch g ab.1 ab.2 p.1 p.2

private theorem pair_ne {p : Box × Box} (hp : p ∈ pairs) : p.1 ≠ p.2 := by
  have h := (Finset.mem_filter.mp hp).2
  exact fun e => (ne_of_lt h) (congrArg boxIndex e)

theorem mem_reconstruct {s : Gaps} (hs : Normalized s) {menu : Finset (ℕ × ℕ)}
    (positive : ∀ ab ∈ menu, 0 < ab.2) {g : Grid ℤ} :
    g ∈ reconstruct s menu ↔ g ∈ candidates ∧ HasShape s g ∧ menuMatch menu g := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hpool, hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨p,hp,hpt⟩ := Finset.mem_biUnion.mp hpool
    obtain ⟨ab,hab,hroot⟩ := Finset.mem_biUnion.mp hpt
    refine ⟨primitive_grid_of_cubes hs hc, ⟨t.num,t.den,denominator_pos t,
      fun i j => (hc (i,j)).2⟩, p,hp,ab,hab,?_⟩
    exact (comparison_iff_ratio (by exact_mod_cast t.pos : (0:ℚ)<t.den)
      (root_positive hc) (auditedFit hc) _ _ _ _).mp (Quadratic.eval_of_mem hroot)
  · rintro ⟨hg, ⟨P,G,gp,hfit⟩, p,hp,ab,hab,hmatch⟩
    let t : ℚ := (P:ℚ)/G
    have ⟨hn,hd⟩ := primitive_reduced hg gp hfit
    have fit : ∀ i j, g i j ^ 3 = cubeAt s t i j := by
      intro i j
      unfold cubeAt
      rw [show t.num = P from hn, show (t.den:ℤ) = G from hd]
      exact hfit i j
    obtain ⟨ret,hc⟩ := reconstruct_from_cubes hg.1.2.1 fit
    have hv := (comparison_iff_ratio (by exact_mod_cast gp : (0:ℚ)<G)
      hg.1.2.1 (rationalFit gp hfit) _ _ _ _).mpr hmatch
    have hr := (mem_comparison_roots hs (positive ab hab) (pair_ne hp)).mpr hv
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨ab,hab,hr⟩⟩, hc⟩, ret⟩

def Repeated (g : Grid ℤ) : Prop :=
  ∃ e f : Box, e ≠ f ∧ ratio g e.1 e.2 = ratio g f.1 f.2

private theorem boxIndex_injective : Function.Injective boxIndex := by decide +kernel

theorem repeated_match (g : Grid ℤ) : menuMatch {(1,1)} g ↔ Repeated g := by
  have equiv (e f : Box) : ratioMatch g 1 1 e f ↔ ratio g e.1 e.2 = ratio g f.1 f.2 := by
    unfold ratioMatch
    simp only [Nat.cast_one, one_mul, sub_right_inj]
    exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.eq_iff
  constructor
  · rintro ⟨p,hp,ab,hab,hr⟩
    have ha := Finset.mem_singleton.mp hab
    subst ab
    exact ⟨p.1,p.2,pair_ne hp,(equiv _ _).mp hr⟩
  · rintro ⟨e,f,hne,he⟩
    have ordered (e f : Box) (lt : boxIndex e < boxIndex f)
        (eq : ratio g e.1 e.2 = ratio g f.1 f.2) : menuMatch {(1,1)} g :=
      ⟨(e,f),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,
        (1,1),Finset.mem_singleton_self _,(equiv _ _).mpr eq⟩
    rcases lt_or_gt_of_ne (fun h => hne (boxIndex_injective h)) with h | h
    · exact ordered e f h he
    · exact ordered f e h he.symm

theorem mem_reconstructRepeated {s : Gaps} (hs : Normalized s) {g : Grid ℤ} :
    g ∈ reconstructRepeated s ↔ g ∈ candidates ∧ HasShape s g ∧ Repeated g := by
  unfold reconstructRepeated
  rw [mem_reconstruct hs (by intro ab h; simp at h; simp [h]), repeated_match]

#print axioms Quadratic.roots_card
#print axioms Quadratic.eval_of_mem
#print axioms Quadratic.mem_of_eval
#print axioms comparison_eval
#print axioms pairs_card
#print axioms translationPool_card
#print axioms repeatedPool_card
#print axioms comparison_nonzero
#print axioms mem_comparison_roots
#print axioms shape_iff_adjacent
#print axioms defect_formula
#print axioms comparison_iff_ratio
#print axioms reconstruct_card
#print axioms reconstructRepeated_card
#print axioms primitive_grid_of_cubes
#print axioms primitive_reduced
#print axioms mem_reconstruct
#print axioms repeated_match
#print axioms mem_reconstructRepeated

end OMA.SemiMagicCubes.WholeSquareRectangleDefectReconstruct
