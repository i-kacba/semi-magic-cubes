import WholeSquareRarityLocal
import SixGapSharpness

/-! Disjoint residue layers inside the physical primitive count. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityLocalLayers

open Finset WholeSquareRarityLocal
open scoped BigOperators

private theorem unit_cube (p : ℕ) [hp : Fact p.Prime] (k z : ℕ) :
    ∃ r : ZMod (p ^ k), r ^ 3 = 1 + (p : ZMod (p ^ k)) ^ 3 * z := by
  have E : ∃ r : ℤ_[p], r ^ 3 = 1 + (p : ℤ_[p]) ^ 3 * z := by
    by_cases h : p = 3
    · subst p
      obtain ⟨r, hr⟩ := SixGapSharpness.cube_of_mod_27
        (u := 1 + (3 : ℤ) ^ 3 * (z : ℤ)) (a := 1) (by norm_num)
        (by exact ⟨-(z : ℤ), by ring⟩)
      exact ⟨r, by push_cast at hr; exact hr⟩
    · have h3 : ¬ (p : ℤ) ∣ 3 := by
        intro he
        exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (by exact_mod_cast he))
      obtain ⟨r, hr⟩ := SixGapSharpness.cube_of_mod_p (p := p)
        (u := 1 + (p : ℤ) ^ 3 * (z : ℤ)) (a := 1)
        (by simpa using h3) (by exact ⟨-(p : ℤ) ^ 2 * z, by ring⟩)
      exact ⟨r, by push_cast at hr; exact hr⟩
  obtain ⟨r, hr⟩ := E
  exact ⟨PadicInt.toZModPow k r, by
    simpa only [map_pow, map_add, map_one, map_mul, map_natCast] using
      congrArg (PadicInt.toZModPow (p := p) k) hr⟩

private theorem digit_injective (p k s : ℕ) (hp : 0 < p) (h : s ≤ k) :
    Function.Injective (fun t : Fin (p ^ (k - s)) => (p : ZMod (p ^ k)) ^ s * (t.val : ZMod (p ^ k))) := by
  intro a b hab
  have sized (t : Fin (p ^ (k - s))) : p ^ s * t.val < p ^ k := by
    calc
      _ < p ^ s * p ^ (k - s) := Nat.mul_lt_mul_of_pos_left t.isLt (pow_pos hp _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]
  apply Fin.ext
  have E := congrArg ZMod.val hab
  simp only [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast_of_lt (sized _)] at E
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) E

private theorem low_fibre (p : ℕ) [hp : Fact p.Prime] (k e z : ℕ) (he : 3 * e ≤ k) :
    p ^ (2 * e) ≤ Nat.card (fibre ((p : ZMod (p ^ k)) ^ (3 * e) * (1 + (p : ZMod (p ^ k)) ^ 3 * z))) := by
  obtain ⟨r, hr⟩ := unit_cube p k z
  let P : ZMod (p ^ k) := p
  have hk : P ^ k = 0 := by
    simpa only [P, ← Nat.cast_pow] using ZMod.natCast_self (p ^ k)
  let f (t : Fin (p ^ (2 * e))) :
      fibre (P ^ (3 * e) * (1 + P ^ 3 * z)) :=
    ⟨P ^ e * (r + P ^ (k - 3 * e) * t.val), by
      change (P ^ e * (r + P ^ (k - 3 * e) * t.val)) ^ 3 =
        P ^ (3 * e) * (1 + P ^ 3 * z)
      have hzero : P ^ (3 * e) * P ^ (k - 3 * e) = 0 := by
        rw [← pow_add, Nat.add_sub_of_le he, hk]
      rw [mul_pow, ← pow_mul, mul_comm e, show 1 + P ^ 3 * z = r ^ 3 from hr.symm]
      calc
        _ = P ^ (3 * e) * r ^ 3 +
            (P ^ (3 * e) * P ^ (k - 3 * e)) *
            ((t.val : ZMod (p ^ k)) * (3 * r ^ 2 + 3 * r * (P ^ (k - 3 * e) * t.val) +
              (P ^ (k - 3 * e) * t.val) ^ 2)) := by ring
        _ = _ := by rw [hzero, zero_mul, add_zero]⟩
  have inj : Function.Injective f := by
    intro a b hab
    have H := congrArg Subtype.val hab
    change P ^ e * (r + P ^ (k - 3 * e) * a.val) =
      P ^ e * (r + P ^ (k - 3 * e) * b.val) at H
    simp only [mul_add, add_right_inj, ← mul_assoc, ← pow_add] at H
    have hs : e + (k - 3 * e) = k - 2 * e := by omega
    rw [hs] at H
    let A : Fin (p ^ (k - (k - 2 * e))) := Fin.cast (by congr 1; omega) a
    let B : Fin (p ^ (k - (k - 2 * e))) := Fin.cast (by congr 1; omega) b
    have eq : A = B := digit_injective p k (k - 2 * e) hp.out.pos (Nat.sub_le ..) H
    exact Fin.ext (congrArg (fun x : Fin (p ^ (k - (k - 2 * e))) => x.val) eq)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Finite (fibre (P ^ (3*e) * (1 + P ^ 3 * z))) := by
    unfold fibre
    infer_instance
  have := Nat.card_le_card_of_injective f inj
  simpa only [Nat.card_fin] using this

private theorem upper_fibre (p : ℕ) [hp : Fact p.Prime] (k z : ℕ) :
    1 ≤ Nat.card (fibre (1 + (p : ZMod (p ^ k)) ^ 3 * z)) := by
  obtain ⟨r, h⟩ := unit_cube p k z
  have : Nonempty (fibre (1 + (p : ZMod (p ^ k)) ^ 3 * z)) := ⟨⟨r, h⟩⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Finite (fibre (1 + (p : ZMod (p ^ k)) ^ 3 * z)) := by
    unfold fibre
    infer_instance
  exact Nat.card_pos

private abbrev Params (p k e : ℕ) :=
  (Fin 4 → Fin (p ^ (k - (3 * e + 3)))) × Fin (p ^ (k - 3))

private def layer (p k e : ℕ) (t : Params p k e) : Cross (ZMod (p ^ k)) :=
  let P : ZMod (p ^ k) := p
  let a := P ^ (3 * e) * (1 + P ^ 3 * (t.1 0).val)
  let b := P ^ (3 * e) * (1 + P ^ 3 * (t.1 1).val)
  let c := 1 + P ^ 3 * t.2.val
  let d := P ^ (3 * e + 3) * (t.1 2).val
  let f := P ^ (3 * e + 3) * (t.1 3).val
  ![a, b, c, a + d, a + f]

private theorem layer_injective (p k e : ℕ) (hp : 0 < p) (he : 3 * e + 3 ≤ k) :
    Function.Injective (layer p k e) := by
  intro a b H
  have h0 := congrFun H 0
  have h1 := congrFun H 1
  have h2 := congrFun H 2
  have h3 := congrFun H 3
  have h4 := congrFun H 4
  simp only [layer, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3 h4
  rw [h0] at h3 h4
  simp only [add_right_inj, mul_add, mul_one, ← mul_assoc, ← pow_add] at h0 h1 h2 h3 h4
  have d0 := digit_injective p k (3 * e + 3) hp he h0
  have d1 := digit_injective p k (3 * e + 3) hp he h1
  have d2 := digit_injective p k (3 * e + 3) hp he h3
  have d3 := digit_injective p k (3 * e + 3) hp he h4
  have dc := digit_injective p k 3 hp (by omega) h2
  exact Prod.ext (funext fun i => by fin_cases i <;> assumption) dc

private theorem layer_val (p k e : ℕ) (hp : 1 < p) (he : 3 * e + 3 ≤ k) (t : Params p k e) :
    (layer p k e t 0).val = p ^ (3 * e) * (1 + p ^ 3 * (t.1 0).val) := by
  change (((p : ZMod (p ^ k)) ^ (3 * e)) * (1 + (p : ZMod (p ^ k)) ^ 3 *
    (t.1 0).val)).val = _
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]
  apply ZMod.val_natCast_of_lt
  have hlt : 1 + p ^ 3 * (t.1 0).val < p ^ 3 * p ^ (k - (3 * e + 3)) := by
    have h := Nat.mul_le_mul_left (p ^ 3) (Nat.succ_le_of_lt (t.1 0).isLt)
    rw [Nat.mul_succ] at h
    have : 1 < p ^ 3 := one_lt_pow₀ hp (by decide)
    omega
  calc
    _ < p ^ (3 * e) * (p ^ 3 * p ^ (k - (3 * e + 3))) :=
      Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by omega) _)
    _ = _ := by rw [← mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le he]

private theorem layer_index (p k e f : ℕ) (hp : 1 < p)
    (he : 3 * e + 3 ≤ k) (hf : 3 * f + 3 ≤ k) (a : Params p k e) (b : Params p k f)
    (h : layer p k e a = layer p k f b) : e = f := by
  have E := congrArg (fun t : Cross (ZMod (p ^ k)) => (t 0).val) h
  change (layer p k e a 0).val = (layer p k f b 0).val at E
  rw [layer_val p k e hp he, layer_val p k f hp hf] at E
  have forbid (r s u v : ℕ) (hlt : r < s)
      (H : p ^ (3*r) * (1+p^3*u) = p ^ (3*s) * (1+p^3*v)) : False := by
    have div : p^(3*r+1) ∣ p^(3*s) * (1+p^3*v) :=
      dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    rw [← H, pow_succ] at div
    have bad : p ∣ 1+p^3*u :=
      (Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)).mp div
    have good : p ∣ p^3*u := dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _
    have impossible := (Nat.dvd_add_iff_left good).mpr bad
    exact (by omega : p ≠ 1) (Nat.dvd_one.mp impossible)
  rcases lt_trichotomy e f with hlt | eq | hgt
  · exact (forbid e f _ _ hlt E).elim
  · exact eq
  · exact (forbid f e _ _ hgt E.symm).elim

private theorem layer_prim (p k e : ℕ) [hp : Fact p.Prime] (hk : 0 < k) (t : Params p k e) :
    prim (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) (layer p k e t) := by
  refine ⟨2, ?_⟩
  change (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))
    (1 + (p : ZMod (p ^ k)) ^ 3 * t.2.val) ≠ 0
  let f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  change f (1 + (p : ZMod (p ^ k)) ^ 3 * t.2.val) ≠ 0
  rw [map_add, map_one, map_mul, map_pow, map_natCast, ZMod.natCast_self]
  simp

private theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem layer_cell (p k e : ℕ) (t : Params p k e) (i j : Fin 3) :
    let P : ZMod (p ^ k) := p
    fill (layer p k e t) i j =
      ![P ^ (3*e) * (1 + P ^ 3 * (t.1 0).val), P ^ (3*e) * (1 + P ^ 3 * (t.1 1).val),
        1 + P ^ 3 * t.2.val] i +
      ![0, P ^ (3*e+3) * (t.1 2).val, P ^ (3*e+3) * (t.1 3).val] j := by
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp only [layer, fill, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] <;> abel

private theorem layer_card (p k e : ℕ) [hp : Fact p.Prime] (he : 3 * e + 3 ≤ k)
    (t : Params p k e) :
    p ^ (12 * e) ≤ Nat.card (RootData univ (fill (layer p k e t))) := by
  rw [card_rootData, Fintype.prod_prod_type]
  have hinj (ij : Cell) :
      choices univ (fill (layer p k e t)) ij =
        Nat.card (fibre (fill (layer p k e t) ij.1 ij.2)) := by simp [choices]
  simp_rw [hinj]
  have low (i : Fin 3) (hi : i ≠ 2) (j : Fin 3) :
      p ^ (2 * e) ≤ Nat.card (fibre (fill (layer p k e t) i j)) := by
    have hgap (x y : ℕ) :
      (p : ZMod (p ^ k)) ^ (3 * e) * (1 + (p : ZMod (p ^ k)) ^ 3 * x) +
        (p : ZMod (p ^ k)) ^ (3 * e + 3) * y =
      (p : ZMod (p ^ k)) ^ (3 * e) *
        (1 + (p : ZMod (p ^ k)) ^ 3 * ((x + y : ℕ) : ZMod (p ^ k))) := by
      rw [pow_add, Nat.cast_add]; ring
    rw [layer_cell]
    rcases fin_three i with rfl | rfl | rfl
    all_goals try exact (hi rfl).elim
    all_goals
      rcases fin_three j with rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, add_zero, hgap] <;>
        exact low_fibre p k e _ (by omega)
  have upper (j : Fin 3) :
      1 ≤ Nat.card (fibre (fill (layer p k e t) 2 j)) := by
    have hgap (x y : ℕ) :
      1 + (p : ZMod (p ^ k)) ^ 3 * x + (p : ZMod (p ^ k)) ^ (3 * e + 3) * y =
      1 + (p : ZMod (p ^ k)) ^ 3 * ((x + p ^ (3 * e) * y : ℕ) : ZMod (p ^ k)) := by
      rw [pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]; ring
    rw [layer_cell]
    rcases fin_three j with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, add_zero, hgap] <;>
      exact upper_fibre p k _
  have E := Finset.prod_le_prod' (s := (univ : Finset (Fin 3)))
    (f := fun i => ∏ _j : Fin 3, if i = 2 then 1 else p ^ (2*e))
    (g := fun i => ∏ j : Fin 3, Nat.card (fibre (fill (layer p k e t) i j)))
    (fun i _ => Finset.prod_le_prod' fun j _ => by
      by_cases h : i = 2
      · simpa [h] using upper j
      · simpa [h] using low i h j)
  have hexp : (p ^ (2 * e)) ^ 6 = p ^ (12 * e) := by
    rw [← pow_mul]
    congr 1
    omega
  simpa [Fin.prod_univ_three, ← pow_add, hexp] using E

noncomputable def physicalCount (p k : ℕ) [Fact p.Prime] (hk : 0 < k) : ℕ :=
  weightedCount (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) univ

/-- At precision 3n+3, every e=0,...,n supplies p^(15n) primitive physical solutions.
The layers are disjoint by the valuation of the first cube value. -/
theorem physical_layers (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (n + 1) * p ^ (15 * n) ≤ physicalCount p (3*n+3) (by omega) := by
  classical
  let k := 3*n+3
  let ρ := ZMod.castHom (dvd_pow_self p (show k ≠ 0 by dsimp [k]; omega)) (ZMod p)
  let T (e : Fin (n+1)) (t : Params p k e.val) :=
    RootData univ (fill (layer p k e.val t))
  let C := Σ e : Fin (n+1), Σ t : Params p k e.val, T e t
  let A := {t : Cross (ZMod (p^k)) // prim ρ t}
  let f (x : C) : Σ a : A, RootData univ (fill a.val) :=
    ⟨⟨layer p k x.1.val x.2.1, layer_prim p k x.1.val (by dsimp [k]; omega) _⟩, x.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨a, s, u⟩ ⟨b, t, v⟩ H
    have h := congrArg (fun x : Σ a : A, RootData univ (fill a.val) => x.1.val) H
    change layer p k a.val s = layer p k b.val t at h
    have ea (i : Fin (n+1)) : 3*i.val+3 ≤ k := by dsimp [k]; omega
    have eq : a = b := Fin.ext (layer_index p k _ _ hp.out.one_lt (ea a) (ea b) _ _ h)
    subst b
    have eq := layer_injective p k a.val hp.out.pos (ea a) h
    subst t
    have hroot := (Sigma.mk.inj_iff.mp H).2
    exact congrArg (fun w : T a s => (⟨a, s, w⟩ : C)) (eq_of_heq hroot)
  have hcard := Nat.card_le_card_of_injective f hf
  change Nat.card C ≤ physicalCount p k (by dsimp [k]; omega) at hcard
  apply le_trans _ hcard
  unfold C
  rw [Nat.card_sigma]
  calc
    (n + 1) * p ^ (15 * n) = ∑ _e : Fin (n+1), p ^ (15*n) := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      rw [Nat.card_sigma]
      have he : 3 * e.val + 3 ≤ k := by dsimp [k]; omega
      calc
        p ^ (15 * n) = ∑ _t : Params p k e.val, p ^ (12*e.val) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fun, Fintype.card_fin, ← pow_mul]
          change p ^ (15*n) =
            (p ^ ((k - (3 * e.val + 3))*4) * p ^ (k-3)) * p ^ (12*e.val)
          rw [← pow_add p ((k - (3 * e.val + 3)) * 4) (k - 3)]
          rw [← pow_add]
          congr 1
          dsimp [k]
          omega
        _ ≤ _ := Finset.sum_le_sum fun t _ => layer_card p k e.val he t

/-- Normalized primitive physical counts are unbounded at every prime, including 3. -/
theorem physical_unbounded (p : ℕ) [hp : Fact p.Prime] (B : ℝ) :
    ∃ (k : ℕ) (hk : 0 < k),
      B < (physicalCount p k hk : ℝ) / (p : ℝ) ^ (5*k) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B * (p : ℝ)^15)
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hc : ((n + 1 : ℕ) : ℝ) * (p : ℝ)^(15*n) ≤
      (physicalCount p (3*n+3) (by omega) : ℝ) := by exact_mod_cast physical_layers p n
  refine ⟨3*n+3, by omega, (lt_div_iff₀ (pow_pos hpos _)).2 ?_⟩
  rw [show 5 * (3*n+3) = 15 + 15*n by omega, pow_add, ← mul_assoc]
  apply lt_of_lt_of_le _ hc
  apply mul_lt_mul_of_pos_right _ (pow_pos hpos _)
  push_cast
  linarith

/-- The probability of a closure conditional on five primitive inputs is a mixture.
Here z and w are the free probabilities that the active triple and the other pair
are entirely nonunits. A and B are the conditional success rates on the two triple branches. -/
theorem marginal_mixture (z w A B : ℚ) (h : 1 - z*w ≠ 0) :
    ((1-z)*A + z*(1-w)*B) / (1-z*w) - A =
      z*(1-w)*(B-A) / (1-z*w) := by
  field_simp
  ring

/-- At modulus 4 the all-nonunit triple has eight representatives, all passing.
The published five-arm count yields the distinct three-arm marginal. -/
theorem mod_four_marginals :
    oneClosureNumerator 2 4 = 16*44 + 12*8 ∧
    (44 / 56 : ℚ) = 11/14 ∧
    (800 / 992 : ℚ) = 25/31 ∧ (11 / 14 : ℚ) ≠ 25/31 := by
  have h := finite_dependence.1
  norm_num [h]

/-- Every prime power supported on six cells is charged six times in the root product. -/
theorem critical_divisor (P : Finset ℕ) (e : ℕ → ℕ) (r : Cell → ℕ)
    (support : ℕ → Finset Cell) (prime : ∀ p ∈ P, p.Prime)
    (six : ∀ p ∈ P, (support p).card = 6)
    (divides : ∀ p ∈ P, ∀ ij ∈ support p, p ^ e p ∣ r ij) :
    (∏ p ∈ P, p ^ e p)^6 ∣ ∏ ij : Cell, r ij := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_prod, Nat.cast_prod]
  simp only [Nat.cast_pow, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact (((Nat.coprime_primes (prime p hp) (prime q hq)).2 hne).isCoprime.pow).pow
  · intro p hp
    have H := Finset.prod_dvd_prod_of_dvd (s := support p) (fun _ => (p : ℤ) ^ e p)
      (fun ij => (r ij : ℤ)) (fun ij hij => by exact_mod_cast divides p hp ij hij)
    rw [Finset.prod_const, six p hp] at H
    exact H.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))

/-- A uniform all-grid bound for the product of charged prime powers. -/
theorem critical_height (P : Finset ℕ) (e : ℕ → ℕ) (r : Cell → ℕ) (H : ℕ)
    (support : ℕ → Finset Cell) (prime : ∀ p ∈ P, p.Prime)
    (six : ∀ p ∈ P, (support p).card = 6)
    (divides : ∀ p ∈ P, ∀ ij ∈ support p, p ^ e p ∣ r ij)
    (pos : ∀ ij, 0 < r ij) (height : ∀ ij, r ij ≤ H) :
    (∏ p ∈ P, p ^ e p)^2 ≤ H^3 := by
  have pp : 0 < ∏ ij : Cell, r ij := Finset.prod_pos fun i _ => pos i
  have hb : (∏ ij : Cell, r ij) ≤ H^9 := by
    simpa using Finset.prod_le_prod' (s := (univ : Finset Cell))
      (f := r) (g := fun _ => H) (fun i _ => height i)
  have D := (Nat.le_of_dvd pp (critical_divisor P e r support prime six divides)).trans hb
  apply le_of_not_gt
  intro contra
  have E := Nat.pow_lt_pow_left contra (by decide : 3 ≠ 0)
  rw [← pow_mul, ← pow_mul] at E
  exact (not_lt_of_ge D) E

/-- The debt of the squared weights is the square of a single divisor count. -/
theorem critical_divisor_count (P : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 + e p)) = (∏ p ∈ P, p ^ e p).divisors.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p Q hnot ih =>
    have hp := prime p (by simp)
    have hQ (q : ℕ) (hq : q ∈ Q) := prime q (Finset.mem_insert_of_mem hq)
    have cp : Nat.Coprime (p ^ e p) (∏ q ∈ Q, q ^ e q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have ne : p ≠ q := fun H => hnot (H ▸ hq)
      exact ((Nat.coprime_primes hp (hQ q hq)).mpr ne).pow _ _
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, cp.card_divisors_mul,
      Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, ih hQ, add_comm 1]

private theorem weight_sum (n : ℕ) :
    (∑ e ∈ range (n+1), 1 / ((e : ℝ)+1)^2) ≤ 2 - 1 / ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₁ : 0 < (n : ℝ)+1 := by positivity
    have h₂ : 0 < (n : ℝ)+1+1 := by positivity
    have e : 1 / ((n : ℝ)+1+1)^2 ≤ 1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+1+1) := by
      have eq : 1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+1+1) =
          1 / (((n : ℝ)+1)*((n : ℝ)+1+1)) := by
        field_simp
        ring
      rw [eq]
      apply one_div_le_one_div_of_le (mul_pos h₁ h₂)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) h₂.le
    linarith

/-- An exact-depth bound C gives a uniform bound after squared weighting.
The arithmetic upper bound on the layer masses is an explicit hypothesis. -/
theorem weighted_depth_mass (n : ℕ) (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (cap : ∀ e < n+1, m e ≤ C) :
    (∑ e ∈ range (n+1), m e / ((e : ℝ)+1)^2) ≤ 2*C := by
  calc
    _ ≤ ∑ e ∈ range (n+1), C / ((e : ℝ)+1)^2 :=
      Finset.sum_le_sum fun e he => div_le_div_of_nonneg_right (cap e (mem_range.mp he)) (sq_nonneg _)
    _ = C * ∑ e ∈ range (n+1), 1 / ((e : ℝ)+1)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left ((weight_sum n).trans (sub_le_self _ (by positivity))) hC
    _ = _ := mul_comm ..

#print axioms critical_divisor_count
#print axioms weighted_depth_mass
#print axioms physical_layers
#print axioms physical_unbounded
#print axioms marginal_mixture
#print axioms mod_four_marginals
#print axioms critical_divisor
#print axioms critical_height
end OMA.SemiMagicCubes.WholeSquareRarityLocalLayers
