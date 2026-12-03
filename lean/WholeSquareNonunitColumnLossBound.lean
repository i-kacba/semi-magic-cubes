import WholeSquareMixedVandermondeArithmetic
import NonunitGapDeterminant

/-! Credit to the mixed minor at an inert prime with one nonunit column. -/

namespace OMA.SemiMagicCubes.WholeSquareNonunitColumnLossBound

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde CompatibleGap Polynomial

/-- Adjacent differences can be formed from successive column differences. -/
private theorem minor_column_profiles {R : Type} [CommRing R] (g : Grid R) :
    let a := fun i => g i 1 - g i 0
    let b := fun i => g i 2 - g i 1
    minor g = (a 1-a 0)*(b 2-b 0) - (b 1-b 0)*(a 2-a 0) := by
  simp only [minor, m, show (0 : Fin 2).castSucc = 0 from rfl,
    show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

private theorem profile_vandermonde (P Q : ℤ[X]) (x : Fin 3 → ℤ) :
    delta x ∣
      (P.eval (x 1)-P.eval (x 0))*(Q.eval (x 2)-Q.eval (x 0)) -
      (Q.eval (x 1)-Q.eval (x 0))*(P.eval (x 2)-P.eval (x 0)) := by
  refine ⟨pdd₁ P (x 0) (x 1)*pdd₂ Q (x 0) (x 1) (x 2) -
    pdd₁ Q (x 0) (x 1)*pdd₂ P (x 0) (x 1) (x 2), ?_⟩
  have e (F : ℤ[X]) : pdd₁ F (x 0) (x 2) =
      pdd₁ F (x 0) (x 1) + (x 2-x 1)*pdd₂ F (x 0) (x 1) (x 2) := by
    linear_combination pdd₁_sub F (x 0) (x 1) (x 2)
  simp only [eval_sub_eval, e P, e Q, delta]
  ring

/-- The factor consists of the root Vandermonde and the gap between the unit columns. -/
theorem polynomial_model_dvd (e : ℕ) (x : Fin 3 → ℤ) (c₁ c₂ : ℤ) :
    delta x * (c₂-c₁) ∣ minor (fun i => ![x i, (c₁+x i^3)^e, (c₂+x i^3)^e]) := by
  let P : ℤ[X] := (C c₁ + X^3)^e - X
  let Q : ℤ[X] := dd₁ e (C c₁ + X^3) (C c₂ + X^3)
  have cubic (y : ℤ) :
      (c₂+y^3)^e-(c₁+y^3)^e = (c₂-c₁)*Q.eval y := by
    change _ = _ * evalRingHom y (dd₁ e _ _)
    rw [map_dd₁]
    simp only [map_add, map_pow, coe_evalRingHom, eval_C, eval_X]
    rw [pow_sub_pow_dd₁, show c₂+y^3-(c₁+y^3)=c₂-c₁ by ring]
  have middle (y : ℤ) : (c₁+y^3)^e-y = P.eval y := by simp [P]
  have h := minor_column_profiles (g := fun i => ![x i, (c₁+x i^3)^e, (c₂+x i^3)^e])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  rw [h]
  simp only [middle, cubic]
  have factor : (P.eval (x 1)-P.eval (x 0))*((c₂-c₁)*Q.eval (x 2)-(c₂-c₁)*Q.eval (x 0)) -
      ((c₂-c₁)*Q.eval (x 1)-(c₂-c₁)*Q.eval (x 0))*(P.eval (x 2)-P.eval (x 0)) =
      ((P.eval (x 1)-P.eval (x 0))*(Q.eval (x 2)-Q.eval (x 0)) -
      (Q.eval (x 1)-Q.eval (x 0))*(P.eval (x 2)-P.eval (x 0)))*(c₂-c₁) := by ring
  rw [factor]
  exact mul_dvd_mul_right (profile_vandermonde P Q x) (c₂-c₁)

/-- The model factor divides the mixed minor modulo N. -/
theorem factor_congruence {N : ℕ} {g : Grid ℤ} (e : ℕ)
    (x : Fin 3 → ℤ) (c₁ c₂ : ℤ)
    (h : ∀ i j, (g i j : ZMod N) =
      (((![x i, (c₁+x i^3)^e, (c₂+x i^3)^e] : Fin 3 → ℤ) j : ℤ) : ZMod N)) :
    ∃ q : ℤ, (N : ℤ) ∣ minor g - (delta x*(c₂-c₁))*q := by
  let F : Grid ℤ := fun i => ![x i, (c₁+x i^3)^e, (c₂+x i^3)^e]
  have eq : (fun i j => (g i j : ZMod N)) = fun i j => (F i j : ZMod N) := by
    funext i j
    exact h i j
  have mapMinor (T : Grid ℤ) : ((minor T : ℤ) : ZMod N) = minor (fun i j => (T i j : ZMod N)) := by
    simp only [minor, m, Int.cast_mul, Int.cast_add, Int.cast_sub]
  obtain ⟨q,hq⟩ : delta x*(c₂-c₁) ∣ minor F := polynomial_model_dvd e x c₁ c₂
  refine ⟨q, ?_⟩
  rw [← hq]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub, mapMinor, mapMinor, eq, sub_self]

/-- Every common divisor of N and the model factor divides the mixed minor. -/
theorem credit_mod {N : ℕ} {d : ℤ} {g : Grid ℤ} (e : ℕ)
    (x : Fin 3 → ℤ) (c₁ c₂ : ℤ) (hN : d ∣ (N : ℤ)) (hd : d ∣ delta x*(c₂-c₁))
    (h : ∀ i j, (g i j : ZMod N) =
      (((![x i, (c₁+x i^3)^e, (c₂+x i^3)^e] : Fin 3 → ℤ) j : ℤ) : ZMod N)) :
    d ∣ minor g := by
  obtain ⟨q,hq⟩ := factor_congruence e x c₁ c₂ h
  simpa using dvd_add (hN.trans hq) (dvd_mul_of_dvd_left hd q)

private theorem inverse_exponent {p n : ℕ} (hp : p.Prime) (hi : p % 3 = 2) (hn : 0 < n) :
    ∃ e k : ℕ, 3 * e = 1 + Nat.totient (p^n)*k := by
  apply exists_inv_three
  rw [Nat.totient_prime_pow hp (by omega)]
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h3) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · have := hp.two_le
    omega

private theorem cube_power {p n e k : ℕ} (hp : p.Prime)
    (inverse : 3*e = 1 + Nat.totient (p^n)*k) (x : ℤ) (hu : ¬ (p : ℤ) ∣ x) :
    (x : ZMod (p^n)) = ((x : ZMod (p^n))^3)^e := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a,b,hab⟩ := (((Prime.coprime_iff_not_dvd pp).mpr hu).pow_left (m := n)).symm
  have zero : ((p : ℤ)^n : ZMod (p^n)) = 0 := by
    exact_mod_cast ZMod.natCast_self (p^n)
  have unit : IsUnit (x : ZMod (p^n)) := by
    refine IsUnit.of_mul_eq_one (a : ZMod (p^n)) ?_
    have e := congrArg (Int.cast : ℤ → ZMod (p^n)) hab
    push_cast at e zero
    rw [zero,mul_zero,add_zero,mul_comm] at e
    exact e
  obtain ⟨u,eu⟩ := unit
  have e : (u : ZMod (p^n)) ^ Nat.totient (p^n) = 1 := by
    rw [← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  rw [← eu,← pow_mul,inverse,pow_add,pow_one,pow_mul,e,one_pow,mul_one]

/-- Every p-power in the model factor is credited to the mixed minor. -/
theorem inert_credit {p n : ℕ} [hp : Fact p.Prime] (hi : p % 3 = 2)
    {g : Grid ℤ} {x : Fin 3 → ℤ} {c₁ c₂ : ℤ}
    (hx : ∀ i, g i 0 = x i)
    (h₁ : ∀ i, g i 1 ^ 3 = c₁ + x i ^ 3) (h₂ : ∀ i, g i 2 ^ 3 = c₂ + x i ^ 3)
    (u₁ : ∀ i, ¬ (p : ℤ) ∣ g i 1) (u₂ : ∀ i, ¬ (p : ℤ) ∣ g i 2)
    (hd : (p : ℤ)^n ∣ delta x*(c₂-c₁)) : (p : ℤ)^n ∣ minor g := by
  by_cases hn : 0 < n
  · obtain ⟨e,k,he⟩ := inverse_exponent hp.out hi hn
    refine credit_mod (N := p^n) e x c₁ c₂ (by rw [Nat.cast_pow]) hd ?_
    intro i j
    fin_cases j
    · simpa using congrArg (Int.cast : ℤ → ZMod (p^n)) (hx i)
    · change (g i 1 : ZMod (p^n)) = (((c₁+x i^3)^e : ℤ) : ZMod (p^n))
      rw [← h₁ i, Int.cast_pow, Int.cast_pow]
      exact cube_power hp.out he (g i 1) (u₁ i)
    · change (g i 2 : ZMod (p^n)) = (((c₂+x i^3)^e : ℤ) : ZMod (p^n))
      rw [← h₂ i, Int.cast_pow, Int.cast_pow]
      exact cube_power hp.out he (g i 2) (u₂ i)
  · simp [show n = 0 by omega]

private theorem gap_coordinates (g : Grid ℤ) :
    SixGaps.gapProduct g = delta (fun i => g i 0 ^ 3)*delta (fun j => g 0 j ^ 3) := by
  simp only [SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose, Fin.prod_univ_three,
    indexPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, delta]
  ring

private theorem rotate_minor (g : Grid ℤ) (j₀ : Fin 3) :
    minor (fun i j => g i (j+j₀)) = minor g := by
  rw [minor_column_profiles, minor_column_profiles (g := g)]
  obtain rfl | rfl | rfl : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by omega
  all_goals
    simp only [zero_add, add_zero, show (1 : Fin 3)+1 = 2 by decide,
      show (2 : Fin 3)+1 = 0 by decide, show (1 : Fin 3)+2 = 0 by decide,
      show (2 : Fin 3)+2 = 1 by decide] <;> ring

private theorem rotate_col_delta (f : Fin 3 → ℤ) (j₀ : Fin 3) :
    delta (fun j => f (j+j₀)) = delta f := by
  obtain rfl | rfl | rfl : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by omega
  all_goals
    simp only [delta, zero_add, add_zero, show (1 : Fin 3)+1 = 2 by decide,
      show (2 : Fin 3)+1 = 0 by decide, show (1 : Fin 3)+2 = 0 by decide,
      show (2 : Fin 3)+2 = 1 by decide] <;> ring

private theorem val_le_of_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} {z : ℤ}
    (hz : z ≠ 0) (h : (p : ℤ)^n ∣ z) : n ≤ padicValInt p z :=
  ((padicValInt_dvd_iff _ _).mp h).resolve_left hz

private theorem residual_le {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {d : ℕ} (h : padicValInt p (SixGaps.gapProduct g) ≤ padicValInt p (minor g)+d) :
    padicValInt p (residual g) ≤ d := by
  let Δ := SixGaps.gapProduct g
  let c := captured g
  have dp := ResidualGapProduct.gapProduct_pos hg
  have cp : 0 < c := by unfold c captured; exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) dp.ne'
  have dd : (p : ℤ)^min (padicValInt p Δ) (padicValInt p (minor g)) ∣ c := by
    unfold c captured
    apply Int.dvd_coe_gcd
    · exact (pow_dvd_pow (p : ℤ) (min_le_left (padicValInt p Δ) (padicValInt p (minor g)))).trans
        (padicValInt_dvd Δ)
    · exact (pow_dvd_pow (p : ℤ) (min_le_right (padicValInt p Δ) (padicValInt p (minor g)))).trans
        (padicValInt_dvd (minor g))
  have l := val_le_of_dvd cp.ne' dd
  have e := congrArg (padicValInt p) (residual_factor g)
  change padicValInt p Δ = padicValInt p (c*residual g) at e
  rw [padicValInt.mul (p := p) cp.ne' (residual_pos hg).ne'] at e
  change padicValInt p Δ ≤ padicValInt p (minor g)+d at h
  omega

/-- The least and middle depths of the three roots in the nonunit column are s and b. -/
theorem residual_valuation_bound {p : ℕ} [hp : Fact p.Prime] (hi : p % 3 = 2)
    {g : Grid ℤ} (hg : SortedRootGrid g) (j₀ : Fin 3)
    (pattern : ∀ i j, (p : ℤ) ∣ g i j ↔ j = j₀) :
    let v := fun i => padicValInt p (g i j₀)
    let s := min (v 0) (min (v 1) (v 2))
    let b := max (min (v 0) (v 1)) (max (min (v 0) (v 2)) (min (v 1) (v 2)))
    padicValInt p (residual g) ≤ 2*(2*s+b) := by
  let G : Grid ℤ := fun i j => g i (j+j₀)
  let x : Fin 3 → ℤ := fun i => g i j₀
  let c₁ := G 0 1 ^ 3 - x 0 ^ 3
  let c₂ := G 0 2 ^ 3 - x 0 ^ 3
  have hx (i : Fin 3) : G i 0 = x i := by simp [G, x]
  have cx (i j : Fin 3) : G i j ^ 3 = G 0 j ^ 3 - x 0 ^ 3 + x i ^ 3 := by
    dsimp [G, x]
    linear_combination hg.2.2.2.2 i (j+j₀) - hg.2.2.2.2 i j₀
  have hx0 (i : Fin 3) : x i ≠ 0 := (hg.2.1 i j₀).ne'
  have xne {i k : Fin 3} (hik : i ≠ k) : x i ≠ x k := fun e => hik (hg.1 e).1
  have ud (i j : Fin 3) (hj : j ≠ 0) : ¬ (p : ℤ) ∣ G i j := by
    intro h
    have e := (pattern i (j+j₀)).mp h
    apply hj
    exact add_right_cancel (by simpa using e : j+j₀ = 0+j₀)
  have pd (i : Fin 3) : (p : ℤ) ∣ x i := (pattern i j₀).mpr rfl
  have cub (j : Fin 3) (hj : j ≠ 0) : ¬ (p : ℤ) ∣ G 0 j ^ 3 - x 0 ^ 3 := by
    intro h
    have d : (p : ℤ) ∣ G 0 j ^ 3 := by
      simpa using dvd_add h (dvd_pow (pd 0) (by decide : (3 : ℕ) ≠ 0))
    exact ud 0 j hj ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow d)
  have cu₁ : ¬ (p : ℤ) ∣ c₁ := cub 1 (by decide)
  have cu₂ : ¬ (p : ℤ) ∣ c₂ := cub 2 (by decide)
  have c₀ : c₂-c₁ ≠ 0 := by
    intro h
    have eq : G 0 2 ^ 3 = G 0 1 ^ 3 := by dsimp [c₁,c₂] at h; linarith
    have inj : Function.Injective (fun y : ℤ => y^3) :=
      (Odd.strictMono_pow (by decide : Odd 3)).injective
    have bad : (2 : Fin 3) + j₀ = 1 + j₀ := (hg.1 (inj eq)).2
    exact (by decide : (2 : Fin 3) ≠ 1) (add_right_cancel bad)
  have cube_ne {i k : Fin 3} (hik : i ≠ k) : x i ^ 3 ≠ x k ^ 3 :=
    fun e => xne hik ((Odd.strictMono_pow (by decide : Odd 3)).injective e)
  have gap_eq : SixGaps.gapProduct g =
      delta (fun i => x i ^ 3) * (c₁*(c₂-c₁)*c₂) := by
    rw [gap_coordinates, ← rotate_col_delta (fun j => g 0 j ^ 3) j₀]
    have rows : delta (fun i => g i 0 ^ 3) = delta (fun i => x i ^ 3) := by
      unfold delta
      have R (i k : Fin 3) : g k 0 ^ 3 - g i 0 ^ 3 = x k ^ 3 - x i ^ 3 := by
        dsimp [x]
        linear_combination hg.2.2.2.2 i j₀ - hg.2.2.2.2 k j₀
      rw [R, R, R]
    rw [rows]
    congr 1
    change delta (fun j => G 0 j ^ 3) = _
    simp only [delta, hx]
    dsimp [c₁, c₂]
    ring
  have vgap : padicValInt p (SixGaps.gapProduct g) =
      padicValInt p (delta x*(c₂-c₁)) +
        2*(min (padicValInt p (x 0)) (padicValInt p (x 1)) +
           min (padicValInt p (x 1)) (padicValInt p (x 2)) +
           min (padicValInt p (x 0)) (padicValInt p (x 2))) := by
    have prod_val (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
        padicValInt p (a*b*c) = padicValInt p a + padicValInt p b + padicValInt p c := by
      rw [padicValInt.mul (mul_ne_zero ha hb) hc, padicValInt.mul ha hb]
    have n₁ : c₁ ≠ 0 := fun h => cu₁ (h ▸ dvd_zero _)
    have n₂ : c₂ ≠ 0 := fun h => cu₂ (h ▸ dvd_zero _)
    have nx (i k : Fin 3) (hik : i ≠ k) : x k-x i ≠ 0 := sub_ne_zero.mpr (xne hik).symm
    have nc (i k : Fin 3) (hik : i ≠ k) : x k^3-x i^3 ≠ 0 :=
      sub_ne_zero.mpr (cube_ne hik).symm
    have nX : delta x ≠ 0 := mul_ne_zero (mul_ne_zero (nx 0 1 (by decide)) (nx 1 2 (by decide)))
      (nx 0 2 (by decide))
    have nC : delta (fun i => x i ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (nc 0 1 (by decide)) (nc 1 2 (by decide))) (nc 0 2 (by decide))
    rw [gap_eq, padicValInt.mul nC (mul_ne_zero (mul_ne_zero n₁ c₀) n₂),
      padicValInt.mul nX c₀, prod_val _ _ _ n₁ c₀ n₂,
      padicValInt.eq_zero_of_not_dvd cu₁, padicValInt.eq_zero_of_not_dvd cu₂]
    unfold delta
    rw [prod_val _ _ _ (nx 0 1 (by decide)) (nx 1 2 (by decide)) (nx 0 2 (by decide)),
      prod_val _ _ _ (nc 0 1 (by decide)) (nc 1 2 (by decide)) (nc 0 2 (by decide))]
    have a := NonunitGapDeterminant.diff_val hi (hx0 0) (hx0 1) (xne (by decide : (0 : Fin 3) ≠ 1))
    have b := NonunitGapDeterminant.diff_val hi (hx0 1) (hx0 2) (xne (by decide : (1 : Fin 3) ≠ 2))
    have c := NonunitGapDeterminant.diff_val hi (hx0 0) (hx0 2) (xne (by decide : (0 : Fin 3) ≠ 2))
    omega
  have dvd := inert_credit hi hx (fun i => cx i 1) (fun i => cx i 2)
    (fun i => ud i 1 (by decide)) (fun i => ud i 2 (by decide))
    (padicValInt_dvd (p := p) (delta x*(c₂-c₁)))
  have cap := val_le_of_dvd (minor_pos_int hg).ne' (by rwa [← rotate_minor g j₀])
  apply residual_le hg
  dsimp only
  rw [vgap]
  change _ ≤ padicValInt p (minor g) + 2*(2*min (padicValInt p (x 0))
    (min (padicValInt p (x 1)) (padicValInt p (x 2))) +
      max (min (padicValInt p (x 0)) (padicValInt p (x 1)))
        (max (min (padicValInt p (x 0)) (padicValInt p (x 2)))
          (min (padicValInt p (x 1)) (padicValInt p (x 2)))))
  omega

#print axioms polynomial_model_dvd
#print axioms factor_congruence
#print axioms credit_mod
#print axioms inert_credit
#print axioms residual_valuation_bound

end OMA.SemiMagicCubes.WholeSquareNonunitColumnLossBound
