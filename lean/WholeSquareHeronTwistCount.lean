import WholeSquareHeronGlobalMenu
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Arithmetic transfer from an external fixed-twist count and rank budget.
The inputs say nothing about the height or the sixth-power scale of a grid. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTwistCount

open WholeSquareHeronGlobalMenu (Square key raw raw_ne_zero signed_extraction)

abbrev Fibre (d : ℤ) := {g : Square // key g = d}
abbrev Bounded (D : ℕ) := {g : Square // (key g).natAbs ≤ D}

/-- The written fixed-twist count, with no restriction on root height. -/
def FixedCount (rank : ℤ → ℕ) (C : ℝ) : Prop :=
  ∀ d : ℤ, d ≠ 0 → Finite (Fibre d) ∧ (Nat.card (Fibre d) : ℝ) ≤ C^(1+rank d)

theorem key_ne_zero (g : Square) : key g ≠ 0 := by
  intro hz
  have h := signed_extraction (raw_ne_zero g)
  change raw g.val = key g * _ at h
  rw [hz, zero_mul] at h
  exact raw_ne_zero g h

private def keys (D : ℕ) : Finset ℤ := (Finset.Icc (-(D : ℤ)) D).erase 0

private theorem keys_card (D : ℕ) : (keys D).card = 2*D := by
  have h : (0 : ℤ) ∈ Finset.Icc (-(D : ℤ)) D := by
    rw [Finset.mem_Icc]
    omega
  rw [keys, Finset.card_erase_of_mem h, Int.card_Icc]
  omega

theorem count_of_fibre_cap (D : ℕ) (M : ℝ)
    (cap : ∀ d ∈ keys D, Finite (Fibre d) ∧ (Nat.card (Fibre d) : ℝ) ≤ M) :
    Finite (Bounded D) ∧ (Nat.card (Bounded D) : ℝ) ≤ 2*(D : ℝ)*M := by
  classical
  let W := keys D
  let code (g : Bounded D) : Σ d : ↥W, Fibre d.val :=
    ⟨⟨key g.val, by
      apply Finset.mem_erase.mpr
      refine ⟨key_ne_zero _, Finset.mem_Icc.mpr ?_⟩
      have h := g.property
      omega⟩, ⟨g.val,rfl⟩⟩
  have inj : Function.Injective code := by
    intro a b h
    exact Subtype.ext (congrArg (fun c : Σ d : ↥W, Fibre d.val => c.2.val) h)
  let (d : ↥W) : Finite (Fibre d.val) := (cap d.val d.property).1
  refine ⟨Finite.of_injective code inj, ?_⟩
  have hcard := Nat.card_le_card_of_injective code inj
  rw [Nat.card_sigma] at hcard
  calc
    _ ≤ (↑(∑ d : ↥W, Nat.card (Fibre d.val)) : ℝ) := by exact_mod_cast hcard
    _ = ∑ d : ↥W, (Nat.card (Fibre d.val) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _ : ↥W, M := Finset.sum_le_sum fun d _ => (cap d.val d.property).2
    _ = _ := by simp [W, keys_card]

/-- A crude quadratic class number bound and the written reflection and
3-isogeny rank budget give an explicit pointwise power bound. -/
theorem elementary_rank_power {r ρ δ m : ℕ} (hm : 0 < m)
    (classCap : 3^ρ ≤ 4*δ)
    (rankCap : r ≤ 7 + 2*ρ + 2*m.primeFactors.card) :
    3^r ≤ (16*3^7)*(δ*m^2)^2 := by
  have mf : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have support : 3^m.primeFactors.card ≤ m^2 := by
    calc
      _ = ∏ _ ∈ m.primeFactors, (3 : ℕ) := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p^2 := Finset.prod_le_prod'
        (fun p hp => by
          have h := (Nat.prime_of_mem_primeFactors hp).two_le
          nlinarith)
      _ = (∏ p ∈ m.primeFactors, p)^2 := by rw [Finset.prod_pow]
      _ ≤ m^2 := Nat.pow_le_pow_left mf 2
  calc
    _ ≤ 3^(7+2*ρ+2*m.primeFactors.card) := pow_le_pow_right₀ (by decide) rankCap
    _ = 3^7*(3^ρ)^2*(3^m.primeFactors.card)^2 := by
      rw [pow_add, pow_add, mul_comm 2 ρ, pow_mul,
        mul_comm 2 m.primeFactors.card, pow_mul]
    _ ≤ 3^7*(4*δ)^2*(m^2)^2 := by gcongr
    _ = _ := by ring

/-- A pointwise bound on (3^r) transfers to every grid in the class box.
Here (K X^	heta) may come from any uniform rank or torsion estimate. -/
theorem polynomial_count (D : ℕ) (rank : ℤ → ℕ) {C K θ : ℝ}
    (hC : 1 ≤ C) (hK : 0 < K) (hD : 0 < D)
    (fixed : FixedCount rank C)
    (rankCap : ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ D →
      (3 : ℝ)^rank d ≤ K*(D : ℝ)^θ) :
    Finite (Bounded D) ∧
      (Nat.card (Bounded D) : ℝ) ≤ 2*C*K^(Real.logb 3 C)*(D : ℝ)^(1+θ*Real.logb 3 C) := by
  let logC := Real.logb 3 C
  have hLogC : 0 ≤ logC := Real.logb_nonneg (by norm_num) hC
  have scale : (3 : ℝ)^logC = C := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have cap (d : ℤ) (hd : d ∈ keys D) :
      Finite (Fibre d) ∧ (Nat.card (Fibre d) : ℝ) ≤ C*(K*(D : ℝ)^θ)^logC := by
    obtain ⟨nz, hd⟩ := Finset.mem_erase.mp hd
    have h := Finset.mem_Icc.mp hd
    have dn : d.natAbs ≤ D := by omega
    obtain ⟨fin, count⟩ := fixed d nz
    refine ⟨fin,count.trans ?_⟩
    rw [Nat.add_comm 1 (rank d), pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      C^rank d = ((3 : ℝ)^rank d)^logC := by
        rw [← scale, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
          mul_comm (rank d : ℝ) logC, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (rankCap d nz dn) hLogC
  obtain ⟨fin, bound⟩ := count_of_fibre_cap D (C*(K*(D : ℝ)^θ)^logC) cap
  refine ⟨fin,bound.trans_eq ?_⟩
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hd.le,
    Real.rpow_add hd, Real.rpow_one]
  dsimp only [logC]
  ring

/-- The fully specified elementary constant, taking the written class
number and reflection bounds as hypotheses. -/
theorem elementary_total (D : ℕ) (rank : ℤ → ℕ) {C : ℝ} (hC : 1 ≤ C) (hD : 0 < D)
    (fixed : FixedCount rank C)
    (descent : ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ D →
      ∃ δ m ρ : ℕ, d.natAbs = δ*m^2 ∧ 0 < m ∧ 3^ρ ≤ 4*δ ∧
        rank d ≤ 7+2*ρ+2*m.primeFactors.card) :
    Finite (Bounded D) ∧ (Nat.card (Bounded D) : ℝ) ≤
      2*C*(16*3^7 : ℝ)^(Real.logb 3 C)*(D : ℝ)^(1+2*Real.logb 3 C) := by
  apply polynomial_count D rank hC (by positivity) hD fixed
  intro d hn hd
  obtain ⟨δ,m,ρ,shape,mp,hC₃,hr⟩ := descent d hn hd
  have b := elementary_rank_power mp hC₃ hr
  rw [← shape] at b
  rw [Real.rpow_two]
  exact_mod_cast b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))

/-- Passing from a polynomial class cap to a subpower height regime. -/
theorem subpower_transfer {N A B X a ε : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hB : 0 < B) (ha : 0 < a)
    (hN : N ≤ A*X^a) (growth : X ≤ B^(ε/a)) : N ≤ A*B^ε := by
  apply hN.trans
  apply mul_le_mul_of_nonneg_left _ hA
  calc
    X^a ≤ (B^(ε/a))^a := Real.rpow_le_rpow hX growth ha.le
    _ = B^ε := by rw [← Real.rpow_mul hB.le, div_mul_cancel₀ _ ha.ne']

#print axioms key_ne_zero
#print axioms count_of_fibre_cap
#print axioms elementary_rank_power
#print axioms polynomial_count
#print axioms elementary_total
#print axioms subpower_transfer

end OMA.SemiMagicCubes.WholeSquareHeronTwistCount
