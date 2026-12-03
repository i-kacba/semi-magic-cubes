import ThirdRowSevenLabelChart
import ThirdRowSevenLabelSieve0
import ThirdRowSevenLabelSieve1
import ThirdRowSevenLabelSieve2
import ThirdRowSevenLabelSieve3

/-! # No row label with reduced denominator 7³ at scale 133

For a primitive row with gaps 152551 and 8727992, no label of any of the four forms
`b-a, c-b, c-a, a+b+c` has reduced denominator `343`. Equivalently, 7 is never the whole
exclusive root-denominator part `rootDen k` of a form.

Write the label as `n/343` with `0 < n ≤ 343·6K` and `7 ∤ n`. At each of the 28 chart
primes `q` (23 from `RowThreeSplitMasks.table`, 5 from `ThirdRowSevenLabelMasks`)
`ThirdRowSevenLabelChart.chart_of_label` places `n/343 mod q` in the chart, so it is a
set bit of the mask. The wheel sieve `ThirdRowSevenLabelSieve<k>` shows that no such
`n` exists for any form `k`. -/

namespace OMA.SemiMagicCubes.ThirdRowSevenLabel

open RowLabelDenominators RowThreeSplitMasks RowThreeSplitLocalSieve

theorem all_classes (k : Fin 4) : ∀ r < M, wheelOK k r = true → classRes k r = 0 := by
  fin_cases k
  exacts [all_0, all_1, all_2, all_3]

private theorem chart_data : (table ++ extra).all (fun e =>
    decide (e.1.Prime ∧ e.1 ≠ 3) && 343 * inv 343 e.1 % e.1 == 1) = true := by
  decide +kernel

private theorem wheel_found : (table.find? fun e => e.1 == 163).isSome = true ∧
    (table.find? fun e => e.1 == 157).isSome = true := by decide +kernel

private theorem seven_mask : ∀ v < 7, v ≠ 0 → (126 : ℕ).testBit v = true := by decide

/-- The label `n/343` passes the mask at every chart prime. -/
private theorem chart_ok (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) (k : Fin 4)
    (hd : (r.label k).den = 343) {pm : ℕ × (Fin 4 → ℕ)} (hpm : pm ∈ table ++ extra) :
    ok pm.1 (pm.2 k) (inv 343 pm.1) (r.label k).num.natAbs = true := by
  have h := List.all_eq_true.mp chart_data pm hpm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hp, h3⟩, hinv⟩ := h
  have inv1 : ((343 : ℕ) : ZMod pm.1) * (inv 343 pm.1 : ZMod pm.1) = 1 := by
    have := congrArg (fun x : ℕ => (x : ZMod pm.1)) hinv
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using this
  have : Fact (1 < pm.1) := ⟨hp.one_lt⟩
  have d0 : ((r.label k).den : ZMod pm.1) ≠ 0 := by
    rw [hd]
    intro z
    rw [z, zero_mul] at inv1
    exact zero_ne_one inv1
  have hm : ((inv 343 pm.1 * (r.label k).num.natAbs % pm.1 : ℕ) : ZMod pm.1) * (r.label k).den = (r.label k).num.natAbs := by
    rw [hd, ZMod.natCast_mod, Nat.cast_mul]
    linear_combination ((r.label k).num.natAbs : ZMod pm.1) * inv1
  have c := chart_of_label r hH hK k hp h3 d0 hm
  rcases List.mem_append.mp hpm with ht | he
  · have b := table_sound pm ht k _ c
    simpa [ok, Nat.mod_mod] using b
  · have b := extra_sound pm he k _ c
    simpa [ok, Nat.mod_mod] using b

/-- No label of a primitive scale-133 row has reduced denominator `7³`. -/
theorem label_den_ne (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) (k : Fin 4) :
    (r.label k).den ≠ 343 := by
  intro hd
  let x := r.label k
  let n := x.num.natAbs
  have xp : 0 < x := r.label_pos k
  have nx : (n : ℚ) = x * x.den := by
    have j := Int.natAbs_of_nonneg (Rat.num_pos.mpr xp).le
    exact (Int.cast_natCast _).symm.trans ((congrArg (fun u : ℤ => (u:ℚ)) j).trans x.mul_den_eq_num.symm)
  have hn : n ≤ N := by
    have le := r.label_le k
    rw [hK] at le
    push_cast at le
    have : (n : ℚ) ≤ 343 * (6 * 8727992) := by
      rw [nx, hd]
      push_cast
      linarith
    show n ≤ 343 * (6 * 8727992)
    exact_mod_cast this
  have cop : Nat.Coprime n 343 := hd ▸ x.reduced
  have n7 : n % 7 ≠ 0 := by
    intro z
    have d7 : 7 ∣ Nat.gcd n 343 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero z) (by decide)
    rw [cop.gcd_eq_one] at d7
    omega
  -- the wheel
  have wheel (q : ℕ) (hq : (table.find? fun e => e.1 == q).isSome = true) :
      ok q (maskAt q k) (inv 343 q) n = true := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hq
    have mem := List.mem_of_find?_eq_some he
    have eq : e.1 = q := by simpa using List.find?_some he
    have ma : maskAt q = e.2 := by simp [maskAt, he]
    have := chart_ok r hH hK k hd (List.mem_append_left extra mem)
    rw [eq] at this
    rw [ma]
    exact this
  have hw : wheelOK k n = true := by
    simp only [wheelOK, Bool.and_eq_true]
    exact ⟨wheel 163 wheel_found.1, wheel 157 wheel_found.2⟩
  -- the remaining checks
  have hrest : ∀ e ∈ rest k, ok e.1 e.2.1 e.2.2 n = true := by
    intro e he
    simp only [rest, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨pm, hpm, rfl⟩
    · simp only [ok, one_mul]
      exact seven_mask _ (Nat.mod_lt _ (by decide)) n7
    · have mem : pm ∈ table ++ extra := by
        simp only [restPrimes, List.mem_append, List.mem_filter] at hpm
        rcases hpm with ⟨h, _⟩ | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
      exact chart_ok r hH hK k hd mem
  exact no_numerator (all_classes k) hn hw hrest

/-- Equivalently, 7 is never the exclusive root-denominator part of a form. -/
theorem rootDen_ne_seven (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) (k : Fin 4) :
    r.rootDen k ≠ 7 := by
  intro h
  apply label_den_ne r hH hK k
  rw [r.label_den, h]
  norm_num

#print axioms label_den_ne
#print axioms rootDen_ne_seven

end OMA.SemiMagicCubes.ThirdRowSevenLabel
