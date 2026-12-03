import CommonBaseProducts
import NoCubeTranslate

/-! Forced divisors of the reduced denominator of the common base of a rational shape. -/

namespace OMA.SemiMagicCubes.CommonBaseDenominator

open NoCubeTranslate FourRectangles

/-- A nonzero-denominator residue is tested against one anchor, including when
the residue of T is zero. -/
def failsAt (p : ℕ) (D : List ℕ) (anchor t : ℕ) : Bool :=
  let e := if t = 0 then anchor else 0
  D.any fun d => !((cubeMask p).testBit (((t+d)*(t+e)^2) % p))

def rejects (p : ℕ) (D : List ℕ) (anchor : ℕ) : Bool :=
  (List.range p).all (failsAt p D anchor)

theorem survives {p : ℕ} [Fact p.Prime] {D : List ℕ} {anchor : ℕ}
    (h0 : 0 ∈ D) (ha : anchor ∈ D) {T : ℚ} (h : AtBase D T) (hv : ¬ p ∣ T.den) :
    failsAt p D anchor ((T.num/T.den : ZMod p).val) = false := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply Bool.eq_false_iff.mpr
  intro fail
  have hB : (T.den : ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  let t : ZMod p := T.num/T.den
  let e := if t.val = 0 then anchor else 0
  have he : e ∈ D := by dsimp [e]; split <;> assumption
  obtain ⟨d,hd,bad⟩ := List.any_eq_true.mp fail
  change Bool.not ((cubeMask p).testBit (((t.val+d)*(t.val+e)^2)%p)) = true at bad
  obtain ⟨k,hk⟩ := triple_cube h hd he he
  have modEq := congrArg (fun z : ℤ => (z : ZMod p)) hk
  push_cast at modEq
  have eq : ((k:ZMod p)/T.den)^3 = (t+d)*(t+e)^2 := by
    dsimp [t]
    rw [div_pow, ← modEq]
    field_simp [hB]
  have vals : ((t+d)*(t+e)^2).val = ((t.val+d)*(t.val+e)^2)%p := by
    rw [← ZMod.val_natCast p ((t.val+d)*(t.val+e)^2)]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have ok := cube_mem_mask ((k:ZMod p)/(T.den:ZMod p))
  rw [eq,vals] at ok
  simp [ok] at bad

theorem denominator_dvd {p : ℕ} [Fact p.Prime] {D : List ℕ} {anchor : ℕ}
    (h0 : 0 ∈ D) (ha : anchor ∈ D) (hc : rejects p D anchor = true)
    {T : ℚ} (h : AtBase D T) : p ∣ T.den := by
  by_contra hv
  let t : ZMod p := T.num/T.den
  have fail := List.all_eq_true.mp hc t.val (List.mem_range.mpr (ZMod.val_lt t))
  exact Bool.noConfusion (fail.symm.trans (survives h0 ha h hv))

def primes : List ℕ :=
  [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,
   211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421]

theorem checks : primes.all (fun p => rejects p offsets 5) = true := by decide +kernel

theorem prime_range {p : ℕ} (hp : p < 433) :
    p ∈ primes ↔ p.Prime ∧ p % 3 = 1 := by
  have check : ∀ i : Fin 433, i.val ∈ primes ↔ i.val.Prime ∧ i.val % 3 = 1 := by decide +kernel
  exact check ⟨p,hp⟩

theorem survivors_433 :
    (List.range 433).filter (fun t => !(failsAt 433 offsets 5 t)) = [423] := by decide +kernel

theorem residue_433 {T : ℚ} (h : AtBase offsets T) (hv : ¬ 433 ∣ T.den) :
    (T.num : ZMod 433) = 423*T.den := by
  let _ : Fact (Nat.Prime 433) := ⟨by norm_num⟩
  let t : ZMod 433 := T.num/T.den
  have hf := survives (by decide : 0 ∈ offsets) (by decide : 5 ∈ offsets) h hv
  have mem : t.val ∈ (List.range 433).filter (fun t => !(failsAt 433 offsets 5 t)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt t), by
      change Bool.not (failsAt 433 offsets 5 (T.num/T.den : ZMod 433).val) = true
      rw [hf]
      rfl⟩
  rw [survivors_433,List.mem_singleton] at mem
  have ht : t = 423 := by
    rw [← ZMod.natCast_zmod_val t, mem]
    rfl
  exact (div_eq_iff (by rwa [Ne,ZMod.natCast_eq_zero_iff] : (T.den : ZMod 433) ≠ 0)).mp ht

theorem local_point_433 : ∀ d ∈ offsets, ∃ y : ZMod 433, y^3*423 = 423+d := by
  intro d hd
  simp [offsets] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def denominatorFactor : ℕ :=
  759696260020863700454477897037178263475880486554529233518427661682512573578775938153

theorem forced_product {T : ℚ} (h : AtBase offsets T) : denominatorFactor ∣ T.den := by
  have e : (∏ p ∈ primes.toFinset, p) =
      denominatorFactor := by
    rw [List.prod_toFinset _ (by decide : primes.Nodup), List.map_id']
    decide +kernel
  rw [← e]
  apply Finset.prod_primes_dvd
  · intro p hp
    have mem := List.mem_toFinset.mp hp
    have lt : primes.all (· < 433) = true := by decide
    exact ((prime_range (of_decide_eq_true (List.all_eq_true.mp lt p mem))).mp mem).1.prime
  · intro p hp
    have mem := List.mem_toFinset.mp hp
    have lt : primes.all (· < 433) = true := by decide
    let _ : Fact p.Prime := ⟨((prime_range (of_decide_eq_true (List.all_eq_true.mp lt p mem))).mp mem).1⟩
    exact denominator_dvd (by decide : 0 ∈ offsets) (by decide : 5 ∈ offsets)
      (List.all_eq_true.mp checks p mem) h

theorem full_divisor {T : ℚ} (h : AtBase offsets T) : 18*denominatorFactor ∣ T.den :=
  (show Nat.Coprime 18 denominatorFactor by decide +kernel).mul_dvd_of_dvd_of_dvd
    (small_divisors h) (forced_product h)

/-- Every integer realization, initially even at rational common scale, has a
scale divisible by the forced denominator and a correspondingly large last root. -/
theorem integer_height {x : ℕ → ℕ} {L : ℚ} (hL : 0 < L) (hx : 0 < x 0)
    (cells : ∀ d ∈ offsets, (x d : ℚ)^3 = (x 0 : ℚ)^3+L*d) :
    (∃ l : ℕ, L = l ∧ 18*denominatorFactor ∣ l) ∧
      123872745850824459574404560776 < x 139 := by
  have e5 := cells 5 (by decide)
  have e34 := cells 34 (by decide)
  let k : ℤ := 7*((x 5:ℤ)^3-(x 0:ℤ)^3)-((x 34:ℤ)^3-(x 0:ℤ)^3)
  have ek : (k : ℚ) = L := by
    dsimp [k]; push_cast; norm_num at e5 e34; linarith
  have kp : 0 < k := by exact_mod_cast (ek.symm ▸ hL : 0 < (k : ℚ))
  let l := k.toNat
  have el : (l:ℚ) = L := by
    rw [← ek]
    exact_mod_cast (Int.toNat_of_nonneg kp.le)
  let T := (x 0:ℚ)^3/l
  have lp : 0 < (l:ℚ) := el.symm ▸ hL
  have xp : 0 < (x 0:ℚ) := by exact_mod_cast hx
  have atT : AtBase offsets T := by
    refine ⟨div_pos (pow_pos xp 3) lp, ?_⟩
    intro d hd
    refine ⟨(x d:ℚ)/x 0, ?_⟩
    dsimp [T]
    rw [div_pow,cells d hd,← el]
    field_simp
  have dl : T.den ∣ l := by
    have hd := Rat.den_dvd ((x 0:ℤ)^3) (l:ℤ)
    rw [Rat.divInt_eq_div] at hd
    push_cast at hd
    exact_mod_cast hd
  have dvd := (full_divisor atT).trans dl
  refine ⟨⟨l,el.symm,dvd⟩,?_⟩
  have lb : 18*denominatorFactor ≤ l := Nat.le_of_dvd (by exact_mod_cast lp) dvd
  have last : (x 139)^3 = (x 0)^3 + l*139 := by
    have h := cells 139 (by decide)
    rw [←el] at h
    exact_mod_cast h
  have n : 123872745850824459574404560776^3 ≤ 139*(18*denominatorFactor) := by decide
  have x3 : 0 < (x 0)^3 := pow_pos hx 3
  apply lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
  omega

#print axioms denominator_dvd
#print axioms checks
#print axioms prime_range
#print axioms forced_product
#print axioms survives
#print axioms survivors_433
#print axioms residue_433
#print axioms local_point_433
#print axioms integer_height
#print axioms full_divisor

end OMA.SemiMagicCubes.CommonBaseDenominator
