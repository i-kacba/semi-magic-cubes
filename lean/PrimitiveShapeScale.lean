import PrimitiveShapeBase
import CommonBaseDenominator
import ThreeRationalTranslates

/-! Allowed scales of a fixed primitive shape and normalized positive base. -/

namespace OMA.SemiMagicCubes.PrimitiveShapeScale

open CommonBaseDenominator FourRectangles PrimitiveShapeBase

private theorem canonical_cube {D : List ℕ} {T : ℚ} (h0 : 0 ∈ D)
    (hD : D.toFinset.gcd id = 1) (h : AtBase D T) {d : ℕ} (hd : d ∈ D) :
    ∃ k : ℕ, (k:ℚ)^3 = T.den*(T+d) := by
  obtain ⟨k,hk⟩ := primitive_cells h0 hD h d hd
  refine ⟨k,?_⟩
  have num : (T.num.natAbs : ℚ) = (T.num : ℚ) := by
    calc
      _ = ((T.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = _ := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr h.1).le)
  have he : (k:ℚ)^3 = T.num.natAbs + (T.den:ℚ)*d := by exact_mod_cast hk.symm
  rw [he,num,← T.mul_den_eq_num]
  ring

/-- At one normalized base T, all admissible positive rational scales form exactly
the cube class of the reduced denominator of T. -/
theorem rational_scale_iff {D : List ℕ} {T S : ℚ} (h0 : 0 ∈ D)
    (hD : D.toFinset.gcd id = 1) (ht : 0 < T) (hs : 0 < S) :
    (∀ d ∈ D, Cube (S*(T+d))) ↔ AtBase D T ∧ Cube (S/T.den) := by
  constructor
  · intro cells
    obtain ⟨a,ha⟩ := cells 0 h0
    simp only [Nat.cast_zero, add_zero] at ha
    have h : AtBase D T := by
      refine ⟨ht,?_⟩
      intro d hd
      obtain ⟨b,hb⟩ := cells d hd
      refine ⟨b/a,?_⟩
      rw [div_pow,hb,ha]
      field_simp
    obtain ⟨k,hk⟩ := canonical_cube h0 hD h h0
    simp only [Nat.cast_zero, add_zero] at hk
    refine ⟨h,a/k,?_⟩
    rw [div_pow,ha,hk]
    field_simp
  · rintro ⟨h,q,hq⟩ d hd
    obtain ⟨k,hk⟩ := canonical_cube h0 hD h hd
    refine ⟨q*k,?_⟩
    rw [mul_pow,hq,hk]
    field_simp

/-- At a positive integral scale, an integer-root realization is possible
precisely when the scale is the canonical denominator times an integer cube. -/
theorem integer_scale_iff {D : List ℕ} {T : ℚ} {s : ℕ} (h0 : 0 ∈ D)
    (hD : D.toFinset.gcd id = 1) (ht : 0 < T) (hs : 0 < s) :
    (∀ d ∈ D, ∃ y : ℕ, (y:ℚ)^3 = s*(T+d)) ↔
      AtBase D T ∧ ∃ c : ℕ, s = T.den*c^3 := by
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  constructor
  · intro cells
    obtain ⟨h,q,hq⟩ := (rational_scale_iff h0 hD ht hs').mp (fun d hd => by
      obtain ⟨k,hk⟩ := cells d hd
      exact ⟨k,hk⟩)
    obtain ⟨a,ha⟩ := cells 0 h0
    simp only [Nat.cast_zero, add_zero] at ha
    have Tform : (a:ℚ)^3 / s = T := (div_eq_iff hs'.ne').mpr (by rw [ha,mul_comm])
    have hd := Rat.den_dvd ((a:ℤ)^3) (s:ℤ)
    rw [Rat.divInt_eq_div] at hd
    push_cast at hd
    rw [Tform] at hd
    obtain ⟨m,hm⟩ : T.den ∣ s := by exact_mod_cast hd
    have mQ : (m:ℚ) = q^3 := by rw [hq,hm]; push_cast; field_simp
    obtain ⟨z,hz⟩ := OMA.WitnessSearch.int_cube_of_rat_cube (M := (m:ℤ)) (by simpa using mQ)
    have hmn : m = z.natAbs^3 := by simpa using congrArg Int.natAbs hz
    exact ⟨h,z.natAbs,hm.trans (by rw [hmn])⟩
  · rintro ⟨h,c,hc⟩ d hd
    obtain ⟨k,hk⟩ := canonical_cube h0 hD h hd
    refine ⟨c*k,?_⟩
    rw [hc]
    push_cast
    rw [mul_pow,hk]
    ring

#print axioms rational_scale_iff
#print axioms integer_scale_iff

/-- At cube-free integer scale s, every rational cell root has the same reduced
denominator W, determined by T.den = s*W³. -/
theorem cubefree_root_den {D : List ℕ} {T y : ℚ} {s d : ℕ} (h0 : 0 ∈ D)
    (hD : D.toFinset.gcd id = 1) (ht : 0 < T) (hs : 0 < s)
    (free : ThreeRationalTranslates.CubeFree s)
    (cells : ∀ i ∈ D, Cube ((s:ℚ)*(T+i))) (hy : y^3 = s*(T+d)) :
    T.den = s*y.den^3 := by
  have sp : (0:ℚ) < s := by exact_mod_cast hs
  obtain ⟨_,q,hq⟩ := (rational_scale_iff h0 hD ht sp).mp cells
  let u := q⁻¹
  have eu : u^3 = (T.den:ℚ)/s := by simp [u,inv_pow,hq]
  have up : 0 < u := by
    have hu : 0 < u^3 := eu ▸ div_pos (by exact_mod_cast T.pos) sp
    exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using hu)
  have dvd := Rat.den_dvd (T.den:ℤ) (s:ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  rw [← eu,Rat.den_pow] at dvd
  have dv : u.den^3 ∣ s := by exact_mod_cast dvd
  have ud : u.den = 1 := by
    have hn := u.pos
    by_contra h
    exact free u.den (by omega) dv
  let w := u.num.toNat
  have wu : (w:ℚ) = u := by
    calc
      _ = ((u.num.toNat:ℤ):ℚ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.toNat_of_nonneg (Rat.num_pos.mpr up).le, Rat.coe_int_num_of_den_eq_one ud]
  have wp : 0 < w := by exact_mod_cast (wu.symm ▸ up : (0:ℚ) < w)
  have hb : T.den = s*w^3 := by
    have e := (eq_div_iff sp.ne').mp eu
    rw [←wu,mul_comm] at e
    exact_mod_cast e.symm
  have denom : w^3 ∣ T.den := hb ▸ dvd_mul_left _ _
  let f := T.num.natAbs + T.den*d
  have fB : f.Coprime T.den := by
    rw [show f = T.num.natAbs + T.den*d from rfl, Nat.coprime_add_mul_left_left]
    exact T.reduced
  have cop := fB.coprime_dvd_right denom
  have num : (T.num.natAbs : ℚ) = T*T.den := by
    rw [Rat.mul_den_eq_num]
    calc
      _ = ((T.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = _ := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le)
  have eq : y^3 = (f:ℚ)/(w:ℚ)^3 := by
    apply (eq_div_iff (pow_ne_zero 3 (by exact_mod_cast wp.ne'))).mpr
    dsimp [f]
    push_cast
    rw [num,hy,hb]
    push_cast
    ring
  have reduced := Rat.den_div_eq_of_coprime (a := (f:ℤ)) (b := ((w^3:ℕ):ℤ))
    (by positivity) (by simpa only [Int.natAbs_natCast] using cop)
  push_cast at reduced
  rw [←eq,Rat.den_pow] at reduced
  have wd : y.den^3 = w^3 := by exact_mod_cast reduced
  rwa [(Nat.pow_left_inj (by decide : 3 ≠ 0)).mp wd]

private theorem free1729 : ThreeRationalTranslates.CubeFree 1729 := by
  intro n hn h
  have e := Nat.le_of_dvd (by decide : 0 < 1729) h
  have lt : n < 13 := by
    by_contra! hge
    have big := Nat.pow_le_pow_left hge 3
    omega
  interval_cases n <;> omega

/-- At the specific scale 1729, the first finite residue surviving at 433
for unrestricted scales forces 433 into every cell-root denominator. -/
theorem control_433 {T y : ℚ} {d : ℕ} (ht : 0 < T)
    (cells : ∀ i ∈ offsets, Cube (1729*(T+i))) (hy : y^3 = 1729*(T+d)) :
    433 ∣ y.den := by
  have hb := cubefree_root_den (s := 1729) (by decide : 0 ∈ offsets)
    (by decide +kernel) ht (by decide) free1729 cells hy
  obtain ⟨h,_⟩ := (rational_scale_iff (by decide : 0 ∈ offsets)
    (by decide +kernel) ht (by norm_num : (0:ℚ) < 1729)).mp cells
  by_contra unit
  let _ : Fact (Nat.Prime 433) := ⟨by norm_num⟩
  have hw : (y.den:ZMod 433) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  have hB : ¬ 433 ∣ T.den := by
    rw [hb]
    exact fun hv => ((show Nat.Prime 433 by norm_num).dvd_mul.mp hv).elim
      (by decide : ¬ 433 ∣ 1729) (fun hp => unit ((show Nat.Prime 433 by norm_num).dvd_of_dvd_pow hp))
  have eq := residue_433 h hB
  obtain ⟨k,hk⟩ := control_cells h 0 (by decide)
  simp at hk
  have kn : (k : ZMod 433)^3 = (T.num:ZMod 433) := by
    have ek : (k:ℤ)^3 = T.num := by
      rw [← Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le]
      exact_mod_cast hk.symm
    exact_mod_cast congrArg (fun i : ℤ => (i:ZMod 433)) ek
  have test : ∀ z : ZMod 433, z^3 ≠ 423*1729 := by decide +kernel
  apply test ((k:ZMod 433)/(y.den:ZMod 433))
  rw [div_pow,kn,eq,hb]
  push_cast
  field_simp [hw]

#print axioms cubefree_root_den
#print axioms control_433

/-- Every reduced cell-root denominator at scale 1729 contains the 36 forced
split primes below 433 other than 7, 13 and 19, together with 2, 3 and 433. -/
theorem control_root_divisor {T y : ℚ} {d : ℕ} (ht : 0 < T)
    (cells : ∀ i ∈ offsets, Cube (1729*(T+i))) (hy : y^3 = 1729*(T+d)) :
    6*433*(denominatorFactor/1729) ∣ y.den := by
  let ps := [2,3,433] ++ primes.filter (fun p => !(1729%p == 0))
  have chk : ps.all (fun p => decide (p.Prime ∧
      (p=433 ∨ (p ∣ 18*denominatorFactor ∧ ¬ p ∣ 1729)))) = true := by decide +kernel
  have prod : (∏ p ∈ ps.toFinset, p) = 6*433*(denominatorFactor/1729) := by
    rw [List.prod_toFinset _ (by decide : ps.Nodup), List.map_id']
    decide +kernel
  have hb := cubefree_root_den (s := 1729) (by decide : 0 ∈ offsets)
    (by decide +kernel) ht (by decide) free1729 cells hy
  have h := ((rational_scale_iff (by decide : 0 ∈ offsets) (by decide +kernel)
    ht (by norm_num : (0:ℚ) < 1729)).mp cells).1
  rw [← prod]
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (of_decide_eq_true (List.all_eq_true.mp chk p (List.mem_toFinset.mp hp))).1.prime
  · intro p hp
    obtain ⟨prime,eq|⟨divisor,other⟩⟩ := of_decide_eq_true
      (List.all_eq_true.mp chk p (List.mem_toFinset.mp hp))
    · subst p
      exact control_433 ht cells hy
    · have dd := divisor.trans (full_divisor h)
      rw [hb] at dd
      exact prime.dvd_of_dvd_pow ((prime.dvd_mul.mp dd).resolve_left other)

#print axioms control_root_divisor

end OMA.SemiMagicCubes.PrimitiveShapeScale
