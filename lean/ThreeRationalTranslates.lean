import AdditiveGrid
import WitnessSearch
import CubeProgressions

/-!
# Three rational translates and the official square

The elements of `starts H K` are cube **values**. Its extended cardinal counts
positive affine rational points on the simultaneous cube-difference curve.
-/

namespace OMA.SemiMagicCubes.ThreeRationalTranslates

open CubeProgressions

/-- Positive starting values whose translates by both offsets are rational cubes. -/
def starts (H K : ℚ) : Set ℚ :=
  {t | 0 < t ∧ CubeValue t ∧ CubeValue (t + H) ∧ CubeValue (t + K)}

private theorem offset_data {H K : ℚ} (hH : 0 < H) (hK : H < K)
    {I : Type*} {a : I → ℚ} (ha : ∀ i, a i ∈ starts H K) :
    Function.Injective (![0, H, K] : Fin 3 → ℚ) ∧
    ∀ i (j : Fin 3), 0 < a i + ![0, H, K] j ∧ CubeValue (a i + ![0, H, K] j) := by
  refine ⟨StrictMono.injective (Fin.strictMono_iff_lt_succ.mpr ?_), ?_⟩
  · intro j
    fin_cases j <;> assumption
  · intro i j
    obtain ⟨h, p, q, r⟩ := ha i
    fin_cases j
    · simpa using And.intro h p
    · exact ⟨by change 0 < a i + H; linarith, q⟩
    · exact ⟨by change 0 < a i + K; linarith, r⟩

/-- No disjointness hypothesis is needed on three rational rows. -/
theorem official_iff_three_starts :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ H K : ℚ, 0 < H ∧ H < K ∧
        ∃ a : Fin 3 → ℚ, Function.Injective a ∧ ∀ i, a i ∈ starts H K := by
  constructor
  · intro h
    obtain ⟨x, p, q, hp, hpq, hi, hc⟩ := semiMagic_iff_translated.mp h
    refine ⟨p, q, by exact_mod_cast hp, by exact_mod_cast hpq, fun i => x i, ?_, ?_⟩
    · intro i k he
      apply hi.left (0 : Fin 3)
      simpa [translatedGrid] using (Nat.cast_inj.mp he : x i = x k)
    · intro i
      obtain ⟨r, hr, er⟩ := hc i 0
      obtain ⟨s, _, es⟩ := hc i 1
      obtain ⟨t, _, et⟩ := hc i 2
      simp [translatedGrid] at er es et
      have hx : 0 < x i := er ▸ pow_pos hr _
      change (x i : ℚ) ∈ starts (p : ℚ) (q : ℚ)
      exact ⟨by exact_mod_cast hx, ⟨r, by exact_mod_cast er.symm⟩,
        ⟨s, by exact_mod_cast es.symm⟩, ⟨t, by exact_mod_cast et.symm⟩⟩
  · rintro ⟨H, K, hH, hK, a, ai, ha⟩
    obtain ⟨oi, data⟩ := offset_data hH hK ha
    choose r hr using fun i j => (data i j).2
    have inj := translated_cells_injective a ![0,H,K] ai oi
      (fun i j => (data i j).2) (fun i j => (data i j).1.ne')
    refine OMA.WitnessSearch.official_of_rat_grid r ?_ ?_ ?_
    · intro i j
      apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp
      simpa [hr] using (data i j).1
    · intro i k j l he
      change r i j ^ 3 = r k l ^ 3 at he
      rw [hr, hr] at he
      exact Prod.mk_inj.mp (@inj (i,j) (k,l) he)
    · intro i j
      simp only [hr]
      ring

private theorem three_le_encard_iff {s : Set ℚ} :
    3 ≤ s.encard ↔ ∃ a : Fin 3 → ℚ, Function.Injective a ∧ ∀ i, a i ∈ s := by
  constructor
  · intro h
    obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.mp ht
    refine ⟨![a,b,c], ?_, ?_⟩
    · intro i j he
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      apply hts
      fin_cases i <;> simp
  · rintro ⟨a, ai, ha⟩
    have h := ai.encard_range.trans (Set.encard_le_encard (Set.range_subset_iff.mpr ha))
    simpa using h

/-- The positive answer to the official problem is exactly a fiber with at least three starts. -/
theorem official_iff_three_le_encard :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ H K : ℚ, 0 < H ∧ H < K ∧ 3 ≤ (starts H K).encard := by
  simp only [official_iff_three_starts, three_le_encard_iff]

/-- A negative answer is exactly the uniform upper bound two, including infinite fibers. -/
theorem no_official_iff_uniform_two :
    (¬ (type_of% @MagicSquares.exists_semi_magic_square_cubes)) ↔
      ∀ H K : ℚ, 0 < H → H < K → (starts H K).encard ≤ 2 := by
  rw [official_iff_three_le_encard]
  have h (s : Set ℚ) : 3 ≤ s.encard ↔ 2 < s.encard :=
    ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)
  simp only [h, not_exists, not_and, not_lt]


/-- The projective equations on the chart W=1, with positive first root. -/
def positivePoints (H K : ℚ) : Set (ℚ × ℚ × ℚ) :=
  {p | 0 < p.1 ∧ p.2.1 ^ 3 - p.1 ^ 3 = H ∧ p.2.2 ^ 3 - p.1 ^ 3 = K}

/-- The first cube value distinguishes all rational points on the positive chart.
For positive offsets the remaining two roots are automatically positive. -/
theorem first_cube_bijOn (H K : ℚ) :
    Set.BijOn (fun p : ℚ × ℚ × ℚ => p.1 ^ 3) (positivePoints H K) (starts H K) := by
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩
    exact ⟨pow_pos hx _, ⟨x,rfl⟩, ⟨y,by dsimp at *; linarith⟩, ⟨z,by dsimp at *; linarith⟩⟩
  · rintro ⟨x,y,z⟩ ⟨_,hy,hz⟩ ⟨u,v,w⟩ ⟨_,hv,hw⟩ h
    change x ^ 3 = u ^ 3 at h
    change y ^ 3 - x ^ 3 = H at hy
    change z ^ 3 - x ^ 3 = K at hz
    change v ^ 3 - u ^ 3 = H at hv
    change w ^ 3 - u ^ 3 = K at hw
    exact Prod.ext (mono.injective h) (Prod.ext (mono.injective (by linarith))
      (mono.injective (by linarith)))
  · rintro t ⟨ht,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    refine ⟨⟨x,y,z⟩, ⟨?_, by dsimp; linarith, by dsimp; linarith⟩, hx⟩
    apply mono.lt_iff_lt.mp
    simpa [hx] using ht

private theorem scale_mem {t H K : ℚ} (ht : t ∈ starts H K) {d : ℚ} (hd : 0 < d) :
    d ^ 3 * t ∈ starts (d ^ 3 * H) (d ^ 3 * K) := by
  obtain ⟨h, ⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩⟩ := ht
  exact ⟨mul_pos (pow_pos hd _) h, ⟨d*x, by rw [mul_pow, hx]⟩,
    ⟨d*y, by rw [mul_pow, hy, mul_add]⟩, ⟨d*z, by rw [mul_pow, hz, mul_add]⟩⟩

/-- Multiplying both offsets by a positive rational cube preserves every start. -/
theorem cube_scale_encard (H K : ℚ) {d : ℚ} (hd : 0 < d) :
    (starts (d ^ 3 * H) (d ^ 3 * K)).encard = (starts H K).encard := by
  have le_scale (h k : ℚ) {e : ℚ} (he : 0 < e) :
      (starts h k).encard ≤ (starts (e^3*h) (e^3*k)).encard :=
    Set.encard_le_encard_of_injOn (fun _ ht => scale_mem ht he)
      (mul_right_injective₀ (pow_ne_zero 3 he.ne')).injOn
  refine le_antisymm ?_ (le_scale _ _ hd)
  have cancel (t : ℚ) : (d⁻¹)^3 * (d^3*t) = t := by field_simp
  exact (le_scale (d^3*H) (d^3*K) (inv_pos.mpr hd)).trans_eq
    (congrArg₂ (fun h k => (starts h k).encard) (cancel H) (cancel K))

private theorem num_abs_cast {s : ℚ} (hs : 0 < s) : (s.num.natAbs : ℚ) = s.num := by
  calc
    (s.num.natAbs : ℚ) = ((s.num.natAbs : ℤ) : ℚ) := by simp
    _ = (s.num : ℚ) := by rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr hs).le]

/-- Each ordered gap pair has a coprime integral shape and one positive rational scale. -/
theorem primitive_shape {H K : ℚ} (hH : 0 < H) (hK : H < K) :
    ∃ (m n : ℕ) (s : ℚ), 0 < m ∧ m < n ∧ m.Coprime n ∧ 0 < s ∧
      H = s * m ∧ K = s * n := by
  let r := H / K
  have kpos := hH.trans hK
  have hr : 0 < r := div_pos hH kpos
  have hden : 0 < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hm : r * r.den = r.num.natAbs := r.mul_den_eq_num.trans (num_abs_cast hr).symm
  have hsmall : r < 1 := (div_lt_one kpos).mpr hK
  have hmn : (r.num.natAbs : ℚ) < r.den := by
    rw [← hm]
    simpa using mul_lt_mul_of_pos_right hsmall hden
  refine ⟨r.num.natAbs, r.den, K / r.den, Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne',
    by exact_mod_cast hmn, r.reduced, div_pos kpos hden, ?_, div_mul_cancel₀ _ hden.ne' |>.symm⟩
  rw [← hm]
  dsimp [r]
  field_simp

/-- An integer twist representative with no nontrivial cube divisor. -/
def CubeFree (c : ℕ) : Prop := ∀ d : ℕ, 1 < d → ¬ d^3 ∣ c

private theorem remove_cube_factors (c : ℕ) (hc : 0 < c) :
    ∃ d f : ℕ, 0 < d ∧ 0 < f ∧ CubeFree f ∧ c = d^3 * f := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hfree : CubeFree c
    · exact ⟨1, c, by decide, hc, hfree, by simp⟩
    change ¬ ∀ e : ℕ, 1 < e → ¬ e^3 ∣ c at hfree
    push Not at hfree
    obtain ⟨e, he, k, hk⟩ := hfree
    have hkpos : 0 < k := by
      by_contra! h
      have := Nat.eq_zero_of_le_zero h
      simp [hk, this] at hc
    have hpow : 1 < e^3 := one_lt_pow₀ he (by decide)
    have hlt : k < c := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right hpow hkpos
    obtain ⟨d,f,hd,hf,hfree,heq⟩ := ih k hlt hkpos
    exact ⟨e*d, f, Nat.mul_pos (by omega) hd, hf, hfree, by rw [hk, heq]; ring⟩

/-- Each rational fiber has the same count as a coprime shape multiplied by a positive
cube-free integer twist. The factor clearing its denominator is a cube. -/
theorem integer_twist_encard {H K : ℚ} (hH : 0 < H) (hK : H < K) :
    ∃ m n c : ℕ, 0 < m ∧ m < n ∧ m.Coprime n ∧ 0 < c ∧ CubeFree c ∧
      (starts H K).encard = (starts ((c : ℚ) * m) ((c : ℚ) * n)).encard := by
  obtain ⟨m,n,s,hm,hlt,hcop,hs,rfl,rfl⟩ := primitive_shape hH hK
  let c := s.num.natAbs * s.den ^ 2
  have hnum := Int.natAbs_pos.mpr (Rat.num_pos.mpr hs).ne'
  have hc : 0 < c := Nat.mul_pos hnum (pow_pos s.den_pos _)
  have he : (s.den : ℚ)^3 * s = c := by
    change _ = ((s.num.natAbs * s.den ^ 2 : ℕ) : ℚ)
    push_cast
    rw [num_abs_cast hs, ← s.mul_den_eq_num]
    ring
  obtain ⟨d,f,hd,hf,hfree,heq⟩ := remove_cube_factors c hc
  refine ⟨m,n,f,hm,hlt,hcop,hf,hfree,?_⟩
  have hden : 0 < (s.den : ℚ) := by exact_mod_cast s.den_pos
  calc
    (starts (s*m) (s*n)).encard = (starts ((c : ℚ)*m) ((c : ℚ)*n)).encard := by
      simpa [← mul_assoc, he] using (cube_scale_encard (s*m) (s*n) hden).symm
    _ = (starts ((f : ℚ)*m) ((f : ℚ)*n)).encard := by
      simpa only [heq, Nat.cast_mul, Nat.cast_pow, mul_assoc] using
        cube_scale_encard ((f : ℚ)*m) ((f : ℚ)*n) (show 0 < (d : ℚ) by exact_mod_cast hd)

/-- Exact reduction to the positive cube-free integer twists of coprime shapes. -/
theorem no_official_iff_integer_twists :
    (¬ (type_of% @MagicSquares.exists_semi_magic_square_cubes)) ↔
      ∀ m n c : ℕ, 0 < m → m < n → m.Coprime n → 0 < c → CubeFree c →
        (starts ((c : ℚ) * m) ((c : ℚ) * n)).encard ≤ 2 := by
  rw [no_official_iff_uniform_two]
  constructor
  · intro hu m n c hm hmn _ hc _
    exact hu _ _ (by positivity) (mul_lt_mul_of_pos_left (by exact_mod_cast hmn) (by positivity))
  · intro hu H K hH hK
    obtain ⟨m,n,c,hm,hmn,hcop,hc,hfree,e⟩ := integer_twist_encard hH hK
    exact e.trans_le (hu m n c hm hmn hcop hc hfree)


/-- The uniform two-point bound may also be read on the positive affine curve itself. -/
theorem no_official_iff_positive_points :
    (¬ (type_of% @MagicSquares.exists_semi_magic_square_cubes)) ↔
      ∀ H K : ℚ, 0 < H → H < K → (positivePoints H K).encard ≤ 2 := by
  have count (H K : ℚ) : (positivePoints H K).encard = (starts H K).encard :=
    Set.encard_congr (Equiv.ofBijective _ (first_cube_bijOn H K).bijective)
  simpa only [count] using no_official_iff_uniform_two

/-- A positive gap that is itself a rational cube cannot occur between positive rational cubes. -/
theorem starts_empty_of_cube_gap {H K : ℚ} (hH : 0 < H) (h : CubeValue H) :
    starts H K = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨ht, ⟨x,hx⟩, ⟨y,hy⟩, _⟩
  obtain ⟨d,hd⟩ := h
  have nz {s u : ℚ} (e : s^3 = u) (hp : 0 < u) : s ≠ 0 := by
    rintro rfl
    simp at e
    linarith
  exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree x d y
    (nz hx ht) (nz hd hH) (nz hy (add_pos ht hH)) (by linarith)

/-- A coprime shape can have empty untwisted fiber and nonempty twisted fiber. -/
theorem twist_changes_points : starts 1 9 = ∅ ∧ (1 : ℚ) ∈ starts 7 63 := by
  refine ⟨starts_empty_of_cube_gap (by norm_num) ⟨1,by norm_num⟩, ?_⟩
  exact ⟨by norm_num, ⟨1,by norm_num⟩, ⟨2,by norm_num⟩, ⟨4,by norm_num⟩⟩

/-- The published six cubes supply two distinct positive affine points on one fiber. -/
theorem two_starts_attained : 2 ≤ (starts 4118877 235655784).encard := by
  apply (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr
  apply Set.one_lt_encard_iff.mpr
  refine ⟨72^3, 115^3, ?_, ?_, by norm_num⟩
  · exact ⟨by norm_num, ⟨72,rfl⟩, ⟨165,by norm_num⟩, ⟨618,by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨115,rfl⟩, ⟨178,by norm_num⟩, ⟨619,by norm_num⟩⟩

/-- An arithmetic-progression defect on one axis can cancel a defect on the other
only when all three chosen row indices and all three chosen column indices coincide. -/
theorem mixed_defect_eq_zero_iff {I J : Type*} (a : I → ℚ) (b : J → ℚ)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (positive : ∀ i j, 0 < a i + b j) (cubes : ∀ i j, CubeValue (a i + b j))
    (i k m : I) (j l n : J) :
    a i + a k - 2*a m + (b j + b l - 2*b n) = 0 ↔
      (i,j) = (m,n) ∧ (k,l) = (m,n) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := cubes i j
    obtain ⟨y,hy⟩ := cubes m n
    obtain ⟨z,hz⟩ := cubes k l
    have e : x^3 + z^3 = 2*y^3 := by linarith
    have inj := translated_cells_injective a b ai bi cubes (fun u v => (positive u v).ne')
    rcases rational_cube_progression.mp e with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · exact ⟨inj (hx.symm.trans hy), inj (hz.symm.trans hy)⟩
    · simp at hy
      linarith [positive m n]
  · rintro ⟨h₁,h₂⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp h₁
    obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp h₂
    ring

/-- In particular, three starts constrain even mixed triples using all three rows and columns. -/
theorem starts_mixed_defect {H K : ℚ} (hH : 0 < H) (hK : H < K) {I : Type*}
    (a : I → ℚ) (ai : Function.Injective a) (ha : ∀ i, a i ∈ starts H K)
    (i k m : I) (j l n : Fin 3) :
    a i + a k - 2*a m + (![0,H,K] j + ![0,H,K] l - 2*![0,H,K] n) = 0 ↔
      (i,j) = (m,n) ∧ (k,l) = (m,n) := by
  obtain ⟨oi, data⟩ := offset_data hH hK ha
  exact mixed_defect_eq_zero_iff a _ ai oi (fun u v => (data u v).1)
    (fun u v => (data u v).2) i k m j l n

/-- FLT for exponent three also excludes cross-axis sums, including triples of distinct starts.
Here the absolute translation matters, since the coefficients sum to one. -/
theorem sum_of_starts_ne_offset {H K : ℚ} (hH : 0 < H) (hK : H < K) {I : Type*}
    (a : I → ℚ) (ha : ∀ i, a i ∈ starts H K) (i k m : I) (j l n : Fin 3) :
    a i + a k - a m ≠ ![0,H,K] n - ![0,H,K] j - ![0,H,K] l := by
  obtain ⟨_, data⟩ := offset_data hH hK ha
  have roots (u : I) (v : Fin 3) : ∃ r : ℚ, r ≠ 0 ∧ r^3 = a u + ![0,H,K] v := by
    obtain ⟨pos, r, hr⟩ := data u v
    exact ⟨r, fun e => pos.ne' (by simpa [e] using hr.symm), hr⟩
  obtain ⟨x,hx,ex⟩ := roots i j
  obtain ⟨y,hy,ey⟩ := roots k l
  obtain ⟨z,hz,ez⟩ := roots m n
  intro h
  exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree x y z hx hy hz (by linarith)

#print axioms sum_of_starts_ne_offset
#print axioms official_iff_three_starts
#print axioms official_iff_three_le_encard
#print axioms no_official_iff_uniform_two
#print axioms first_cube_bijOn
#print axioms cube_scale_encard
#print axioms primitive_shape
#print axioms integer_twist_encard
#print axioms no_official_iff_integer_twists
#print axioms no_official_iff_positive_points
#print axioms starts_empty_of_cube_gap
#print axioms twist_changes_points
#print axioms two_starts_attained
#print axioms mixed_defect_eq_zero_iff
#print axioms starts_mixed_defect

end OMA.SemiMagicCubes.ThreeRationalTranslates
