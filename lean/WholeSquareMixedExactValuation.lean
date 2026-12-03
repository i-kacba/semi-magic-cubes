import WholeSquareMixedDivisors

/-! Exact inert valuations and the resulting divisors of the nine mixed differences. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedExactValuation

open ResearchClaims WholeSquareLocalGapContent WholeSquareMixedDivisors
open MixedGapObstruction (quad norm_identity)

private theorem nonzero_of_not_dvd {p z : ℤ} (h : ¬ p ∣ z) : z ≠ 0 :=
  fun hz => h (hz ▸ dvd_zero p)

private theorem quad_unit {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2)
    {x y : ℤ} (hu : ¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y) :
    ¬ (p : ℤ) ∣ quad x y := by
  intro hd
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (quad x y) p).mpr hd
  unfold quad at e
  push_cast at e
  obtain ⟨hx, hy⟩ := EdgeGluing.inert_quadratic_residue hi e
  exact hu.elim
    (fun h => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx))
    (fun h => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy))

private theorem root_gap_dvd {p : ℕ} [hp : Fact p.Prime] (hi : p % 3 = 2)
    {x y : ℤ} (hu : ¬ (p : ℤ) ∣ x) (h : (p : ℤ) ∣ y^3-x^3) :
    (p : ℤ) ∣ y-x := by
  have eq : y^3-x^3 = (y-x)*quad x y := by unfold quad; ring
  rw [eq] at h
  exact ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h).resolve_right
    (quad_unit hi (Or.inl hu))

private theorem not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ (p : ℤ) ∣ (q : ℤ) := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast h))

/-- The diagonal corner units suffice for the norm factors. The extra term
comes from the sum of the off-diagonal corners. -/
theorem valuation_inert {p : ℕ} [hp : Fact p.Prime] (hi : p % 3 = 2)
    {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b) (hc : x.a < x.c)
    (h : x.additive) (ua : ¬ (p : ℤ) ∣ x.a) (ud : ¬ (p : ℤ) ∣ x.d) :
    padicValInt p x.mixed =
      padicValInt p x.horizontal + padicValInt p x.vertical + padicValInt p (x.b+x.c) := by
  have m : x.mixed ≠ 0 := (mixed_difference_pos _ _ _ _ ha hb hc h).ne'
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have H : x.horizontal ≠ 0 := (sub_pos.mpr (cube hb)).ne'
  have V : x.vertical ≠ 0 := (sub_pos.mpr (cube hc)).ne'
  have s : x.b+x.c ≠ 0 := by omega
  have n₁ := quad_unit hi (Or.inl ua) (y := x.b)
  have n₂ := quad_unit hi (Or.inl ua) (y := x.c)
  have n₃ := quad_unit hi (Or.inr ud) (x := x.b+x.c-x.a)
  have z₁ := nonzero_of_not_dvd n₁
  have z₂ := nonzero_of_not_dvd n₂
  have z₃ := nonzero_of_not_dvd n₃
  have n3 : ¬ (p : ℤ) ∣ (3 : ℤ) := not_dvd_prime (q := 3) hp.out (by decide) (by intro eq; subst p; contradiction)
  have e := congrArg (padicValInt p) (norm_identity h)
  change padicValInt p (x.mixed*(quad x.a x.b*quad x.a x.c*quad (x.b+x.c-x.a) x.d)) =
    padicValInt p (x.horizontal*x.vertical*(3*(x.b+x.c))) at e
  rw [padicValInt.mul (p := p) m (mul_ne_zero (mul_ne_zero z₁ z₂) z₃),
    padicValInt.mul (p := p) (mul_ne_zero z₁ z₂) z₃, padicValInt.mul (p := p) z₁ z₂,
    padicValInt.mul (p := p) (mul_ne_zero H V) (mul_ne_zero (by decide) s),
    padicValInt.mul (p := p) H V, padicValInt.mul (p := p) (by decide : (3 : ℤ) ≠ 0) s,
    padicValInt.eq_zero_of_not_dvd (p := p) n₁, padicValInt.eq_zero_of_not_dvd (p := p) n₂,
    padicValInt.eq_zero_of_not_dvd (p := p) n₃, padicValInt.eq_zero_of_not_dvd (p := p) n3] at e
  simpa using e

/-- At odd common inert primes the extra sum is a unit. -/
theorem valuation_odd {p : ℕ} [hp : Fact p.Prime] (hi : p % 3 = 2) (hodd : p ≠ 2)
    {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b) (hc : x.a < x.c)
    (h : x.additive) (ua : ¬ (p : ℤ) ∣ x.a) (ud : ¬ (p : ℤ) ∣ x.d)
    (H : (p : ℤ) ∣ x.horizontal) (V : (p : ℤ) ∣ x.vertical) :
    padicValInt p x.mixed = padicValInt p x.horizontal + padicValInt p x.vertical := by
  have nd : ¬ (p : ℤ) ∣ x.b+x.c := by
    intro ds
    have dh := root_gap_dvd hi ua H
    have dv := root_gap_dvd hi ua V
    have dt : (p : ℤ) ∣ 2*x.a := by
      rw [show 2*x.a = x.b+x.c-((x.b-x.a)+(x.c-x.a)) by ring]
      exact dvd_sub ds (dvd_add dh dv)
    exact ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd dt).elim
      (not_dvd_prime (q := 2) hp.out (by decide) hodd) ua
  rw [valuation_inert hi ha hb hc h ua ud, padicValInt.eq_zero_of_not_dvd (p := p) nd, add_zero]

private theorem valuation_cube_sum {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2)
    {x y : ℤ} (hu : ¬ (p : ℤ) ∣ x) (hs : x+y ≠ 0) :
    padicValInt p (x^3+y^3) = padicValInt p (x+y) := by
  have n := quad_unit hi (Or.inl hu) (y := -y)
  have e : x^3+y^3 = (x+y)*quad x (-y) := by unfold quad; ring
  rw [e, padicValInt.mul (p := p) hs (nonzero_of_not_dvd n),
    padicValInt.eq_zero_of_not_dvd (p := p) n, add_zero]

/-- At the common prime two, the two diagonal sums have identical valuations. -/
theorem valuation_two {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b) (hc : x.a < x.c)
    (h : x.additive) (ua : ¬ (2 : ℤ) ∣ x.a) (ud : ¬ (2 : ℤ) ∣ x.d)
    (H : (2 : ℤ) ∣ x.horizontal) (V : (2 : ℤ) ∣ x.vertical) :
    padicValInt 2 x.mixed =
      padicValInt 2 x.horizontal + padicValInt 2 x.vertical + padicValInt 2 (x.a+x.d) ∧
    padicValInt 2 (x.a+x.d) = padicValInt 2 (x.b+x.c) ∧
    1 ≤ padicValInt 2 (x.a+x.d) := by
  have dh := root_gap_dvd (p := 2) (by decide) ua H
  have dv := root_gap_dvd (p := 2) (by decide) ua V
  have ub : ¬ (2 : ℤ) ∣ x.b := by
    intro db
    apply ua
    simpa only [sub_sub_cancel] using dvd_sub db dh
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have hh : x.a^3+x.d^3=x.b^3+x.c^3 := h
  have hd : x.a < x.d := cube.lt_iff_lt.mp (by linarith only [hh,cube hb,cube hc])
  have ad : x.a+x.d ≠ 0 := by omega
  have bc : x.b+x.c ≠ 0 := by omega
  have eq : padicValInt 2 (x.a+x.d) = padicValInt 2 (x.b+x.c) := by
    rw [← valuation_cube_sum (p := 2) (by decide) ua ad, hh,
      valuation_cube_sum (p := 2) (by decide) ub bc]
  have even : (2 : ℤ) ∣ x.b+x.c := by omega
  have pos := ((padicValInt_dvd_iff (p := 2) 1 _).mp (by norm_num; exact even)).resolve_left bc
  exact ⟨eq.symm ▸ valuation_inert (p := 2) (by decide) ha hb hc h ua ud, eq, eq.symm ▸ pos⟩

private theorem scale (x : Corners) :
    x.content*x.reduced.a=x.a ∧ x.content*x.reduced.b=x.b ∧
    x.content*x.reduced.c=x.c ∧ x.content*x.reduced.d=x.d := by
  have ab : x.content ∣ (Int.gcd x.a x.b : ℤ) := Int.gcd_dvd_left _ _
  have cd : x.content ∣ (Int.gcd x.c x.d : ℤ) := Int.gcd_dvd_right _ _
  have cancel {z : ℤ} (h : x.content ∣ z) : x.content*(z/x.content)=z := by
    rw [mul_comm, Int.ediv_mul_cancel h]
  exact ⟨cancel (ab.trans (Int.gcd_dvd_left _ _)), cancel (ab.trans (Int.gcd_dvd_right _ _)),
    cancel (cd.trans (Int.gcd_dvd_left _ _)), cancel (cd.trans (Int.gcd_dvd_right _ _))⟩

private theorem reduced_ordered {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b)
    (hc : x.a < x.c) (h : x.additive) :
    0 < x.reduced.a ∧ x.reduced.a < x.reduced.b ∧ x.reduced.a < x.reduced.c ∧ x.reduced.additive := by
  obtain ⟨sa, sb, sc, sd⟩ := scale x
  have r := Corners.content_pos ha
  refine ⟨pos_of_mul_pos_right (sa ▸ ha) r.le, ?_, ?_, ?_⟩
  · exact lt_of_mul_lt_mul_left (by rw [sa,sb]; exact hb) r.le
  · exact lt_of_mul_lt_mul_left (by rw [sa,sc]; exact hc) r.le
  · unfold Corners.additive at h ⊢
    apply mul_left_cancel₀ (pow_ne_zero 3 r.ne')
    rw [mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow,←mul_pow,sa,sb,sc,sd]
    exact h

private theorem reduced_units {x : Corners} (ha : 0 < x.a) (h : x.reduced.additive)
    {p : ℕ} (hp : p.Prime) (H : (p : ℤ) ∣ x.reduced.horizontal)
    (V : (p : ℤ) ∣ x.reduced.vertical) :
    ¬ (p : ℤ) ∣ x.reduced.a ∧ ¬ (p : ℤ) ∣ x.reduced.b ∧
    ¬ (p : ℤ) ∣ x.reduced.c ∧ ¬ (p : ℤ) ∣ x.reduced.d := by
  let y := x.reduced
  have d : (p : ℤ) ∣ y.d^3-y.a^3 := by
    have e : y.d^3-y.a^3=y.horizontal+y.vertical := by
      unfold Corners.horizontal Corners.vertical
      have hh : y.a^3+y.d^3=y.b^3+y.c^3 := h
      linarith only [hh]
    rw [e]
    exact dvd_add H V
  have prime := Nat.prime_iff_prime_int.mp hp
  have fromBase {z : ℤ} (a : (p : ℤ) ∣ y.a) (g : (p : ℤ) ∣ z^3-y.a^3) :
      (p : ℤ) ∣ z := prime.dvd_of_dvd_pow
    (show (p : ℤ) ∣ z^3 by simpa using dvd_add g (dvd_pow a (by decide : 3 ≠ 0)))
  have ua : ¬ (p : ℤ) ∣ y.a := by
    intro a
    obtain ⟨sa, sb, sc, sd⟩ := scale x
    have lift {z w : ℤ} (e : x.content*w=z) (dvd : (p : ℤ) ∣ w) :
        x.content*p ∣ z := e ▸ mul_dvd_mul_left x.content dvd
    have hd : x.content*p ∣ x.content := Int.dvd_coe_gcd
      (Int.dvd_coe_gcd (lift sa a) (lift sb (fromBase a H)))
      (Int.dvd_coe_gcd (lift sc (fromBase a V)) (lift sd (fromBase a d)))
    have r := Corners.content_pos ha
    have pp : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
    nlinarith only [Int.le_of_dvd r hd, mul_pos r (sub_pos.mpr pp)]
  have fromCorner {z : ℤ} (g : (p : ℤ) ∣ z^3-y.a^3) : ¬ (p : ℤ) ∣ z :=
    fun dz => ua (prime.dvd_of_dvd_pow
      (show (p : ℤ) ∣ y.a^3 by simpa using dvd_sub (dvd_pow dz (by decide : 3 ≠ 0)) g))
  exact ⟨ua, fromCorner H, fromCorner V, fromCorner d⟩

private theorem common_inert {x : Corners} {p : ℕ} (h : p ∈ x.inertPrimes) :
    p.Prime ∧ p % 3 = 2 ∧ (p : ℤ) ∣ x.horizontal ∧ (p : ℤ) ∣ x.vertical := by
  obtain ⟨mem, inert⟩ := Finset.mem_filter.mp h
  have d : (p : ℤ) ∣ (x.gapGcd : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors mem
  exact ⟨Nat.prime_of_mem_primeFactors mem, inert,
    d.trans (Int.gcd_dvd_left _ _), d.trans (Int.gcd_dvd_right _ _)⟩

/-- At every common inert prime, reduction removes the need to assume corner units. -/
theorem reduced_valuation {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b)
    (hc : x.a < x.c) (h : x.additive) {p : ℕ} (mem : p ∈ x.reduced.inertPrimes) :
    padicValInt p x.reduced.mixed =
      padicValInt p x.reduced.horizontal + padicValInt p x.reduced.vertical +
        (if p = 2 then padicValInt 2 (x.reduced.a+x.reduced.d) else 0) := by
  obtain ⟨ya, yb, yc, hy⟩ := reduced_ordered ha hb hc h
  obtain ⟨hp, hi, H, V⟩ := common_inert mem
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ua, _, _, ud⟩ := reduced_units ha hy hp H V
  by_cases hp2 : p = 2
  · subst p
    rw [if_pos rfl]
    exact (valuation_two ya yb yc hy ua ud H V).1
  · rw [if_neg hp2, add_zero]
    exact valuation_odd hi hp2 ya yb yc hy ua ud H V

private theorem two_mem_of_gaps {x : Corners} (hz : x.horizontal ≠ 0)
    (H : (2 : ℤ) ∣ x.horizontal) (V : (2 : ℤ) ∣ x.vertical) : 2 ∈ x.inertPrimes := by
  have nz := (Int.gcd_pos_of_ne_zero_left x.vertical hz).ne'
  have dv : (2 : ℕ) ∣ x.gapGcd := by
    exact_mod_cast (Int.dvd_coe_gcd H V)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dv, nz⟩, by decide⟩

/-- The exact correction at two, on the normalized rectangle. -/
def twoCorrection (x : Corners) : ℤ :=
  if 2 ∈ x.inertPrimes then (2 : ℤ)^padicValInt 2 (x.a+x.d) else 1

/-- The inert product with its exact extra factor at the common prime two. -/
theorem corrected_product_dvd {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b)
    (hc : x.a < x.c) (h : x.additive) :
    twoCorrection x.reduced * x.reduced.inertProduct ∣ x.reduced.mixed := by
  let y := x.reduced
  let e (p : ℕ) := padicValInt p y.horizontal + padicValInt p y.vertical
  let k := padicValInt 2 (y.a+y.d)
  let f (p : ℕ) := (p : ℤ)^(e p + if p = 2 then k else 0)
  have factored : (∏ p ∈ y.inertPrimes, f p) = twoCorrection y * y.inertProduct := by
    simp only [f, pow_add, Finset.prod_mul_distrib]
    change y.inertProduct * (∏ p ∈ y.inertPrimes, (p : ℤ)^(if p = 2 then k else 0)) = _
    rw [mul_comm y.inertProduct]
    congr 1
    by_cases mem : 2 ∈ y.inertPrimes
    · rw [Finset.prod_eq_single_of_mem 2 mem (fun p _ hn => by simp [hn]), twoCorrection, if_pos mem]
      simp [k]
    · rw [twoCorrection, if_neg mem]
      apply Finset.prod_eq_one
      intro p hp
      have hn : p ≠ 2 := fun eq => mem (eq ▸ hp)
      simp [hn]
  change twoCorrection y * y.inertProduct ∣ y.mixed
  rw [← factored]
  apply Finset.prod_dvd_of_coprime
  · intro p pm q qm ne
    exact ((Nat.coprime_primes (common_inert pm).1 (common_inert qm).1).mpr ne).isCoprime.pow
  · intro p pm
    let : Fact p.Prime := ⟨(common_inert pm).1⟩
    have val : padicValInt p y.mixed = e p + (if p = 2 then k else 0) :=
      reduced_valuation ha hb hc h pm
    change (p : ℤ)^(e p + if p = 2 then k else 0) ∣ y.mixed
    rw [← val]
    exact padicValInt_dvd _

/-- In particular, even reduced gaps contribute a further factor two. -/
theorem twice_inertProduct_dvd {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b)
    (hc : x.a < x.c) (h : x.additive) (H : (2 : ℤ) ∣ x.reduced.horizontal)
    (V : (2 : ℤ) ∣ x.reduced.vertical) :
    2*x.reduced.inertProduct ∣ x.reduced.mixed := by
  obtain ⟨ya, yb, yc, hy⟩ := reduced_ordered ha hb hc h
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have mem := two_mem_of_gaps (sub_pos.mpr (cube yb)).ne' H V
  obtain ⟨ua, _, _, ud⟩ := reduced_units ha hy (by decide : Nat.Prime 2) H V
  have e := (valuation_two ya yb yc hy ua ud H V).2.2
  have c : (2 : ℤ) ∣ twoCorrection x.reduced := by
    rw [twoCorrection, if_pos mem]
    simpa using pow_dvd_pow (2 : ℤ) e
  exact (mul_dvd_mul c (dvd_refl _)).trans (corrected_product_dvd ha hb hc h)

/-- Retain the universal six, the full inert contribution and the local content. -/
def fullDivisor (x : Corners) : ℤ :=
  x.content * lcm 6 (twoCorrection x.reduced * x.reduced.inertProduct)

theorem full_dvd {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b) (hc : x.a < x.c)
    (h : x.additive) : fullDivisor x ∣ x.mixed := by
  obtain ⟨_, _, _, hy⟩ := reduced_ordered ha hb hc h
  obtain ⟨sa, sb, sc, sd⟩ := scale x
  have eq : x.content*x.reduced.mixed=x.mixed := by
    unfold Corners.mixed
    linear_combination sb+sc-sa-sd
  rw [← eq, fullDivisor]
  exact mul_dvd_mul_left _ (lcm_dvd (six_dvd_mixed_difference _ _ _ _ hy)
    (corrected_product_dvd ha hb hc h))

/-- The same strengthened divisor applies to each of the nine sorted-grid rectangles. -/
theorem local_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    fullDivisor (rect g i j) ∣ (rect g i j).mixed := by
  have ord : ∀ i : Fin 3, (indexPair i).1 < (indexPair i).2 := by decide
  apply full_dvd (hg.2.1 _ _) (hg.2.2.1 _ (ord j)) (hg.2.2.2.1 _ (ord i))
  unfold rect box Corners.additive
  linarith only [AxialSearch.rectangle hg (indexPair i).1 (indexPair i).2
    (indexPair j).1 (indexPair j).2]

theorem combined_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    combined (fun i j => fullDivisor (rect g i j)) ∣ WholeSquareMixedMinor.minor g :=
  WholeSquareMixedDivisors.combined_dvd (local_dvd hg)

#print axioms valuation_odd
#print axioms valuation_two
#print axioms reduced_valuation
#print axioms corrected_product_dvd
#print axioms twice_inertProduct_dvd
#print axioms full_dvd
#print axioms local_dvd
#print axioms combined_dvd

end OMA.SemiMagicCubes.WholeSquareMixedExactValuation
