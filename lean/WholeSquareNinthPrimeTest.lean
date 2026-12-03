import SixGapSharpness

/-! A complete bounded valuation test for the ninth value and the
elementary arithmetic in a distinct split-prime test. -/
namespace OMA.SemiMagicCubes.WholeSquareNinthPrimeTest

/-- The missing value is bounded by the two known positive cubes opposite
it in any rectangle. -/
theorem missing_height {g : Fin 3 → Fin 3 → ℤ} (ha : SixGapSharpness.IsAdditive g)
    {i j : Fin 3} {H : ℕ}
    (known : ∀ k l, (k,l)≠(i,j) → 0<g k l ∧ g k l ≤ (H:ℤ)^3) :
    g i j < 2*(H:ℤ)^3 := by
  let k := i+1
  let l := j+1
  have ki : k≠i := by fin_cases i <;> decide
  have lj : l≠j := by fin_cases j <;> decide
  have a := (known i l (fun e => lj (congrArg Prod.snd e))).2
  have b := (known k j (fun e => ki (congrArg Prod.fst e))).2
  have c := (known k l (fun e => ki (congrArg Prod.fst e))).1
  linarith only [a,b,c,ha i j,ha i l,ha k j,ha k l]

/-- At a crossed overlap the intersection carries both scale powers. -/
theorem phase_prime_bound {p u v W H : ℕ} (hp : p.Prime) (split : p%3=1)
    (hu : 0<u) (hv : 0<v) (wp : 0<W) (cap : W ≤ 2*H^3)
    (intersection : p^(3*(u+v))∣W) : 7 ≤ p ∧ p^6 ≤ 2*H^3 := by
  constructor
  · by_contra! h
    interval_cases p <;> norm_num at *
  · exact (Nat.le_of_dvd wp
      ((pow_dvd_pow p (by omega : 6 ≤ 3*(u+v))).trans intersection)).trans cap

private theorem cube_of_orders {W : ℕ} (wp : 0<W)
    (orders : ∀ q, 3∣W.factorization q) : ∃ x : ℕ, x^3=W := by
  let f := W.factorization.mapRange (fun e => e/3) (by simp)
  have hf : f ≤ W.factorization := by
    intro q
    change (W.factorization q)/3 ≤ W.factorization q
    exact Nat.div_le_self _ _
  let x := f.prod (· ^ ·)
  have xp : x≠0 := by
    intro z
    have d := Nat.prod_pow_dvd_of_le_factorization hf
    change x∣W at d
    rw [z,zero_dvd_iff] at d
    exact wp.ne' d
  refine ⟨x,Nat.eq_of_factorization_eq (pow_ne_zero _ xp) wp.ne' ?_⟩
  rw [Nat.factorization_pow,Nat.factorization_prod_pow_eq_self_of_le_factorization hf]
  intro q
  simp only [f,Finsupp.smul_apply,smul_eq_mul,Finsupp.mapRange_apply]
  have h := orders q
  omega

/-- Every noncube has a prime at which its exact order is not a multiple
of three. That prime is at most the value itself. -/
theorem prime_witness {W : ℕ} (wp : 0<W) (noncube : ¬∃ x : ℕ, x^3=W) :
    ∃ q, q.Prime ∧ q ≤ W ∧ ¬ 3∣W.factorization q := by
  have bad : ∃ q, ¬ 3∣W.factorization q := by
    by_contra! h
    exact noncube (cube_of_orders wp h)
  obtain ⟨q,hq⟩ := bad
  have hp : q.Prime := by
    by_contra hn
    simp [Nat.factorization_eq_zero_of_not_prime _ hn] at hq
  have pos : 1 ≤ W.factorization q := by
    by_contra! h
    have z : W.factorization q=0 := by omega
    simp [z] at hq
  exact ⟨q,hp,Nat.le_of_dvd wp ((hp.dvd_iff_one_le_factorization wp.ne').mpr pos),hq⟩

/-- The first power above the exact order already detects a failure. -/
theorem prime_power_rejects {q W : ℕ} (hp : q.Prime) (wp : 0<W)
    (bad : ¬ 3∣W.factorization q) :
    ¬ ∃ x : ℕ, x^3 ≡ W [MOD q^(W.factorization q+1)] := by
  rintro ⟨x,hx⟩
  let e := W.factorization q
  have d : q^e∣W := (hp.pow_dvd_iff_le_factorization wp.ne').mpr le_rfl
  have no : ¬ q^(e+1)∣W := fun h =>
    (Nat.not_succ_le_self e) ((hp.pow_dvd_iff_le_factorization wp.ne').mp h)
  have xd : q^e∣x^3 := ((hx.dvd_iff (pow_dvd_pow _ (Nat.le_succ e))).mpr d)
  have xn : ¬ q^(e+1)∣x^3 := fun h => no ((hx.dvd_iff dvd_rfl).mp h)
  have xnz : x≠0 := by rintro rfl; exact xn (by simp)
  have lo : e ≤ (x^3).factorization q :=
    (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ xnz)).mp xd
  have hi : ¬ e+1 ≤ (x^3).factorization q := fun h =>
    xn ((hp.pow_dvd_iff_le_factorization (pow_ne_zero _ xnz)).mpr h)
  apply bad
  rw [show W.factorization q=(x^3).factorization q by change e=_; omega,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

/-- The height-bounded set of prime-power tests is complete on positive
ninth values. Every true cube passes every test. -/
theorem complete_bounded_tests {W H : ℕ} (wp : 0<W) (cap : W ≤ 2*H^3) :
    (∃ x : ℕ, x^3=W) ↔
      ∀ q, q.Prime → q ≤ 2*H^3 → ∃ x : ℕ, x^3 ≡ W [MOD q^(W.factorization q+1)] := by
  constructor
  · rintro ⟨x,hx⟩ q _ _
    exact ⟨x,hx ▸ Nat.ModEq.refl _⟩
  · intro pass
    by_contra hc
    obtain ⟨q,hp,le,bad⟩ := prime_witness wp hc
    exact prime_power_rejects hp wp bad (pass q hp (le.trans cap))

/-- If the excluded prime already has a cube-compatible order then the
valuation witness can be taken at a different prime. -/
theorem distinct_valuation_test {W p : ℕ} (wp : 0<W) (noncube : ¬∃ x : ℕ, x^3=W)
    (atPhase : 3∣W.factorization p) :
    ∃ q, q.Prime ∧ q≠p ∧ q ≤ W ∧ ¬∃ x : ℕ, x^3 ≡ W [MOD q^(W.factorization q+1)] := by
  obtain ⟨q,hp,le,bad⟩ := prime_witness wp noncube
  exact ⟨q,hp,fun eq => bad (eq.symm ▸ atPhase),le,prime_power_rejects hp wp bad⟩

/-- When the missing value is the intersection, the phase and the
distinct valuation witness divide the same positive value. -/
theorem phase_at_missing_budget {W p : ℕ} (wp : 0<W) (hp : p.Prime)
    (noncube : ¬∃ x : ℕ, x^3=W) (atPhase : 3∣W.factorization p) (deep : p^6∣W) :
    ∃ q, q.Prime ∧ q≠p ∧ p^6*q ≤ W ∧
      ¬∃ x : ℕ, x^3 ≡ W [MOD q^(W.factorization q+1)] := by
  obtain ⟨q,hq,le,bad⟩ := prime_witness wp noncube
  have ne : q≠p := fun eq => bad (eq.symm ▸ atPhase)
  have cp : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun d =>
    ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d).symm
  have dq : q∣W := (hq.dvd_iff_one_le_factorization wp.ne').mpr (by
    by_contra! h
    have z : W.factorization q=0 := by omega
    simp [z] at bad)
  exact ⟨q,hq,ne,Nat.le_of_dvd wp ((cp.pow_left 6).mul_dvd_of_dvd_of_dvd deep dq),
    prime_power_rejects hq wp bad⟩

/-- Three distinct translates avoid the two primes over a chosen split
rational prime. No lower bound on the excluded prime enters the norm cost. -/
theorem three_shifts_avoid {F : Type*} [Field F] (two : (2:F)≠0)
    {a b m : F} (m0 : m≠0) :
    ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ a+(t:F)*m≠0 ∧ b+(t:F)*m≠0 := by
  by_contra! h
  have failed (t : ℤ) (lo : -1 ≤ t) (hi : t ≤ 1) :
      a+(t:F)*m=0 ∨ b+(t:F)*m=0 := by
    by_cases ha : a+(t:F)*m=0
    · exact .inl ha
    · exact .inr (h t lo hi ha)
  have neg := failed (-1) (by decide) (by decide)
  have zero := failed 0 (by decide) (by decide)
  have pos := failed 1 (by decide) (by decide)
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,Int.cast_zero,zero_mul,add_zero,one_mul] at neg zero pos
  rcases neg with an|bn <;> rcases zero with az|bz <;> rcases pos with ap|bp
  · exact m0 (by linear_combination ap-az)
  · exact m0 (by linear_combination az-an)
  · exact (mul_ne_zero two m0) (by linear_combination ap-an)
  · exact m0 (by linear_combination bp-bz)
  · exact m0 (by linear_combination ap-az)
  · exact (mul_ne_zero two m0) (by linear_combination bp-bn)
  · exact m0 (by linear_combination bz-bn)
  · exact m0 (by linear_combination bp-bz)

/-- The Eisenstein norm of any of the three translates is at most four
times the squared rational modulus. -/
theorem shifted_norm_bound {m x y t : ℤ} (mp : 0 < m)
    (hx : -m ≤ 2*x ∧ 2*x ≤ m) (hy : -m ≤ 2*y ∧ 2*y ≤ m) (ht : -1 ≤ t ∧ t ≤ 1) :
    (x+t*m)^2-(x+t*m)*y+y^2 ≤ 4*m^2 := by
  have tl := mul_le_mul_of_nonneg_right ht.1 mp.le
  have tu := mul_le_mul_of_nonneg_right ht.2 mp.le
  have X : |2*(x+t*m)| ≤ 3*m := abs_le.mpr ⟨by linarith only [hx.1,tl],by linarith only [hx.2,tu]⟩
  have Y : |2*y| ≤ m := abs_le.mpr hy
  have a := pow_le_pow_left₀ (abs_nonneg _) X 2
  have b := pow_le_pow_left₀ (abs_nonneg _) Y 2
  have c := mul_le_mul X Y (abs_nonneg _) (by positivity : 0 ≤ 3*m)
  rw [sq_abs] at a b
  rw [←abs_mul] at c
  have d := (abs_le.mp c).1
  nlinarith only [a,b,d,sq_nonneg m]

#print axioms missing_height
#print axioms phase_prime_bound
#print axioms prime_witness
#print axioms prime_power_rejects
#print axioms complete_bounded_tests
#print axioms distinct_valuation_test
#print axioms phase_at_missing_budget
#print axioms three_shifts_avoid
#print axioms shifted_norm_bound

end OMA.SemiMagicCubes.WholeSquareNinthPrimeTest
