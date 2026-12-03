import ThreeRootPrimePower
import ThirdRowSmallDenominator

/-! Prime powers dividing the reduced root denominator of a third row. -/

namespace OMA.SemiMagicCubes.ThirdRowDenominator

/-- For any primitive increasing row with gaps H w³ and K w³, every prime power
P dividing w away from 3 satisfies this explicit height inequality. -/
theorem row_prime_power_height {w a b c H K U V p k : ℕ}
    (apos : 0 < a) (ab : a < b) (bc : b < c) (cop : a.Coprime w)
    (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3) (hU : H ≤ U^3) (hV : K ≤ V^3)
    (hp : p.Prime) (h3 : p ≠ 3) (hk : 0 < k) (hdiv : p^k ∣ w) :
    (p^k)^6 ≤ 6*(H*w^3) + 2*(U+V)^2*w^2 := by
  have hpw : p ∣ w := (dvd_pow_self p hk.ne').trans hdiv
  have ua : ¬ (p:ℤ) ∣ (a:ℤ) := by
    intro e
    have ep : p ∣ a := by exact_mod_cast e
    have o := Nat.dvd_gcd ep hpw
    rw [cop.gcd_eq_one] at o
    exact hp.not_dvd_one o
  obtain ⟨v,hv⟩ := hdiv
  have diff {z G : ℕ} (e : z^3=a^3+G*w^3) :
      (p:ℤ)^(k*3) ∣ (a:ℤ)^3-(z:ℤ)^3 := by
    refine ⟨-((G:ℤ)*v^3),?_⟩
    have ez : (z:ℤ)^3=(a:ℤ)^3+(G:ℤ)*w^3 := by exact_mod_cast e
    rw [ez,hv,pow_mul]; push_cast; ring
  have ub : ¬ (p:ℤ) ∣ (b:ℤ) := by
    intro e
    have pg : (p:ℤ) ∣ (a:ℤ)^3-(b:ℤ)^3 := (dvd_pow_self _ (by positivity : 0 < k*3).ne').trans (diff hb)
    have pb : (p:ℤ) ∣ (b:ℤ)^3 := e.trans (dvd_pow_self _ (by decide : 3 ≠ 0))
    have := dvd_add pg pb
    rw [sub_add_cancel] at this
    exact ua ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow this)
  have bound := ThreeRootPrimePower.power_le_sum hp h3 ua ub (by exact_mod_cast apos)
    (by exact_mod_cast ab) (by exact_mod_cast bc) (diff hb) (diff hc)
  rw [pow_mul] at bound
  have sum : (p^k)^3 ≤ a+b+c := by exact_mod_cast bound
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ab.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (ab.trans bc).le
  have offset {i G L : ℕ} (hi : 0 < i) (e : (a+i)^3=a^3+G*w^3) (upper : G ≤ L^3) : i < L*w := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    exact (ThirdColumn.cube_lt_of_pair apos hi e).trans_le (Nat.mul_le_mul_right _ upper)
  have ib := offset (by omega : 0 < i) hb hU
  have jb := offset (by omega : 0 < j) hc hV
  have a2 : 3*a^2 ≤ H*w^3 := by
    have e : H*w^3 = i*(3*a^2+3*a*i+i^2) := by nlinarith only [hb]
    rw [e]
    calc
      _ ≤ 3*a^2+3*a*i+i^2 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hs : (p^k)^3 ≤ 3*a+(U+V)*w := by rw [add_mul]; omega
  have cs : (3*a+(U+V)*w)^2 ≤ 18*a^2+2*(U+V)^2*w^2 := by
    have e := sq_nonneg (3*(a:ℤ)-(U+V)*w)
    zify
    nlinarith only [e]
  calc
    _ = ((p^k)^3)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hs 2
    _ ≤ _ := cs
    _ ≤ _ := by omega

/-- At the two known bases a prime power P dividing w, with prime different from 3,
satisfies P² < 102w. -/
theorem prime_power_bound {T : ℚ} (h : Compatible T) {w p k : ℕ}
    (hden : T.den = 133*w^3) (hp : p.Prime) (h3 : p ≠ 3) (hdiv : p^k ∣ w) :
    (p^k)^2 < 102*w := by
  obtain ⟨ht,a,b,c,u,hu,ha,hd,hb,hc⟩ := compatible_iff.mp h
  have eq : u = w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
  subst u
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_pow]; omega
  have wden : w ∣ T.den := by rw [hden]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have cop : (a^3).Coprime w := ha ▸ T.reduced.coprime_dvd_right wden
  have acop := cop.coprime_dvd_left (dvd_pow_self a (by decide : 3 ≠ 0))
  have apos : 0 < a := by
    by_contra! hz
    have pos := Rat.num_pos.mpr ht
    have za : a=0 := by omega
    rw [za] at ha
    have abs : T.num.natAbs = 0 := by simpa using ha
    rw [Int.natAbs_eq_zero.mp abs] at pos; omega
  have hw3 : 0 < w^3 := by positivity
  have ab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
  have bc : b < c := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
  have height := row_prime_power_height apos ab bc acop hb hc
    (by decide : 152551 ≤ 54^3) (by decide : 8727992 ≤ 206^3) hp h3 hk hdiv
  have w2 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 3)
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow,show ((p^k)^2)^3=(p^k)^6 by ring]
  omega

/-- A compatible row distinct from both known rows has non-prime-power root denominator. -/
theorem no_prime_power_of_third {T : ℚ} (h : Compatible T)
    (h₁ : T ≠ 13824/133) (h₂ : T ≠ 1520875/3591) {w p k : ℕ}
    (hden : T.den = 133*w^3) (hp : p.Prime) : w ≠ p^k := by
  intro eq
  obtain ⟨u,q,hu,hq,hqu,hq1⟩ := split_prime_of_third h h₁ h₂
  have uw : u = w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
  rw [uw,eq] at hqu
  have qp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqu)
  have h3 : p ≠ 3 := by omega
  have b := prime_power_bound h hden hp h3 (by rw [eq] : p^k ∣ w)
  rw [←eq] at b
  have wle : w ≤ 101 := by
    by_contra! le
    have e := Nat.mul_le_mul_right w le
    rw [pow_two] at b
    omega
  have denle : T.den ≤ 133*101^3 := by rw [hden]; gcongr
  exact (small_base_den h denle).elim h₁ h₂

/-- All restrictions together on the root denominator of any additional compatible base. -/
theorem third_denominator_primes {T : ℚ} (h : Compatible T)
    (h₁ : T ≠ 13824/133) (h₂ : T ≠ 1520875/3591) :
    ∃ (w p q : ℕ), T.den = 133*w^3 ∧ 101 < w ∧ p.Prime ∧ p % 3 = 1 ∧ p ∣ w ∧
      q.Prime ∧ q ∣ w ∧ q ≠ p := by
  obtain ⟨w,p,hd,hp,hpw,hs⟩ := split_prime_of_third h h₁ h₂
  have large : 101 < w := by
    by_contra! hsmall
    have d : T.den ≤ 133*101^3 := by rw [hd]; gcongr
    exact (small_base_den h d).elim h₁ h₂
  have more : ∃ q : ℕ, q.Prime ∧ q ∣ w ∧ q ≠ p := by
    by_contra! single
    exact no_prime_power_of_third h h₁ h₂ hd hp
      (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hd' dvd => single _ hd' dvd))
  obtain ⟨q,hq,hqw,hne⟩ := more
  exact ⟨w,p,q,hd,large,hp,hs,hpw,hq,hqw,hne⟩

#print axioms third_denominator_primes
#print axioms row_prime_power_height
#print axioms prime_power_bound
#print axioms no_prime_power_of_third

end OMA.SemiMagicCubes.ThirdRowDenominator
