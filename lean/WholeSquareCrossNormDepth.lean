import WholeSquareCrossNormCoupling

/-! Prime power budgets after subtracting the ordinary step gcds. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormCoupling

open WholeSquareBlackboard (padicValInt_pow)

private theorem depth_le {p : ℕ} [Fact p.Prime] {a : ℤ} {s : ℕ} (a0 : a ≠ 0)
    (div : (p : ℤ)^s ∣ a) : s ≤ padicValInt p a :=
  ((padicValInt_dvd_iff s a).mp div).resolve_left a0

private theorem depth_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {s : ℕ}
    (h : s ≤ padicValInt p a) : (p : ℤ)^s ∣ a :=
  (padicValInt_dvd_iff s a).mpr (Or.inr h)

/-- Each of the two opposite pair contents augments every perpendicular step. -/
theorem perpendicular_depth {p : ℕ} [Fact p.Prime] {a b c d : ℤ} {s : ℕ}
    (nz : X a b c d ≠ 0) (h₁ : (p:ℤ)^s ∣ c-a) (h₂ : (p:ℤ)^s ∣ d-b) :
    s+max (min (padicValInt p a) (padicValInt p b))
      (min (padicValInt p c) (padicValInt p d)) ≤ padicValInt p (X a b c d) := by
  have D {f : ℕ} {x y : ℤ} (hx : f ≤ padicValInt p x) (hy : f ≤ padicValInt p y) :
      (p:ℤ)^(s+f) ∣ x*(d-b)-y*(c-a) := by
    rw [pow_add]
    exact dvd_sub (by simpa only [mul_comm x] using mul_dvd_mul h₂ (depth_dvd hx))
      (by simpa only [mul_comm y] using mul_dvd_mul h₁ (depth_dvd hy))
  have a1 := D (min_le_left (padicValInt p a) (padicValInt p b)) (min_le_right ..)
  have a2 := D (min_le_left (padicValInt p c) (padicValInt p d)) (min_le_right ..)
  have e1 : a*(d-b)-b*(c-a)=X a b c d := by unfold X; ring
  have e2 : c*(d-b)-d*(c-a)=X a b c d := by unfold X; ring
  rw [e1] at a1
  rw [e2] at a2
  have z1 := depth_le nz a1
  have z2 := depth_le nz a2
  omega

theorem projective_norm_minor (a b c d : ℤ) :
    a^2*Q c d-c^2*Q a b=X a b c d*(a*c+a*d+b*c) := by
  unfold X Q
  ring

theorem three_minor_identity (a b : Fin 3 → ℤ) :
    X (a 0) (b 0) (a 1) (b 1) * X (a 0) (b 0) (a 2) (b 2) *
        X (a 1) (b 1) (a 2) (b 2) =
      Q (a 0) (b 0)*(a 1*a 2*X (a 1) (b 1) (a 2) (b 2)) -
      Q (a 1) (b 1)*(a 0*a 2*X (a 0) (b 0) (a 2) (b 2)) +
      Q (a 2) (b 2)*(a 0*a 1*X (a 0) (b 0) (a 1) (b 1)) := by
  unfold X Q
  ring

/-- Two repeated phases at units give the full smaller quadratic depth. -/
theorem repeated_phase_depth {p : ℕ} [hp : Fact p.Prime] {a b c d : ℤ} {k : ℕ}
    (three : ¬ (p:ℤ) ∣ 3) (au : ¬ (p:ℤ) ∣ a) (cu : ¬ (p:ℤ) ∣ c)
    (ha : (p:ℤ)^k ∣ Q a b) (hc : (p:ℤ)^k ∣ Q c d) (k0 : 0<k)
    (rep : (p:ℤ) ∣ X a b c d) : (p:ℤ)^k ∣ X a b c d := by
  let prime := Nat.prime_iff_prime_int.mp hp.out
  have kdvd : (p:ℤ) ∣ (p:ℤ)^k := by
    simpa only [pow_one] using pow_dvd_pow (p:ℤ) (show 1≤k from k0)
  have hqa := kdvd.trans ha
  have co : ¬ (p:ℤ) ∣ a*c+a*d+b*c := by
    intro h
    let A : ZMod p := a
    let B : ZMod p := b
    let C : ZMod p := c
    let D : ZMod p := d
    have rr : A*D-B*C=0 := by
      simpa only [X,Int.cast_sub,Int.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr rep
    have hh : A*C+A*D+B*C=0 := by
      simpa only [Int.cast_add,Int.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    have qq : A^2+A*B+B^2=0 := by
      simpa only [Q,Int.cast_add,Int.cast_mul,Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hqa
    have c0 : C ≠ 0 := fun h => cu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    have a0 : A ≠ 0 := fun h => au ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    have t0 : (3:ZMod p) ≠ 0 := fun h => three ((ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by simpa using h))
    have L : (A+2*B)*C=0 := by linear_combination hh-rr
    have E := (mul_eq_zero.mp L).resolve_right c0
    have impossible : (3:ZMod p)*A^2=0 := by linear_combination 4*qq-(A+2*B)*E
    exact (mul_ne_zero t0 (pow_ne_zero _ a0)) impossible
  apply (prime.coprime_iff_not_dvd.mpr co).pow_left.dvd_of_dvd_mul_right
  rw [← projective_norm_minor]
  exact dvd_sub (hc.mul_left _) (ha.mul_left _)

/-- The three opposite pairs choose a repeated phase without selecting a root of unity. -/
theorem one_repeated_phase {p : ℕ} [hp : Fact p.Prime] (a b : Fin 3 → ℤ)
    (h : ∀ j, (p:ℤ) ∣ Q (a j) (b j)) :
    (p:ℤ) ∣ X (a 0) (b 0) (a 1) (b 1) ∨
    (p:ℤ) ∣ X (a 0) (b 0) (a 2) (b 2) ∨
    (p:ℤ) ∣ X (a 1) (b 1) (a 2) (b 2) := by
  let prime := Nat.prime_iff_prime_int.mp hp.out
  have d : (p:ℤ) ∣ X (a 0) (b 0) (a 1) (b 1) * X (a 0) (b 0) (a 2) (b 2) *
        X (a 1) (b 1) (a 2) (b 2) := by
    rw [three_minor_identity]
    exact dvd_add (dvd_sub ((h 0).mul_right _) ((h 1).mul_right _)) ((h 2).mul_right _)
  rcases prime.dvd_mul.mp d with hs | hs
  · rcases prime.dvd_mul.mp hs with x | y
    · exact Or.inl x
    · exact Or.inr (Or.inl y)
  · exact Or.inr (Or.inr hs)

/-- Once a repeated phase occupies a box, its extra depth plus an
incident spare box pay the whole reduced norm gcd for that line. -/
theorem line_surplus (c₀₁ c₀₂ c₁₂ t₀ t₁ t₂ b : ℕ)
    (lo₀₁ : max t₀ t₁ ≤ c₀₁) (lo₀₂ : max t₀ t₂ ≤ c₀₂) (lo₁₂ : max t₁ t₂ ≤ c₁₂)
    (choice : (∀ i : Fin 3, 2 * (![t₀,t₁,t₂] : Fin 3 → ℕ) i < b) →
      (b ≤ c₀₁+max t₀ t₁ ∨ b ≤ c₀₂+max t₀ t₂ ∨ b ≤ c₁₂+max t₁ t₂)) :
    b ≤ c₀₁+c₀₂+c₁₂ := by
  by_contra! h
  have narrow : ∀ i : Fin 3, 2 * (![t₀,t₁,t₂] : Fin 3 → ℕ) i < b := by
    intro i
    fin_cases i <;> simp <;> omega
  rcases choice narrow with z|z|z <;> omega

#print axioms perpendicular_depth
#print axioms projective_norm_minor
#print axioms three_minor_identity
#print axioms repeated_phase_depth
#print axioms one_repeated_phase
#print axioms line_surplus

end OMA.SemiMagicCubes.WholeSquareCrossNormCoupling
