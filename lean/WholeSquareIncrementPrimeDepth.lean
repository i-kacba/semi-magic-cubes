import WholeSquareIncrementCorrespondence
import NonunitGapDeterminant

/-! Prime-power root congruences under a permutation of the additive
increments. Only the split primes permit a change of root phase. -/
namespace OMA.SemiMagicCubes.WholeSquareIncrementPrimeDepth

open ResearchClaims WholeSquareIncrementCorrespondence
open WholeSquarePrimitiveFiniteness (candidates)

private theorem cube_difference_dvd {x y d : ℤ} (h : d ∣ x-y) :
    d ∣ x^3-y^3 := by
  rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring]
  exact dvd_mul_of_dvd_left h _

private theorem pivot_unit {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : g ∈ candidates)
    (all : ∀ i j, (p:ℤ) ∣ (g i j)^3-(g 0 0)^3) : ¬ (p:ℤ) ∣ g 0 0 := by
  intro d
  apply hg.2 p hp
  intro i j
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
  have dm : (p:ℤ) ∣ (g 0 0)^3 := d.trans (dvd_pow_self _ (by decide))
  simpa only [sub_add_cancel] using dvd_add (all i j) dm

private theorem inert_iff {p : ℕ} [hp : Fact p.Prime] (inert : p % 3 = 2)
    {g : Grid ℤ} (hg : g ∈ candidates) (n : ℕ) :
    (∀ i j, (p:ℤ)^n ∣ g i j-g 0 0) ↔
      (∀ i j, (p:ℤ)^n ∣ (g i j)^3-(g 0 0)^3) := by
  constructor
  · intro all i j
    exact cube_difference_dvd (all i j)
  · intro all
    by_cases hn : n=0
    · simp [hn]
    have div1 : ∀ i j, (p:ℤ) ∣ (g i j)^3-(g 0 0)^3 :=
      fun i j => (dvd_pow_self _ hn).trans (all i j)
    have unit := pivot_unit hp.out hg div1
    intro i j
    have nd : ¬ (p:ℤ) ∣ (g i j)^2+g i j*g 0 0+(g 0 0)^2 :=
      fun h => unit (NonunitGapDeterminant.inert_form_dvd inert h).2
    have cop : IsCoprime ((p:ℤ)^n) ((g i j)^2+g i j*g 0 0+(g 0 0)^2) :=
      ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr nd).pow_left
    apply cop.dvd_of_dvd_mul_right
    have d := all i j
    rw [show (g i j)^3-(g 0 0)^3 =
      (g i j-g 0 0)*((g i j)^2+g i j*g 0 0+(g 0 0)^2) by ring] at d
    exact d

theorem inert_root_divisors {p : ℕ} [Fact p.Prime] (inert : p % 3 = 2)
    {g h : Grid ℤ} (G : g ∈ candidates) (H : h ∈ candidates)
    (σ : Equiv.Perm (Fin 5)) (fix : σ 0 = 0)
    (e : ∀ k, increments h k = increments g (σ k)) (n : ℕ) :
    (∀ i j, (p:ℤ)^n ∣ g i j-g 0 0) ↔ (∀ i j, (p:ℤ)^n ∣ h i j-h 0 0) := by
  rw [inert_iff inert G n, inert_iff inert H n]
  exact common_cube_divisors G.1 H.1 σ fix e _

/-- Away from three, root agreement modulo the prime recovers the full
cube-difference depth. A different root phase precludes any positive depth. -/
theorem depth_of_agreeing_roots {p : ℕ} [hp : Fact p.Prime] (p3 : ¬ (p:ℤ) ∣ 3)
    {g : Grid ℤ} (hg : g ∈ candidates) (n : ℕ) (hn : n ≠ 0) :
    (∀ i j, (p:ℤ)^n ∣ g i j-g 0 0) ↔
      (∀ i j, (p:ℤ) ∣ g i j-g 0 0) ∧
      (∀ i j, (p:ℤ)^n ∣ (g i j)^3-(g 0 0)^3) := by
  constructor
  · intro h
    exact ⟨fun i j => (dvd_pow_self _ hn).trans (h i j),
      fun i j => cube_difference_dvd (h i j)⟩
  · rintro ⟨agree, cubes⟩
    have unit := pivot_unit hp.out hg (fun i j => cube_difference_dvd (agree i j))
    have pr := Nat.prime_iff_prime_int.mp hp.out
    intro i j
    let a := g i j
    let m := g 0 0
    let Q := a^2+a*m+m^2
    have hQ : ¬ (p:ℤ) ∣ Q := by
      intro qd
      have eq : 3*m^2 = Q-(a-m)*(a+2*m) := by dsimp [Q]; ring
      have d : (p:ℤ) ∣ 3*m^2 := by
        rw [eq]
        exact dvd_sub qd (dvd_mul_of_dvd_left (agree i j) _)
      exact (pr.dvd_mul.mp d).elim p3 (fun h => unit (pr.dvd_of_dvd_pow h))
    have cop : IsCoprime ((p:ℤ)^n) Q := (pr.coprime_iff_not_dvd.mpr hQ).pow_left
    apply cop.dvd_of_dvd_mul_right
    have eq : (a-m)*Q = a^3-m^3 := by dsimp [Q]; ring
    rw [eq]
    exact cubes i j

private theorem three_pair {a m : ℤ} (unit : ¬ (3:ℤ) ∣ m) (res : (3:ℤ) ∣ a-m) (n : ℕ) :
    ((3:ℤ)^(n+1) ∣ a^3-m^3) ↔ (3:ℤ)^n ∣ a-m := by
  obtain ⟨k,hk⟩ := res
  let Q := m^2+3*m*k+3*k^2
  have factor : a^3-m^3 = 3*((a-m)*Q) := by
    dsimp [Q]
    linear_combination (a-m)*(a+2*m+3*k)*hk
  have pr := Nat.prime_iff_prime_int.mp Nat.prime_three
  have nq : ¬ (3:ℤ) ∣ Q := by
    intro qd
    apply unit
    apply pr.dvd_of_dvd_pow (n:=2)
    have e : m^2=Q-3*(m*k+k^2) := by dsimp [Q]; ring
    rw [e]
    exact dvd_sub qd (dvd_mul_right _ _)
  have cop : IsCoprime ((3:ℤ)^n) Q := (pr.coprime_iff_not_dvd.mpr nq).pow_left
  rw [factor,pow_succ,mul_comm ((3:ℤ)^n) 3,
    mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)]
  exact ⟨cop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

private theorem three_iff {g : Grid ℤ} (hg : g ∈ candidates) {n : ℕ} (hn : n ≠ 0) :
    (∀ i j, (3:ℤ)^n ∣ g i j-g 0 0) ↔
      ∀ i j, (3:ℤ)^(n+1) ∣ (g i j)^3-(g 0 0)^3 := by
  constructor
  · intro all
    have res (i j : Fin 3) : (3:ℤ) ∣ g i j-g 0 0 := (dvd_pow_self _ hn).trans (all i j)
    have unit := pivot_unit Nat.prime_three hg (fun i j => cube_difference_dvd (res i j))
    exact fun i j => (three_pair unit (res i j) n).mpr (all i j)
  · intro all
    have cp (i j : Fin 3) : (3:ℤ) ∣ (g i j)^3-(g 0 0)^3 :=
      (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (all i j)
    have unit := pivot_unit Nat.prime_three hg cp
    intro i j
    have econg : g i j-g 0 0 = ((g i j)^3-(g 0 0)^3)-((g i j)^3-g i j)+((g 0 0)^3-g 0 0) := by ring
    have res : (3:ℤ) ∣ g i j-g 0 0 := by
      rw [econg]
      exact dvd_add (dvd_sub (cp i j) (RootDeterminant.three_dvd_cube_sub (g i j)))
        (RootDeterminant.three_dvd_cube_sub (g 0 0))
    exact (three_pair unit res n).mp (all i j)

theorem ramified_root_divisors {g h : Grid ℤ} (G : g ∈ candidates) (H : h ∈ candidates)
    (σ : Equiv.Perm (Fin 5)) (fix : σ 0 = 0)
    (e : ∀ k, increments h k = increments g (σ k)) (n : ℕ) :
    (∀ i j, (3:ℤ)^n ∣ g i j-g 0 0) ↔ (∀ i j, (3:ℤ)^n ∣ h i j-h 0 0) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [three_iff G hn,three_iff H hn]
    exact common_cube_divisors G.1 H.1 σ fix e _

#print axioms inert_root_divisors
#print axioms depth_of_agreeing_roots
#print axioms ramified_root_divisors

end OMA.SemiMagicCubes.WholeSquareIncrementPrimeDepth
