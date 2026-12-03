import WholeSquareTransversalDoubleNorm
import WholeSquareCrossNormCoupling

/-! Prime-power costs of the three patterns of cubic roots in a triple. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm

open WholeSquareScoreFermatDefects (Scores I traceC product)
open WholeSquareCrossNormCoupling (Q unit_quad)

private def triple (a b c : ℤ) : Scores := ![a,b,c]

theorem same_depth {p n : ℕ} [pr : Fact p.Prime] {a b : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (au : ¬ (p:ℤ) ∣ a) (same : (p:ℤ) ∣ a-b)
    (cube : (p:ℤ)^n ∣ a^3-b^3) :
    (p:ℤ)^n ∣ a-b := by
  let prime := Nat.prime_iff_prime_int.mp pr.out
  have co : IsCoprime ((p:ℤ)^n) (Q a b) :=
    (prime.coprime_iff_not_dvd.mpr (unit_quad three au same)).pow_left
  apply co.dvd_of_dvd_mul_right
  rwa [show (a-b)*Q a b=a^3-b^3 by unfold Q; ring]

theorem distinct_depth {p n : ℕ} [pr : Fact p.Prime] {a b : ℤ}
    (diff : ¬ (p:ℤ) ∣ a-b) (cube : (p:ℤ)^n ∣ a^3-b^3) :
    (p:ℤ)^n ∣ Q a b := by
  let prime := Nat.prime_iff_prime_int.mp pr.out
  have co : IsCoprime ((p:ℤ)^n) (a-b) := (prime.coprime_iff_not_dvd.mpr diff).pow_left
  apply co.dvd_of_dvd_mul_left
  rwa [show (a-b)*Q a b=a^3-b^3 by unfold Q; ring]

theorem constant_phase {p n : ℕ} [pr : Fact p.Prime] {a b c : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (au : ¬ (p:ℤ) ∣ a)
    (ab : (p:ℤ) ∣ a-b) (ac : (p:ℤ) ∣ a-c)
    (hb : (p:ℤ)^n ∣ a^3-b^3) (hc : (p:ℤ)^n ∣ a^3-c^3) :
    (¬ (p:ℤ) ∣ (a+b+c)) ∧ (p:ℤ)^(2*n) ∣ norm (triple a b c) := by
  have d := same_depth three au ab hb
  have e := same_depth three au ac hc
  constructor
  · intro s
    have d : (p:ℤ) ∣ 3*a := by
      have t := dvd_add (dvd_add s ab) ac
      rwa [show a+b+c+(a-b)+(a-c)=3*a by ring] at t
    exact (Nat.prime_iff_prime_int.mp pr.out).not_dvd_mul three au d
  · rw [mul_comm 2 n,pow_mul]
    unfold norm triple
    change ((p:ℤ)^n)^2 ∣ (a-b)^2+(a-c)*(b-c)
    rw [pow_two]
    have dd : (p:ℤ)^n ∣ b-c := by
      rw [show b-c=(a-c)-(a-b) by ring]
      exact dvd_sub e d
    rw [pow_two (a-b)]
    exact dvd_add (mul_dvd_mul d d) (mul_dvd_mul e dd)

theorem balanced_phase {p n : ℕ} [pr : Fact p.Prime] {a b c : ℤ}
    (ab : ¬ (p:ℤ) ∣ a-b) (ac : ¬ (p:ℤ) ∣ a-c) (bc : ¬ (p:ℤ) ∣ b-c)
    (hb : (p:ℤ)^n ∣ a^3-b^3) (hc : (p:ℤ)^n ∣ a^3-c^3) :
    ((p:ℤ)^n ∣ a+b+c) ∧ ((p:ℤ)^n ∣ norm (triple a b c)) := by
  let prime := Nat.prime_iff_prime_int.mp pr.out
  have nz := prime.not_dvd_mul (prime.not_dvd_mul ab ac) bc
  have co : IsCoprime ((p:ℤ)^n) ((a-b)*(a-c)*(b-c)) :=
    (prime.coprime_iff_not_dvd.mpr nz).pow_left
  have s : (p:ℤ)^n ∣ a+b+c := by
    apply co.dvd_of_dvd_mul_left
    rw [show (a-b)*(a-c)*(b-c)*(a+b+c) =
        (a^3-b^3)*(a-c)-(a^3-c^3)*(a-b) by ring]
    exact dvd_sub (hb.mul_right _) (hc.mul_right _)
  have q := distinct_depth ab hb
  refine ⟨s,?_⟩
  rw [show norm (triple a b c)=3*Q a b+(a+b+c)*(a+b+c-3*(a+b)) by
    change (a-b)^2+(a-c)*(b-c)=_
    unfold Q
    ring]
  exact dvd_add (q.mul_left _) (s.mul_right _)

theorem repeated_phase_unit {p : ℕ} [pr : Fact p.Prime] {a b c : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (au : ¬ (p:ℤ) ∣ a)
    (ab : (p:ℤ) ∣ a-b) (ac : ¬ (p:ℤ) ∣ a-c)
    (hb : (p:ℤ) ∣ a^3-b^3) (hc : (p:ℤ) ∣ a^3-c^3) :
    ¬ (p:ℤ) ∣ fermat (triple a b c) := by
  let prime := Nat.prime_iff_prime_int.mp pr.out
  have E : fermat (triple a b c)=3*a^2*(a-c)-(a^3-b^3)-(a^3-c^3)+3*a*c*(a-b) := by
    change a^3+b^3+c^3-3*(a*b*c)=_
    ring
  intro L
  have l : (p:ℤ) ∣ 3*a^2*(a-c) := by
    rw [E] at L
    have key := dvd_add (dvd_add (dvd_sub L (ab.mul_left (3*a*c))) hc) hb
    rw [show 3*a^2*(a-c) = (3*a^2*(a-c)-(a^3-b^3)-(a^3-c^3)+3*a*c*(a-b)) -
      (3*a*c)*(a-b)+(a^3-c^3)+(a^3-b^3) by ring]
    exact key
  exact prime.not_dvd_mul (prime.not_dvd_mul three (fun q => au (prime.dvd_of_dvd_pow q))) ac l

/-- Two repeated entries in each parity, at the cube-gap square depth,
route the modulus to the difference of the cubes of the parity sums. -/
theorem repeated_sums {p n : ℕ} [pr : Fact p.Prime] {a b c x y z : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (au : ¬ (p:ℤ) ∣ a) (xu : ¬ (p:ℤ) ∣ x)
    (ab : (p:ℤ) ∣ a-b) (xy : (p:ℤ) ∣ x-y)
    (abC : (p:ℤ)^n ∣ a^3-b^3) (xyC : (p:ℤ)^n ∣ x^3-y^3)
    (axC : (p:ℤ)^n ∣ a^3-x^3) (prod : a*b*c=x*y*z) :
    (p:ℤ)^n ∣ (a+b+c)^3-(x+y+z)^3 := by
  let prime := Nat.prime_iff_prime_int.mp pr.out
  have d := same_depth three au ab abC
  have e := same_depth three xu xy xyC
  have f : (p:ℤ)^n ∣ a^2*c-x^2*z := by
    rw [show a^2*c-x^2*z=(a-b)*(a*c)-(x-y)*(x*z) by
      linear_combination prod]
    exact dvd_sub (d.mul_right _) (e.mul_right _)
  have co : IsCoprime ((p:ℤ)^n) a := (prime.coprime_iff_not_dvd.mpr au).pow_left
  have g : (p:ℤ)^n ∣ x*c-a*z := by
    apply (co.pow_right (n:=2)).dvd_of_dvd_mul_left
    rw [show a^2*(x*c-a*z)=x*(a^2*c-x^2*z)-z*(a^3-x^3) by ring]
    exact dvd_sub (f.mul_left _) (axC.mul_left _)
  have h : (p:ℤ)^n ∣ x*(a+b+c)-a*(x+y+z) := by
    rw [show x*(a+b+c)-a*(x+y+z)=a*(x-y)-x*(a-b)+(x*c-a*z) by ring]
    exact dvd_add (dvd_sub (e.mul_left _) (d.mul_left _)) g
  have c3 : (p:ℤ)^n ∣ (x*(a+b+c))^3-(a*(x+y+z))^3 := by
    rw [show (x*(a+b+c))^3-(a*(x+y+z))^3 =
      (x*(a+b+c)-a*(x+y+z))*Q (x*(a+b+c)) (a*(x+y+z)) by unfold Q; ring]
    exact h.mul_right _
  apply (co.pow_right (n:=3)).dvd_of_dvd_mul_left
  rw [show a^3*((a+b+c)^3-(x+y+z)^3) =
    ((x*(a+b+c))^3-(a*(x+y+z))^3)+(a^3-x^3)*(a+b+c)^3 by ring]
  exact dvd_add c3 (axC.mul_right _)

#print axioms same_depth
#print axioms distinct_depth
#print axioms constant_phase
#print axioms balanced_phase
#print axioms repeated_phase_unit
#print axioms repeated_sums

end OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm
