import WholeSquareIntegralTwist
import SixGapSharpness

/-! Simultaneous local integral points with globally cube-free twists. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistLocal

open ResearchClaims ThreeRationalTranslates
open WholeSquareBiaxialDescent

def u : Fin 3 → ℕ := ![0,1,11]
def v : Fin 3 → ℕ := ![0,5,19]
def coeff : Axis → ℕ := Sum.elim ![1,11,10] ![5,19,14]
def scale (n : ℕ) := 3 * primorial n
def val (n : ℕ) (i j : Fin 3) : ℕ := 1 + scale n * (u i + v j)
def twist (n : ℕ) (s : Axis) : ℕ := scale n * coeff s

theorem cubeFree_product {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) : CubeFree (a*b) := by
  intro t ht dv
  obtain ⟨p,hp,pt⟩ := Nat.exists_prime_and_dvd (by omega : t≠1)
  have pd := (pow_dvd_pow_of_dvd pt 3).trans dv
  have large := (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha.ne_zero hb.ne_zero)).mp pd
  rw [Nat.factorization_mul ha.ne_zero hb.ne_zero,Finsupp.add_apply] at large
  have la := ha.natFactorization_le_one p
  have lb := hb.natFactorization_le_one p
  omega

theorem twists_free (n) (s : Axis) : CubeFree (twist n s) := by
  have sq : ∀ t : Axis, Squarefree (3*coeff t) := by decide +kernel
  unfold twist scale
  rw [mul_right_comm]
  exact cubeFree_product (sq s) (squarefree_primorial n)

theorem grid_shape (n : ℕ) :
    val n 0 0=1 ∧ (∀ i j, 0<val n i j) ∧
    (∀ i j, val n i j + val n 0 0 = val n i 0 + val n 0 j) ∧
    (∀ i j k l, val n i j=val n k l → i=k ∧ j=l) := by
  have dist : ∀ i j k l, u i + v j = u k + v l → i=k ∧ j=l := by decide
  have sc : 0<scale n := Nat.mul_pos (by decide) (primorial_pos n)
  refine ⟨by simp [val,u,v],fun _ _ => by unfold val; omega,?_,?_⟩
  · intro i j
    simp [val,show u 0=0 by decide,show v 0=0 by decide,Nat.mul_add]
    omega
  · intro i j k l e
    exact dist i j k l (Nat.eq_of_mul_eq_mul_left sc (Nat.add_left_cancel e))

theorem shared_gaps (n : ℕ) (r j : Fin 3) :
    val n (indexPair r).2 j = val n (indexPair r).1 j + twist n (.inl r) ∧
    val n j (indexPair r).2 = val n j (indexPair r).1 + twist n (.inr r) := by
  have diff : ∀ t : Fin 3, u (indexPair t).2 = u (indexPair t).1 + coeff (.inl t) ∧
      v (indexPair t).2 = v (indexPair t).1 + coeff (.inr t) := by decide
  rcases diff r with ⟨a,b⟩
  simp only [val,twist,a,b]
  constructor <;> ring

theorem common_primes {p n : ℕ} (hp : p.Prime) (le : p≤n) (s : Axis) : p ∣ twist n s :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr le) 3) _

/-- The same integer value grid admits nine p-adic integral roots for every
prime at most n simultaneously. Its six exact gaps are cube-free integers. -/
theorem local_roots {p n : ℕ} [pr : Fact p.Prime] (hn : 3≤n) (pn : p≤n) :
    ∃ g : Fin 3 → Fin 3 → ℤ_[p], ∀ i j, (g i j)^3=(val n i j : ℤ_[p]) := by
  suffices h : ∀ i j, ∃ a : ℤ_[p], a^3=(val n i j : ℤ_[p]) by
    choose g hg using h
    exact ⟨g,hg⟩
  intro i j
  by_cases e : p=3
  · subst p
    obtain ⟨b,hb⟩ := Nat.prime_three.dvd_primorial_iff.mpr hn
    let t : ℤ := (b:ℤ)*((u i + v j : ℕ):ℤ)
    have y : ((val n i j : ℕ):ℤ)=1+9*t := by
      unfold val scale; rw [hb]; push_cast; dsimp [t]; ring
    obtain ⟨a,ha⟩ := SixGapSharpness.cube_of_mod_27 (u:=(val n i j : ℤ)) (a:=1+3*t)
      (by omega) (by rw [y]; exact ⟨t^2+t^3,by ring⟩)
    exact ⟨a,by simpa using ha⟩
  · have no : ¬(p:ℤ) ∣ 3 := by
      intro pd
      exact e ((Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_three).mp (by exact_mod_cast pd))
    have dv : p ∣ scale n * (u i + v j) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pr.out.dvd_primorial_iff.mpr pn) 3) _
    obtain ⟨a,ha⟩ := SixGapSharpness.cube_of_mod_p (p:=p) (u:=(val n i j : ℤ)) (a:=1)
      (by simpa using no) (by
        unfold val
        push_cast
        simpa using dvd_neg.mpr (by exact_mod_cast dv : (p:ℤ) ∣ (scale n:ℤ)*((u i:ℤ)+(v j:ℤ))))
    exact ⟨a,by simpa using ha⟩

#print axioms cubeFree_product
#print axioms twists_free
#print axioms grid_shape
#print axioms shared_gaps
#print axioms common_primes
#print axioms local_roots

end OMA.SemiMagicCubes.WholeSquareIntegralTwistLocal
