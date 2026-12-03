import Mathlib

namespace OMA.SemiMagicCubes.WholeSquareNonneutral

/-! Additive notation for the multiplicative group of the function field.
Here 3 • g is a cube, and root-of-unity factors are the 3-torsion. -/
variable {G : Type*} [AddCommGroup G]

theorem commuting_cube_root (s t : G →+ G) (comm : ∀ g, s (t g)=t (s g))
    (sf : ∀ g, 3 • g=0 → s g=g) (tf : ∀ g, 3 • g=0 → t g=g)
    {f a b c g : G} (hs : s f=f+3 • a) (ht : t f=f+3 • b)
    (sc : s c=c) (tc : t c=c) (root : f=c+3 • g) :
    t a + b = s b + a := by
  rw [root,map_add,map_nsmul,sc] at hs
  rw [root,map_add,map_nsmul,tc] at ht
  have ea : 3 • (s g-g-a)=0 := by
    rw [nsmul_sub,nsmul_sub]
    abel_nf at hs ⊢
    grind
  have eb : 3 • (t g-g-b)=0 := by
    rw [nsmul_sub,nsmul_sub]
    abel_nf at ht ⊢
    grind
  have f1 := sf _ eb
  have f2 := tf _ ea
  simp only [map_sub] at f1 f2
  rw [comm] at f1
  linear_combination (norm := abel) f1 - f2

/-- Each pair of deck rotations detects exactly one exponent, even modulo arbitrary constants. -/
theorem separated_characters {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → G) (w : G) (period : ∀ n : ℕ, n • w=0 → 3∣n)
    (s t : I → G →+ G) (a b : I → I → G)
    (comm : ∀ i g, s i (t i g)=t i (s i g))
    (sf : ∀ i g, 3 • g=0 → s i g=g) (tf : ∀ i g, 3 • g=0 → t i g=g)
    (sx : ∀ i j, s i (x j)=x j+3 • a i j) (tx : ∀ i j, t i (x j)=x j+3 • b i j)
    (test : ∀ i j, t i (a i j)+b i j-(s i (b i j)+a i j) = if i=j then w else 0)
    (m : I → ℕ) {c g : G} (sc : ∀ i, s i c=c) (tc : ∀ i, t i c=c)
    (root : ∑ j, m j • x j = c+3 • g) : ∀ i, 3∣m i := by
  intro i
  have transform (σ : G →+ G) (v : I → G) (h : ∀ j, σ (x j)=x j+3 • v j) :
      σ (∑ j, m j • x j) = (∑ j, m j • x j)+3 • ∑ j, m j • v j := by
    simp only [map_sum,map_nsmul,h,nsmul_add,Finset.sum_add_distrib,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm (m j) 3 (v j)
  have h := commuting_cube_root (s i) (t i) (comm i) (sf i) (tf i)
    (transform (s i) (a i) (sx i)) (transform (t i) (b i) (tx i)) (sc i) (tc i) root
  have z : ∑ j, m j • (t i (a i j)+b i j-(s i (b i j)+a i j))=0 := by
    simpa only [map_sum,map_nsmul,nsmul_sub,nsmul_add,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,sub_eq_zero] using h
  apply period
  simpa [test] using z

/-- Valuations also detect a ramified product relative to any family of unit classes. -/
theorem private_divisors {I : Type*} [Fintype I] [DecidableEq I] (v : I → G →+ ℤ)
    (f : I → G) (test : ∀ i j, v i (f j)=if i=j then 1 else 0)
    (m : I → ℕ) {w g : G} (unit : ∀ i, v i w=0) (root : ∑ j, m j • f j=w+3 • g) :
    ∀ i, 3 ∣ m i := by
  intro i
  have h := congrArg (v i) root
  simp [map_sum,map_nsmul,test,unit] at h
  omega

#print axioms commuting_cube_root
#print axioms separated_characters
#print axioms private_divisors
end OMA.SemiMagicCubes.WholeSquareNonneutral
