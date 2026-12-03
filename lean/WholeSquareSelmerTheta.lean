import Mathlib

/-! Half the hyperelliptic antidiagonal is a theta torsor. The finite proofs
classify the possible stabilized cuts of the six branch points. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerTheta

def digit (a j : ℕ) := a/2^j%2
def flip (g j : ℕ) := 2*(j/2)+(j%2+digit g (j/2))%2
def count (c n : ℕ) := ((List.range n).map (digit c)).sum
def same (c g n : ℕ) := (List.range n).all fun j => digit c (flip g j)==digit c j
def other (c g n : ℕ) := (List.range n).all fun j => digit c (flip g j)!=digit c j
def stable (c g n : ℕ) := same c g n || other c g n
def unsplit (c n : ℕ) := (List.range n).all fun i => digit c (2*i)==digit c (2*i+1)

/-- An invariant partition into triples fixes one of the pairs pointwise, or
every branch-pair character is the same. -/
theorem theta_cuts : ∀ c : Fin 64, count c 6=3 →
    (∃ i : Fin 3, ∀ g : Fin 8, stable c g 6=true → digit g i=0) ∨
    (∀ g : Fin 8, stable c g 6=true → digit g 0=digit g 1 ∧ digit g 1=digit g 2) := by
  decide +kernel

/-- All three equal characters really preserve the alternating triple. -/
theorem equal_cut : count 21 6=3 ∧ ∀ g : Fin 8,
    digit g 0=digit g 1 → digit g 1=digit g 2 → stable 21 g 6=true := by decide +kernel

/-- Frobenius alone always stabilizes a singleton or an odd triple cut.
Thus all unramified local half tests can pass without a global half. -/
theorem cyclic_half : ∀ g : Fin 8, ∃ c : Fin 64,
    (count c 6=1 ∨ count c 6=3) ∧ stable c g 6=true := by decide +kernel

/-- In genus two, a stable even-subset class outside the pair span forces a
split branch pair. In genus one the full group fixes only the pair span. -/
theorem rational_two_torsion :
    (∀ c : Fin 64, count c 6%2=0 → unsplit c 3=false →
      ∃ i : Fin 3, ∀ g : Fin 8, stable c g 6=true → digit g i=0) ∧
    (∀ c : Fin 16, count c 4%2=0 → (∀ g : Fin 4, stable c g 4=true) → unsplit c 2=true) := by
  decide +kernel

/-- Tensoring a half of 2P-F with -P gives a square root of the degree-two
fiber class, and conversely. This is valid in the full group of line bundles. -/
theorem theta_half {A : Type*} [AddCommGroup A] (p f : A) :
    (∃ x, 2 • x=2 • p-f) ↔ ∃ z, 2 • z=f := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨p-x,by rw [nsmul_sub,h]; abel⟩
  · rintro ⟨x,h⟩
    exact ⟨p-x,by rw [nsmul_sub,h]⟩

/-- The paired classes are seen by real component signs, whereas the
antidiagonal is real-divisible. This removes every torsion alternative. -/
theorem modulo_torsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (realSign : A →+ B) (sign_two : ∀ b : B, 2 • b=0)
    (detect : ∀ t : A, 2 • t=0 → realSign t=0 → t=0)
    {q : A} (inKernel : realSign q=0) (no_half : ¬∃ x, 2 • x=q) :
    ¬ ∃ (x t : A) (m : ℕ), 0 < m ∧ m • t=0 ∧ q=2 • x+t := by
  rintro ⟨x,t,m,mp,mt,eq⟩
  have ts : realSign t=0 := by simpa [eq,sign_two] using inKernel
  have halve_even (n : ℕ) (h : (n+n) • t=0) : n • t=0 := by
    apply detect
    · simpa only [two_nsmul,add_nsmul] using h
    · simp [ts]
  have odd_or_smaller : ∀ d : ℕ, 0<d → d • t=0 → ∃ z, 2 • z=t := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro dp dt
      rcases Nat.even_or_odd d with ⟨k,hk⟩|⟨k,hk⟩
      · exact ih k (by omega) (by omega) (halve_even k (by simpa [hk] using dt))
      · refine ⟨-(k • t),?_⟩
        have h : (k • t+k • t)+t=0 := by
          simpa only [hk,add_nsmul,one_nsmul,two_mul] using dt
        calc
          2 • -(k • t) = -(k • t+k • t) := by abel
          _ = t := neg_eq_of_add_eq_zero_right h
  obtain ⟨y,hy⟩ := odd_or_smaller m mp mt
  exact no_half ⟨x+y,by rw [nsmul_add,hy,←eq]⟩

#print axioms theta_cuts
#print axioms equal_cut
#print axioms cyclic_half
#print axioms rational_two_torsion
#print axioms theta_half
#print axioms modulo_torsion
end OMA.SemiMagicCubes.WholeSquareSelmerTheta
