import WholeSquareArrangementLines

/-! Numerical and finite parts of the unramified elliptic value-curve test. -/
namespace OMA.SemiMagicCubes.WholeSquareEllipticUnramified

open scoped BigOperators

private def action (a b c d : ZMod 3) (p : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (a*p.1+b*p.2,c*p.1+d*p.2)

private def involutive (a b c d : ZMod 3) : Prop :=
  ∀ p, action a b c d (action a b c d p) = p

private instance (a b c d : ZMod 3) : Decidable (involutive a b c d) := by
  unfold involutive
  infer_instance

/-- A determinant-minus-one involution on geometric 3-torsion has
exactly three fixed points. -/
theorem real_torsion_card : ∀ a b c d : ZMod 3,
    a*d-b*c = -1 → involutive a b c d →
    (Finset.univ.filter fun p => action a b c d p = p).card = 3 := by
  decide +kernel

/-- For a genus-one pencil of degree d, each marked fibre of cardinality
n has cost d-n. Divisibility of all its multiplicities by three forces n ≤ d/3. -/
theorem pencil_at_most_three {d k : ℕ} (dp : 0 < d) (n : Fin k → ℕ)
    (contact : ∀ i, 3*n i ≤ d) (budget : ∑ i, (d-n i) ≤ 2*d) :
    k ≤ 3 := by
  have one (i) : 2*d ≤ 3*(d-n i) := by
    have h := contact i
    omega
  have sumk : k*(2*d) ≤ ∑ i, 3*(d-n i) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  have sumR : (∑ i, 3*(d-n i)) ≤ 3*(2*d) := by
    simpa only [Finset.mul_sum] using Nat.mul_le_mul_left 3 budget
  exact Nat.le_of_mul_le_mul_right (sumk.trans sumR) (by omega)

/-- Three marked fibres use the whole budget, with each point of those
fibres of multiplicity exactly three when the multiplicities are multiples of three. -/
theorem pencil_three_saturates {d : ℕ} (n : Fin 3 → ℕ)
    (contact : ∀ i, 3*n i ≤ d) (budget : ∑ i, (d-n i) ≤ 2*d) :
    (∀ i, 3*n i = d) ∧ (∑ i, (d-n i)) = 2*d := by
  have h0 := contact 0
  have h1 := contact 1
  have h2 := contact 2
  simp only [Fin.sum_univ_three] at budget ⊢
  constructor
  · have e0 : 3*n 0=d := by omega
    have e1 : 3*n 1=d := by omega
    have e2 : 3*n 2=d := by omega
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  · omega

/-- The excluded real root plane implies root degree at least four.
Here n is the value degree divided by three. -/
theorem surviving_degrees {n e d : ℕ} (n2 : 2 ≤ n) (d4 : 4 ≤ d)
    (deck : e=1 ∨ e=3) (pullback : 3*d=e*(3*n)) :
    (e=1 ∧ 4≤n ∧ d=n) ∨ (e=3 ∧ 2≤n ∧ d=3*n) := by
  rcases deck with rfl | rfl
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · exact Or.inr ⟨rfl, n2, by omega⟩

/-- No support of degree two is stable under a fixed-point-free
order-three translation. The two support points may coincide. -/
theorem orbit_escapes_pair {X : Type*} (T : X → X)
    (free : ∀ x, T x ≠ x) (order : ∀ x, T (T (T x))=x) (p q : X)
    (hp : T p=p ∨ T p=q) (hq : T q=p ∨ T q=q) : False := by
  have t := hp.resolve_left (free p)
  have s := hq.resolve_right (free q)
  have o := order p
  rw [t,s,t] at o
  exact free p (t.trans o)

abbrev I := Fin 3

def countInRectangle (color : I → I → I) (c i k j l : I) : ℕ :=
  (if color i j=c then 1 else 0) + (if color i l=c then 1 else 0) +
  (if color k j=c then 1 else 0) + (if color k l=c then 1 else 0)

def atMostTwo (color : I → I → I) : Prop :=
  ∀ c i k j l, i ≠ k → j ≠ l → countInRectangle color c i k j l ≤ 2

private theorem repetition :
    ∀ a b c z : I, a ≠ z → b ≠ z → c ≠ z → a=b ∨ a=c ∨ b=c := by
  decide +kernel

private theorem unique_remaining :
    ∀ a b c z : I, c ≠ z → a ≠ z → b ≠ z → a ≠ c → b ≠ c → a=b := by
  decide +kernel

/-- If every rectangle uses a class at most twice, then all three classes
occur in the 3×3 table. -/
theorem three_classes {color : I → I → I} (bound : atMostTwo color) :
    ∀ z, ∃ i j, color i j=z := by
  intro z
  by_contra! miss
  have rep := repetition (color 0 0) (color 1 0) (color 2 0) z
    (miss 0 0) (miss 1 0) (miss 2 0)
  obtain ⟨i,k,ik,eq⟩ : ∃ i k : I, i ≠ k ∧ color i 0 = color k 0 := by
    rcases rep with h | h | h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩
  let a := color i 0
  have other (j : I) (jn : j ≠ 0) : color i j ≠ a ∧ color k j ≠ a := by
    have lim := bound a i k 0 j ik jn.symm
    have hi : color i 0=a := rfl
    have hk : color k 0=a := eq.symm
    unfold countInRectangle at lim
    rw [if_pos hi, if_pos hk] at lim
    constructor <;> intro h
    · simp [h] at lim
      omega
    · simp [h] at lim
  obtain ⟨h11,h21⟩ := other 1 (by decide)
  obtain ⟨h12,h22⟩ := other 2 (by decide)
  have ai : a ≠ z := miss i 0
  let b := color i 1
  have e12 : color i 2=b := unique_remaining _ _ _ _ ai (miss i 2) (miss i 1) h12 h11
  have e21 : color k 1=b := unique_remaining _ _ _ _ ai (miss k 1) (miss i 1) h21 h11
  have e22 : color k 2=b := unique_remaining _ _ _ _ ai (miss k 2) (miss i 1) h22 h11
  have lim := bound b i k 1 2 ik (by decide)
  have e11 : color i 1=b := rfl
  simp [countInRectangle,e11,e12,e21,e22] at lim

/-- Combinatorics alone leaves a realizable colour pattern. This is a
Latin square of classes, with no assertion about cube sections. -/
theorem latin_survives : atMostTwo (fun i j => i+j) := by
  unfold atMostTwo
  decide +kernel

section Tate

variable {R : Type*} [CommRing R]

/-- Evaluation in the degree-six basis of a Tate model with a point of order three. -/
def evalSix (c : Fin 6 → R) (u v : R) : R :=
  c 0+c 1*u+c 2*u^2+c 3*u^3+c 4*v+c 5*(u*v)

def neutralCoefficients (a b : R) : Fin 6 → R :=
  ![a^3,3*a^2*b,3*a*b^2,b^3,0,0]

def plusCoefficients (h k a b : R) : Fin 6 → R :=
  ![k^2*b^3,3*k*a*b^2+2*h*k*b^3,
    3*a^2*b+3*h*a*b^2+h^2*b^3,b^3,a^3+k*b^3,3*a*b^2+h*b^3]

def minusCoefficients (h k a b : R) : Fin 6 → R :=
  ![k*a^3,h*a^3,3*a^2*b,b^3,a^3-k*b^3,3*a*b^2-h*b^3]

theorem neutral_eval (a b u v : R) :
    evalSix (neutralCoefficients a b) u v=(a+b*u)^3 := by
  simp [evalSix,neutralCoefficients]
  ring

/-- The nontrivial order-three packet, after clearing the cube denominator. -/
theorem plus_eval {h k u v : R} (a b : R) (rel : v*(v+h*u+k)=u^3) :
    u^3 * evalSix (plusCoefficients h k a b) u v=v*(a*u+b*(v+h*u+k))^3 := by
  let w := v+h*u+k
  have ht : v*w=u^3 := rel
  have known : evalSix (plusCoefficients h k a b) u v =
      a^3*v+3*a^2*b*u^2+3*a*b^2*u*w+b^3*w^2 := by
    simp [evalSix,plusCoefficients,w]
    linear_combination -b^3*rel
  rw [known]
  linear_combination -(3*a^2*b*u^2+3*a*b^2*u*w+b^3*w^2)*ht

theorem minus_eval {h k u v : R} (a b : R) (rel : v*(v+h*u+k)=u^3) :
    u^3 * evalSix (minusCoefficients h k a b) u v=(v+h*u+k)*(a*u+b*v)^3 := by
  let w := v+h*u+k
  have ht : w*v=u^3 := by simpa only [w,mul_comm (v+h*u+k) v] using rel
  have known : evalSix (minusCoefficients h k a b) u v =
      a^3*w+3*a^2*b*u^2+3*a*b^2*u*v+b^3*v^2 := by
    simp [evalSix,minusCoefficients,w]
    linear_combination -b^3*rel
  rw [known]
  change u^3*(a^3*w+3*a^2*b*u^2+3*a*b^2*u*v+b^3*v^2)=w*(a*u+b*v)^3
  linear_combination -(3*a^2*b*u^2+3*a*b^2*u*v+b^3*v^2)*ht

end Tate

#print axioms real_torsion_card
#print axioms pencil_at_most_three
#print axioms pencil_three_saturates
#print axioms surviving_degrees
#print axioms orbit_escapes_pair
#print axioms three_classes
#print axioms latin_survives
#print axioms neutral_eval
#print axioms plus_eval
#print axioms minus_eval

end OMA.SemiMagicCubes.WholeSquareEllipticUnramified
