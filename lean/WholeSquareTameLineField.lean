import WholeSquareLineDefectProfiles

/-! Arithmetic of the tame support of the six ordered Fermat lines. -/
namespace OMA.SemiMagicCubes.WholeSquareTameLineField

open WholeSquareLineDefectProfiles (I Profile Matrix lines transpose)

def retained (depth : ℕ) (charged : Bool) : Bool := (depth % 2 == 1) || charged

theorem retained_digit (n : ℕ) (b : Bool) : retained n b = retained (n % 6) b := by
  have h : n % 6 % 2 = n % 2 := by omega
  simp [retained,h]

theorem charged_even_digit {u v w k : ℕ}
    (norm : u+v=3*w) (same : u=v → u ≤ k) (different : u≠v → min u v = k)
    (nonzero : u % 3 ≠ 0) : (2*k) % 6 = 2 ∨ (2*k) % 6 = 4 := by
  have hk := ((WholeSquareLineDefectProfiles.split_test norm same different).mp nonzero).1
  omega

theorem even_uncharged (n : ℕ) (h : n % 2 = 0) : retained n false = false := by
  simp [retained,h]

theorem odd_retained (n : ℕ) (h : n % 2 = 1) (b : Bool) : retained n b = true := by
  simp [retained,h]

/-- In degree three, one representative for each orbit is its least
element among the point and its first two iterates. -/
def orbitCodim (f : I → I) : ℕ :=
  3-((List.finRange 3).filter fun i => decide (i ≤ f i ∧ i ≤ f (f i))).length

private def triple (a b c : I) : I → I := ![a,b,c]

theorem cubic_codim :
    ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      orbitCodim (triple a b c) =
        if a=0 ∧ b=1 ∧ c=2 then 0
        else if a=0 ∨ b=1 ∨ c=2 then 1 else 2 := by
  decide +kernel

theorem six_cubic_cost (M : Matrix) (h : Profile M) :
    2*(lines M+lines (transpose M)) = 0 ∨
    2*(lines M+lines (transpose M)) = 8 ∨
    2*(lines M+lines (transpose M)) = 12 := by
  rcases h with ⟨_,hr,hc,_,_⟩ | ⟨_,hr,hc,_,_⟩ | ⟨_,hr,hc,_,_⟩ <;> simp [hr,hc]

theorem rank_one_active_kind {scalene active : ℕ} (five : 5 ≤ scalene)
    (active_all : active = scalene) (profile : active=4 ∨ active=6) :
    active=6 ∧ scalene=6 := by omega

/-- The sixth power of the tame part of the splitting-field discriminant. -/
def tamePower (n O R : ℕ) : ℕ := O^(3*n)*R^(4*n)

theorem support_lower {n O R : ℕ} (r : 1 ≤ R) :
    (O*R)^(3*n) ≤ tamePower n O R := by
  unfold tamePower
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right r (by omega))

theorem support_upper {n O R : ℕ} (o : 1 ≤ O) :
    tamePower n O R ≤ (O*R)^(4*n) := by
  unfold tamePower
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right o (by omega))

theorem raw_budget {n O R D : ℕ} (h : O*R^2 ≤ D) :
    tamePower n O R * R^(2*n) ≤ D^(3*n) := by
  unfold tamePower
  rw [mul_assoc, ← pow_add, show 4*n+2*n = 2*(3*n) by omega, pow_mul R 2 (3*n),
    ← mul_pow]
  exact Nat.pow_le_pow_left h _

/-- In the single-zero boundary chart, the two nonzero pair products
separate linearly while the first product is proportional to the pivot. -/
theorem single_zero_direction {K : Type*} [CommRing K] (a b v w : K) :
    let d := (1-b)*v+w
    b*d-(1-a-b)*(v-d) = (1-a)*w+a*b*v := by
  dsimp
  ring

#print axioms retained_digit
#print axioms charged_even_digit
#print axioms even_uncharged
#print axioms odd_retained
#print axioms cubic_codim
#print axioms six_cubic_cost
#print axioms rank_one_active_kind
#print axioms support_lower
#print axioms support_upper
#print axioms raw_budget
#print axioms single_zero_direction

end OMA.SemiMagicCubes.WholeSquareTameLineField
