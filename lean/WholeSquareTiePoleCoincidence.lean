import Mathlib

/-! The group-theoretic part of the pole analysis for rational elliptic lines.
The group is the group of geometric points, and the subgroup is the rational
points. The nontorsion input for the difference of the two conjugate poles
is supplied by the nonzero CM isogeny in the geometric argument. -/
namespace OMA.SemiMagicCubes.WholeSquareTiePoleCoincidence

variable {A : Type*} [AddCommGroup A]

/-- If the conjugate difference is nontorsion, any subgroup fixed by
conjugation has no nonzero multiple of the marked pole. -/
theorem nonreal_multiples (Q : AddSubgroup A) (conj : A →+ A) (P : A)
    (fixed : ∀ x ∈ Q, conj x = x)
    (diff : ∀ n : ℤ, n ≠ 0 → n • (conj P - P) ≠ 0)
    {n : ℤ} (rational : n • P ∈ Q) : n = 0 := by
  by_contra nz
  apply diff n nz
  rw [smul_sub, ← map_zsmul, fixed _ rational, sub_self]


/-- The same independence holds after allowing a torsion translation. -/
theorem nonreal_multiples_mod_torsion (Q : AddSubgroup A) (conj : A →+ A)
    {P T : A} (fixed : ∀ x ∈ Q, conj x = x)
    (diff : ∀ n : ℤ, n ≠ 0 → n • (conj P - P) ≠ 0)
    {n k : ℤ} (kn : k ≠ 0) (tk : k • T = 0)
    (rational : n • P - T ∈ Q) : n = 0 := by
  have h := Q.zsmul_mem rational k
  rw [smul_sub, tk, sub_zero, smul_smul] at h
  exact (mul_eq_zero.mp (nonreal_multiples Q conj P fixed diff h)).resolve_left kn

/-- Eliminating the parameter of two integer-multiplication maps with
rational translations gives a rational linear combination of their values. -/
theorem pole_relation (Q : AddSubgroup A) {m n : ℤ} {X R S : A}
    (r : R ∈ Q) (s : S ∈ Q) :
    n • (m • X + R) - m • (n • X + S) ∈ Q := by
  rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm n m,
    show ∀ a b c : A, a + b - (a + c) = b - c by intros; abel]
  exact Q.sub_mem (Q.zsmul_mem r n) (Q.zsmul_mem s m)

/-- A moving map coinciding with a nonreal pole of another map is either
the same map or its reflection through the sum of the conjugate poles.
Constant maps in the physical chamber are regular and are handled
separately in the geometric argument. -/
theorem coincident_poles (Q : AddSubgroup A) {B P X R S : A} {m n : ℤ}
    (base : B ∈ Q) (r : R ∈ Q) (s : S ∈ Q)
    (free : ∀ k : ℤ, k • P ∈ Q → k = 0) (move : n ≠ 0)
    (atP : m • X + R = P)
    (other : n • X + S = B ∨ n • X + S = P ∨ n • X + S = -B - P) :
    (n = m ∧ S = R) ∨ (n = -m ∧ S = -B - R) := by
  have rel := pole_relation Q r s (X := X) (m := m) (n := n)
  rw [atP] at rel
  rcases other with old | same | reflected
  · rw [old] at rel
    have mem : n • P ∈ Q := by
      simpa only [sub_add_cancel] using Q.add_mem rel (Q.zsmul_mem base m)
    exact (move (free n mem)).elim
  · rw [same] at rel
    have hsub : (n-m) • P = n • P - m • P := by
      simp only [sub_eq_add_neg, add_zsmul, neg_zsmul]
    rw [← hsub] at rel
    have e : n = m := sub_eq_zero.mp (free _ rel)
    have h := same.trans atP.symm
    rw [e] at h
    exact Or.inl ⟨e, add_left_cancel h⟩
  · rw [reflected] at rel
    have e : (n + m) • P + m • B = n • P - m • (-B - P) := by
      simp only [add_zsmul, smul_sub, smul_neg]
      abel
    rw [← e] at rel
    have mem : (n + m) • P ∈ Q := by
      simpa only [add_sub_cancel_right] using Q.sub_mem rel (Q.zsmul_mem base m)
    have z : n + m = 0 := free _ mem
    have nm : n = -m := eq_neg_of_add_eq_zero_left z
    have h : R + S = -B := calc
      _ = (m • X + R) + ((-m) • X + S) := by rw [neg_zsmul]; abel
      _ = P + (-B - P) := by rw [atP, ← nm, reflected]
      _ = -B := by abel
    exact Or.inr ⟨nm, eq_sub_of_add_eq (by simpa only [add_comm] using h)⟩

/-- Coincidence at the marked pole determines the identity of the two
maps on the whole elliptic line. -/
theorem coincident_maps (Q : AddSubgroup A) {B P X R S : A} {m n : ℤ}
    (base : B ∈ Q) (r : R ∈ Q) (s : S ∈ Q)
    (free : ∀ k : ℤ, k • P ∈ Q → k = 0) (move : n ≠ 0)
    (atP : m • X + R = P)
    (other : n • X + S = B ∨ n • X + S = P ∨ n • X + S = -B - P) :
    (∀ Y : A, n • Y + S = m • Y + R) ∨
      (∀ Y : A, n • Y + S = -B - (m • Y + R)) := by
  rcases coincident_poles Q base r s free move atP other with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl fun Y => by rw [a,b]
  · exact Or.inr fun Y => by rw [a,b,neg_zsmul]; abel

#print axioms nonreal_multiples
#print axioms nonreal_multiples_mod_torsion
#print axioms pole_relation
#print axioms coincident_poles
#print axioms coincident_maps
end OMA.SemiMagicCubes.WholeSquareTiePoleCoincidence
