import Scale133GenusTwo8192Intermediate
import Scale133GenusTwo8192Result
import Scale133GenusTwo8192P16927Saturation
import Scale133GenusTwo8192P49297Saturation

/-! Local classification and realization at every level from 128 through 8192. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

/-- All two-place lifts over 16927 at every divisor between 128 and 512. -/
theorem local_levels16927 {m a b c w i j : ℕ} (h₁ : 128∣m) (h₂ : m∣512) (hm : 1 < m)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) (hi : i < m) (hj : j < m)
    (old : Common128 a b c w (i%128) (j%128)) (localRep : D16927.RepAt m a b c w i j) :
    Three i j :=
  Place.classes_between valid16927 saturated16927 h₁ h₂ hm bg cg hi hj localRep
    (row_classes128 bg cg (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide)) old.1 old.2.2)

/-- All two-place lifts over 49297 at every divisor between 512 and 8192. -/
theorem local_levels49297 {m a b c w i j : ℕ} (h₁ : 512∣m) (h₂ : m∣8192) (hm : 1 < m)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) (hi : i < m) (hj : j < m)
    (old : Common512 a b c w (i%512) (j%512)) (localRep : D49297.RepAt m a b c w i j) :
    Three i j :=
  Place.classes_between valid49297 saturated49297 h₁ h₂ hm bg cg hi hj localRep
    (row_classes512 bg cg (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide)) old)

/-- These local representations reduce at every divisor of the checked level. -/
theorem restrict_rep {p m a b c w i j : ℕ} [Fact p.Prime] {D : Place p} (d : m∣D.modulus)
    (r : D.Rep a b c w i j) : D.RepAt m a b c w (i%m) (j%m) := by
  intro t ht
  obtain ⟨R,A,B,Q,x,y,z,e⟩ := r t ht
  obtain ⟨T,eq⟩ := reduce_rep d e
  exact ⟨R,A,B,T,x,y,z,eq⟩

/-- All three marks occur at both prime reductions at every common divisor.
The projective row supplies the origin branch. -/
theorem marked_at {p m : ℕ} [Fact p.Prime] {D : Place p} (hm : 1 < m) (d : m∣D.modulus)
    (r : D.AllMarked) : D.RepAt m 1 1 1 0 0 0 ∧ D.RepAt m 24 55 206 1 1 0 ∧
      D.RepAt m 115 178 619 3 0 1 := by
  obtain ⟨o,a,b⟩ := r
  exact ⟨by simpa using restrict_rep d o,
    by simpa [Nat.mod_eq_of_lt hm] using restrict_rep d a,
    by simpa [Nat.mod_eq_of_lt hm] using restrict_rep d b⟩

#print axioms marked_at

#print axioms local_levels16927
#print axioms local_levels49297

end OMA.SemiMagicCubes.Scale133Local.High
