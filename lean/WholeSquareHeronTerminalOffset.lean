import WholeSquareHeronOffsetField

/-! Fixed-lift and genus constraints for the terminal Heron offset curves. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTerminalOffset

abbrev I := Fin 3
abbrev Mask := I → I → Bool

private def count (f : I → Bool) : ℕ := (f 0).toNat + (f 1).toNat + (f 2).toNat

private def EvenLines (p : Mask) : Prop :=
  (∀ i, count (p i) % 2 = 0) ∧ (∀ j, count (fun i ↦ p i j) % 2 = 0)

/-- At an inversion-fixed mark the Cayley function is `-1` for a
finite mark and `1` for the origin. -/
theorem inversion_line_parity (a b c : Bool)
    (packet : (if a then (-1 : ℤ) else 1) * (if b then -1 else 1) *
      (if c then -1 else 1) = 1) :
    (a.toNat + b.toNat + c.toNat) % 2 = 0 := by
  cases a <;> cases b <;> cases c <;> first | decide | norm_num at packet

/-- An even support is empty, a four-cycle, or the complement of a matching. -/
theorem inversion_footprints : ∀ p : Mask, EvenLines p →
    (∀ i j, p i j = false) ∨
    (∃ r c : I, ∀ i j, p i j = decide (i ≠ r ∧ j ≠ c)) ∨
    ((∀ i, count (p i) = 2) ∧ (∀ j, count (fun i ↦ p i j) = 2)) := by
  unfold EvenLines
  decide +kernel

theorem inversion_fixed_count : 1 + 9 * 3^4 + 6 * 3^6 = (5104 : ℕ) := by decide

/-- The subfield cut out by the allowed scalar subgroup is fixed by
each inertia subgroup whose entire character lands in that subgroup. -/
theorem allowed_inertia_fixes_field {F L H : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [Group H]
    (χ : (L ≃ₐ[F] L) →* H) (J : Subgroup H) (inertia : Subgroup (L ≃ₐ[F] L))
    (eligible : ∀ σ ∈ inertia, χ σ ∈ J) :
    inertia ≤ (IntermediateField.fixedField (J.comap χ)).fixingSubgroup := by
  rw [IntermediateField.fixingSubgroup_fixedField]
  exact eligible

/-- In a threefold in a five-dimensional coset at most two strict
packet increases are possible. Given a first packet of rank two,
any distinct contributing packet must have rank three and join to five. -/
theorem fivefold_second_packet {a b : ℕ} (aPositive : 0 < a) (aCap : a ≤ 3)
    (bCap : b ≤ 3) (reach : 5 ≤ a + b) :
    2 ≤ a ∧ (a = 2 → b = 3 ∧ a + b = 5) := by omega

/-- Invariance of quotient differentials and the nontrivial scalar
eigenspace from the ambient span give this genus budget. -/
theorem elliptic_quotient_genus_floor {g r : ℕ} (span : 2 ≤ r)
    (nontrivialEigenspace : 1 + r ≤ g) : 3 ≤ g := by omega

/-- Genus at most one with a genus-at-least-two source requires ramification. -/
theorem low_genus_needs_ramification {g b m R : ℕ} (source : 2 ≤ g) (base : b ≤ 1)
    (hurwitz : 2*g + 2*m = 2 + 2*m*b + R) : 0 < R := by
  interval_cases b <;> omega

/-- A cyclic elliptic quotient by a nontrivial scalar has genus zero
once its fixed-point count gives positive ramification. -/
theorem elliptic_scalar_base_genus {b m R : ℕ} (ramified : 0 < R) (hurwitz : 2 + 2*m = 2 + 2*m*b + R) :
    b = 0 := by
  by_contra hb
  have large : 2*m ≤ 2*m*b := by
    simpa using Nat.mul_le_mul_left (2*m) (show 1 ≤ b by omega)
  omega

/-- The nonzero constant term in a transverse packet derivative is
incompatible with independent cubic-character components. -/
theorem derivative_constant_contradiction {F L : Type*} [Field F] [Field L] [Algebra F L]
    {u v : L} (independent : LinearIndependent F ![1, u, v])
    {c a b : F} (cn : c ≠ 0) (relation : c • (1 : L) + a • u + b • v = 0) :
    False := by
  have zero := (Fintype.linearIndependent_iff.mp independent) ![c, a, b]
    (by simpa [Fin.sum_univ_succ, add_assoc] using relation)
  exact cn (zero 0)

#print axioms inversion_line_parity
#print axioms inversion_footprints
#print axioms inversion_fixed_count
#print axioms allowed_inertia_fixes_field
#print axioms fivefold_second_packet
#print axioms elliptic_quotient_genus_floor
#print axioms low_genus_needs_ramification
#print axioms elliptic_scalar_base_genus
#print axioms derivative_constant_contradiction

end OMA.SemiMagicCubes.WholeSquareHeronTerminalOffset
