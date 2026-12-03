import Mathlib

namespace OMA.SemiMagicCubes.WholeSquareNonneutral

/-- At one split prime, a single potential at each marked cell gives all weighted edge digits. -/
def edgeDigit (u a b : ZMod 3) := u*(b-a)

theorem weighted_rectangle (h v a b c d : ZMod 3) :
    v*(edgeDigit h a b-edgeDigit h c d)=h*(edgeDigit v a c-edgeDigit v b d) := by
  unfold edgeDigit
  ring

def colDigit (a : Fin 3 → Fin 3 → ZMod 3) (j l : Fin 3) :=
  ∑ i, (a i l-a i j)

def rowDigit (a : Fin 3 → Fin 3 → ZMod 3) (i k : Fin 3) :=
  ∑ j, (a k j-a i j)

/-- Two triangles and one common total constrain the six normalized aggregate digits. -/
theorem sum_cosets (a : Fin 3 → Fin 3 → ZMod 3) :
    colDigit a 0 2 = colDigit a 0 1 + colDigit a 1 2 ∧
    rowDigit a 0 2 = rowDigit a 0 1 + rowDigit a 1 2 ∧
    colDigit a 0 1 + colDigit a 0 2 = rowDigit a 0 1 + rowDigit a 0 2 := by
  simp only [colDigit,rowDigit,Fin.sum_univ_three]
  constructor
  · ring
  constructor
  · ring
  · have z : (3 : ZMod 3)=0 := by decide
    linear_combination (a 0 1+a 0 2-a 1 0-a 2 0)*z

/-- There are exactly three free aggregate parameters in the unconstrained potential model. -/
theorem aggregate_parameters_attained (x y u : ZMod 3) :
    ∃ a : Fin 3 → Fin 3 → ZMod 3,
      colDigit a 0 1=x ∧ colDigit a 1 2=y ∧ rowDigit a 0 1=u := by
  refine ⟨![![0,0,0],![u,0,0],![-u,x,x+y]],?_,?_,?_⟩ <;>
    simp [colDigit,rowDigit,Fin.sum_univ_three]

/-- Abstract valuation arithmetic of a primitive local pair. The three v's are the
orders of B-A, B-ωA, B-ω²A. Their residues give the phases at a split prime. -/
theorem normalized_phase {R k : Type*} [CommRing R] [Field k] [DecidableEq k]
    (red : R →+* k) (v : R → ℤ) (unit : ∀ x, red x ≠ 0 → v x = 0)
    (w a b : R) (w1 : red w ≠ 1) (w2 : red w ^ 2 ≠ 1) (w12 : red w ≠ red w ^ 2)
    (primitive : red a ≠ 0 ∨ red b ≠ 0) :
    let n := v (b-a)+v (b-w*a)+v (b-w^2*a)
    v (b-w*a)-v (b-w^2*a) =
      if red b=red w*red a then n else if red b=red w^2*red a then -n else 0 := by
  dsimp only
  have divA {c : k} (h : red b=c*red a) : red a≠0 := by
    intro e
    rcases primitive with p | p
    · exact p e
    · exact p (by simp [e] at h; exact h)
  by_cases h : red b=red w*red a
  · rw [if_pos h]
    have a0 := divA h
    have e0 : red b≠red a := by
      exact fun he => w1 ((mul_right_cancel₀ a0) (by simpa [← h] using he : red w*red a=1*red a))
    have e2 : red b≠red w^2*red a := fun e => w12 (mul_right_cancel₀ a0 (h.symm.trans e))
    rw [unit (b-a) (by simpa [map_sub,sub_ne_zero] using e0),
      unit (b-w^2*a) (by simpa [map_sub,map_mul,map_pow,sub_ne_zero] using e2)]
    ring
  · rw [if_neg h,unit (b-w*a) (by simpa [map_sub,map_mul,sub_ne_zero] using h)]
    by_cases q : red b=red w^2*red a
    · rw [if_pos q]
      have a0 := divA q
      have e0 : red b≠red a := fun he => w2 (mul_right_cancel₀ a0 (by simpa [← q] using he : red w^2*red a=1*red a))
      rw [unit (b-a) (by simpa [map_sub,sub_ne_zero] using e0)]
      ring
    · rw [if_neg q,unit (b-w^2*a) (by simpa [map_sub,map_mul,map_pow,sub_ne_zero] using q)]
      ring

#print axioms weighted_rectangle
#print axioms sum_cosets
#print axioms aggregate_parameters_attained
#print axioms normalized_phase
end OMA.SemiMagicCubes.WholeSquareNonneutral

