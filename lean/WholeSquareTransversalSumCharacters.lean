import WholeSquareTransversalSumIncidence

/-! Distinct pairs carry distinct characters under independent multiplication
of the nine roots by cube roots of unity. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum

private def flip {K : Type*} [One K] (ζ : K) (u w : Cell) := if w=u then ζ else 1

private def form {K : Type*} [Field K] (c : Edge → K) (θ : Cell → K) :=
  ∑ e, c e*(θ (left e)*θ (right e))

theorem pair_character {K : Type*} [Field K] (z θ : Cell → K) (one : ∀ w, θ w^3=1) (e : Edge) :
    edgeX (fun w => θ w*z w) e=edgeX z e*(θ (left e)*θ (right e)) := by
  simp only [edgeX,tripX,mul_pow,one,one_mul]; ring

theorem same_surface {K : Type*} [Field K] (z θ : Cell → K) (one : ∀ w, θ w^3=1) (S : K) :
    Common (fun w => (θ w*z w)^3) S ↔ Common (fun w => z w^3) S := by
  simp only [mul_pow,one,one_mul]

private theorem mixed_difference {K : Type*} [Field K] (c : Edge → K) (ζ : K) (t : Edge) :
    form c (fun w => flip ζ (left t) w*flip ζ (right t) w)-
    form c (flip ζ (left t))-form c (flip ζ (right t))+form c (fun _ => 1)=
    (ζ-1)^2*c t := by
  have ends : ∀ e : Edge, left e≠right e := by decide
  have miss : ∀ t e : Edge, e≠t →
      (left e≠left t ∧ right e≠left t) ∨ (left e≠right t ∧ right e≠right t) := by decide
  let A := flip ζ (left t)
  let B := flip ζ (right t)
  have summand (e : Edge) : c e*((A (left e)*B (left e))*(A (right e)*B (right e)))-
      c e*(A (left e)*A (right e))-c e*(B (left e)*B (right e))+c e=
      if e=t then (ζ-1)^2*c t else 0 := by
    by_cases same : e=t
    · subst e; simp [A,B,flip,ends t,(ends t).symm]; ring
    · rw [if_neg same]
      rcases miss t e same with ⟨l,r⟩|⟨l,r⟩
      · simp only [A,flip,if_neg l,if_neg r,one_mul,mul_one]; ring
      · simp only [B,flip,if_neg l,if_neg r,mul_one]; ring
  have q := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => summand e)
  simpa only [form,Finset.sum_add_distrib,Finset.sum_sub_distrib,A,B,one_mul,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using q

/-- At one fixed set of cube values, even arbitrary coefficients constant on
the phase orbit cannot produce a nonzero constant linear relation among the
eighteen unweighted abscissas. -/
theorem phase_rigidity {K : Type*} [Field K] {ζ C : K} (ζ3 : ζ^3=1) (ζ1 : ζ≠1)
    (z : Cell → K) (c : Edge → K)
    (constant : ∀ θ : Cell → K, (∀ v, θ v^3=1) →
      (∑ e, c e*edgeX (fun w => θ w*z w) e)=C) (e : Edge) :
    c e*edgeX z e=0 := by
  let m (e : Edge) := c e*edgeX z e
  have fc (θ : Cell → K) (h : ∀ v, θ v^3=1) : form m θ=C := by
    simpa only [form,m,pair_character z θ h,mul_assoc] using constant θ h
  have hflip (u w : Cell) : (flip ζ u w)^3=1 := by by_cases h : w=u <;> simp [flip,h,ζ3]
  have q := mixed_difference m ζ e
  rw [fc _ (fun w => by rw [mul_pow,hflip,hflip,one_mul]),fc _ (hflip _),
      fc _ (hflip _),fc _ (fun _ => one_pow _)] at q
  exact (mul_eq_zero.mp (show (ζ-1)^2*m e=0 by linear_combination -q)).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr ζ1))

#print axioms pair_character
#print axioms same_surface
#print axioms phase_rigidity

end OMA.SemiMagicCubes.WholeSquareTransversalSum
