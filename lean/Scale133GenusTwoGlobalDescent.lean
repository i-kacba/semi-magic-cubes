import Scale133GenusTwoGlobalKummer
import Scale133GenusTwoGlobalSupport
import Scale133GenusTwo8192Extra

/-! An arithmetic candidate set for the cubic two-descent. The
auxiliary fields and algebras can be chosen to be local completions and the
corresponding (possibly split) cubic algebras. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Scale133Local Scale133Local.High

noncomputable section

/-- A commuting diagram for a local test. The target may be a product ring;
one pair of base coordinates must work simultaneously in every factor. -/
structure Diagram where
  K : Type
  T : Type
  [fieldK : Field K]
  [ringT : CommRing T]
  f : F →+* K
  j : L →+* T
  i : K →+* T
  commutes (x : F) : i (f x)=j (ι x)

attribute [instance] Diagram.fieldK Diagram.ringT

/-- The projective infinity chart or the affine two-covering equation. -/
def Diagram.soluble (d : Diagram) (u : Lˣ) : Prop :=
  (∃ r : d.T, (d.j (u:L))=r^2) ∨ ∃ x y : d.K, ∃ r : d.T,
    y^2=rhs (d.f (k F)) x ∧ d.j (u:L)*r^2=d.i x-d.j θ

theorem point_soluble (d : Diagram) (P : G) : d.soluble (unitDelta P) := by
  cases P with
  | zero => exact Or.inl ⟨1,by change d.j 1=1^2; simp⟩
  | some x y h =>
    refine Or.inr ⟨d.f x,d.f y,1,?_,?_⟩
    · simpa only [rhs,map_pow,map_mul,map_add,map_sub,map_ofNat] using congrArg d.f (ordinate_eq h)
    · change d.j (ι x-θ)*1^2=d.i (d.f x)-d.j θ
      rw [one_pow,mul_one,map_sub,d.commutes]

/-- Classes admitting a representative with square norm, square valuations
away from the explicit bad primes, and solutions to the specified local tests. -/
def candidates {I : Type*} (tests : I → Diagram) : Set (Classes L) := {q | ∃ u : Lˣ,
  (u : Classes L)=q ∧ (∃ y : F, Algebra.norm F (u:L)=y^2) ∧
  (∀ v : Valuation L (WithZero (Multiplicative ℤ)), v (bad:L)=1 → ∃ t, v (u:L)=t^2) ∧
  ∀ i, (tests i).soluble u}

theorem kummer_mem {I : Type*} (tests : I → Diagram) (P : G ⧸ twice G) :
    (kummer P).toMul∈candidates tests := by
  obtain ⟨R,rfl⟩ := QuotientAddGroup.mk_surjective P
  exact ⟨unitDelta R,rfl,delta_norm_square R,fun v hv => delta_good_square v hv R,
    fun i => point_soluble (tests i) R⟩

def descent_embedding {I : Type*} (tests : I → Diagram) :
    (G ⧸ twice G) ↪ candidates tests where
  toFun P := ⟨(kummer P).toMul,kummer_mem tests P⟩
  inj' _ _ h := kummer_injective (congrArg Subtype.val h)

theorem upper_of_candidates {I : Type*} (tests : I → Diagram)
    (bound : Nonempty (candidates tests ↪ Fin 4)) : Nonempty ((G ⧸ twice G) ↪ Fin 4) :=
  bound.map (fun e => (descent_embedding tests).trans e)

/-- It suffices to cover the arithmetic candidates with four explicit classes.
They may repeat. No finite generation or rank assumption occurs. -/
theorem upper_of_four {I : Type*} (tests : I → Diagram) (classes : Fin 4 → Classes L)
    (cover : ∀ q ∈ candidates tests, ∃ i, classes i=q) : Nonempty ((G ⧸ twice G) ↪ Fin 4) := by
  apply upper_of_candidates tests
  classical
  let pick (q : candidates tests) := (cover q q.2).choose
  refine ⟨⟨pick,?_⟩⟩
  intro q t h
  exact Subtype.ext (((cover q q.2).choose_spec).symm.trans
    ((congrArg classes h).trans (cover t t.2).choose_spec))

theorem actual_height_of_descent {I : Type*} (tests : I → Diagram)
    (bound : Nonempty (candidates tests ↪ Fin 4))
    {R A B : G} {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (maps : AllMaps R A B a b c w) : 10^9<w :=
  height_verified_places hw bg cg newA newB (upper_of_candidates tests bound) maps

theorem actual_height183_of_descent {I : Type*} (tests : I → Diagram)
    (bound : Nonempty (candidates tests ↪ Fin 4))
    {R A B : G} {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (maps : AllMaps R A B a b c w)
    (o : Common8192 a b c w 0 0 → restO gainedPrimes∣w)
    (a' : Common8192 a b c w 1 0 → restA gainedPrimes∣Scale133GenusTwo.abscissaSeparation a b c w 103 660)
    (b' : Common8192 a b c w 0 1 → restB gainedPrimes∣Scale133GenusTwo.abscissaSeparation a b c w 1857 20470) :
    10^183<w :=
  height_after_five hw bg cg newA newB (upper_of_candidates tests bound) maps o a' b'

#print axioms actual_height183_of_descent
#print axioms point_soluble
#print axioms kummer_mem
#print axioms descent_embedding
#print axioms upper_of_candidates
#print axioms upper_of_four
#print axioms actual_height_of_descent

end
end OMA.SemiMagicCubes.Scale133Global
