import WholeSquareOuterSlopeGalois
import SlopeQuarticEffectiveJacobian

/-! The full symmetric corner action and equality of marked point labels. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymGraph

theorem equal_or_injective {I A : Type*} [DecidableEq I] (f : I → A)
    (inv : ∀ (σ : Equiv.Perm I) (x y : I), f x=f y → f (σ x)=f (σ y)) :
    (∀ x y, f x=f y) ∨ Function.Injective f := by
  classical
  by_cases inj : Function.Injective f
  · exact Or.inr inj
  left
  simp only [Function.Injective,not_forall] at inj
  obtain ⟨a,b,eq,ne⟩ := inj
  intro x y
  by_cases xy : x=y
  · rw [xy]
  let p := Equiv.swap a x
  have px : p a=x := Equiv.swap_apply_left a x
  have nx : p b≠x := fun h => ne (p.injective (px.trans h.symm))
  let q := Equiv.swap (p b) y
  have qx : q x=x := Equiv.swap_apply_of_ne_of_ne nx.symm xy
  have qy : q (p b)=y := Equiv.swap_apply_left (p b) y
  simpa only [Equiv.trans_apply,px,qx,qy] using inv (p.trans q) a b eq

def matched {I A B : Type*} (h : I→A) (v : I→B) : Set (A×B) :=
  Set.range fun i => (h i,v i)

theorem graph_fibers {I A B : Type*} (h : I→A) (v : I→B)
    (hi : Function.Injective h) (vi : Function.Injective v) :
    (∀ x y z, (x,y)∈matched h v → (x,z)∈matched h v → y=z) ∧
    (∀ x y z, (y,x)∈matched h v → (z,x)∈matched h v → y=z) := by
  constructor
  · rintro x y z ⟨i,e⟩ ⟨j,f⟩
    have ij := hi ((congrArg Prod.fst e).trans (congrArg Prod.fst f).symm)
    subst j
    exact (congrArg Prod.snd e).symm.trans (congrArg Prod.snd f)
  · rintro x y z ⟨i,e⟩ ⟨j,f⟩
    have ij := vi ((congrArg Prod.snd e).trans (congrArg Prod.snd f).symm)
    subst j
    exact (congrArg Prod.fst e).symm.trans (congrArg Prod.fst f)

/-- A hyperelliptic conjugacy of P+σQ and Q+σP forces P to be fixed.
This covers the degree-two exceptional branch of the Abel–Prym argument. -/
theorem hyperelliptic_cycle {X : Type*} (σ j : X→X)
    (cube : ∀ x, σ (σ (σ x))=x) (invol : ∀ x, j (j x)=x)
    (comm : ∀ x, j (σ x)=σ (j x)) {P Q : X}
    (p : j P=σ Q) (q : j Q=σ P) : σ P=P := by
  have two : P=σ (σ P) := (invol P).symm.trans ((congrArg j p).trans ((comm Q).trans (congrArg σ q)))
  exact (congrArg σ two).trans (cube P)

theorem centre_relabel {F : Type*} [Field F] {u v x y e : F}
    (uv : v≠u) (xy : y≠x) :
    u+(v-u)*((e-u)/(v-u))=e ∧ x+(y-x)*((e-x)/(y-x))=e := by
  constructor <;> field_simp [sub_ne_zero.mpr uv,sub_ne_zero.mpr xy] <;> ring

/-- A torsion relation in a common target, when the images have finite
intersection of exponent m, makes each summand torsion. -/
theorem finite_intersection_relation {A : Type*} [AddCommGroup A] (H V : AddSubgroup A)
    {x y : A} (hx : x∈H) (hy : y∈V) (m n : ℕ)
    (exponent : ∀ z ∈ H ⊓ V, m • z=0) (relation : n • (x+y)=0) :
    (m*n) • x=0 ∧ (m*n) • y=0 := by
  rw [nsmul_add] at relation
  have eq := eq_neg_of_add_eq_zero_left relation
  have vx : n • x ∈ V := eq ▸ V.neg_mem (V.nsmul_mem hy n)
  have zero := exponent (n • x) ⟨H.nsmul_mem hx n,vx⟩
  have combined : m • (n • x)+m • (n • y)=0 := by rw [←nsmul_add,relation,nsmul_zero]
  rw [zero,zero_add] at combined
  rw [Nat.mul_comm m n, mul_nsmul, mul_nsmul]
  exact ⟨zero,combined⟩

#print axioms finite_intersection_relation
#print axioms hyperelliptic_cycle
#print axioms centre_relabel
#print axioms equal_or_injective
#print axioms graph_fibers
end OMA.SemiMagicCubes.WholeSquarePrymGraph

