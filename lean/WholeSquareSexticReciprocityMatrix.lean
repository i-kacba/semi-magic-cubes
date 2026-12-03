import Mathlib
import WholeSquareSexticIsogenyRankAudit

/-! Common global kernels of the local three-isogeny reciprocity rows. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticReciprocityMatrix

open Module

abbrev K := ZMod 3
abbrev Pair := K × K

variable {P : Type*} [Fintype P]

def dot (v : Pair) : Pair →ₗ[K] K where
  toFun w := v.1*w.1+v.2*w.2
  map_add' x y := by change _ * (_ + _) + _ * (_ + _) = _; ring
  map_smul' c w := by
    change _ * (_ * _) + _ * (_ * _) = _ * _
    simp only [RingHom.id_apply]
    ring

/-- At p the global conductor vector acquires the unramified cross
coefficients chi_q(p). The diagonal character entry is set to zero.
Transposing the coefficient array localizes the unit part of a global
valuation vector instead. -/
noncomputable def cross (chi : P → P → K) (p : P) :
    (P → Pair) →ₗ[K] Pair :=
  ∑ q, chi q p • LinearMap.proj q

/-- Test a global conductor vector against a local multiplicative pair
with valuation v and unit character coordinate u. -/
noncomputable def conductorRow (chi : P → P → K) (p : P) (v u : Pair) :
    (P → Pair) →ₗ[K] K :=
  (dot v).comp (cross chi p)-(dot u).comp (LinearMap.proj p)

/-- Test a global multiplicative vector against a local constant-kernel
pair with uniformizer value v and ramified coefficient u. -/
noncomputable def valuationRow (chi : P → P → K) (p : P) (v u : Pair) :
    (P → Pair) →ₗ[K] K :=
  (dot v).comp (LinearMap.proj p)-(dot u).comp (cross (fun q p => chi p q) p)

def globalSymbol (chi : P → P → K) (b a : P → Pair) (p : P) : K :=
  (∑ q, chi q p * dot (b p) (a q)) - ∑ q, chi p q * dot (b q) (a p)

/-- Reciprocity is a dependency of the rows, before any rank question. -/
theorem sum_global_symbols (chi : P → P → K) (b a : P → Pair) :
    ∑ p, globalSymbol chi b a p=0 := by
  unfold globalSymbol
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Finset.sum_comm)

private theorem dot_symm (a b : Pair) : dot a b=dot b a := by
  change a.1*b.1+a.2*b.2=b.1*a.1+b.2*a.2
  ring

/-- The two row constructions evaluate the same local symbol on global
vectors, using the same two global coordinates at every prime. -/
theorem conductor_row_global (chi : P → P → K) (b a : P → Pair) (p : P) :
    conductorRow chi p (b p) (cross (fun q p => chi p q) p b) a =
      globalSymbol chi b a p := by
  simp only [conductorRow,globalSymbol,LinearMap.sub_apply,LinearMap.comp_apply,
    cross,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    map_sum,map_smul,smul_eq_mul]
  congr 1
  rw [dot_symm (∑ q, chi p q • b q)]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ => congrArg (chi p q * ·) (dot_symm _ _)

theorem valuation_row_global (chi : P → P → K) (b a : P → Pair) (p : P) :
    valuationRow chi p (cross chi p a) (a p) b = globalSymbol chi b a p := by
  simp only [valuationRow,globalSymbol,LinearMap.sub_apply,LinearMap.comp_apply,
    cross,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  rw [dot_symm (∑ q, chi q p • a q)]
  simp only [map_sum,map_smul,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun q _ => congrArg (chi p q * ·) (dot_symm _ _)

/-- Pairing against a split, fully cubical Abel mark gives a zero row. -/
theorem neutral_conductor_row (chi : P → P → K) (p : P) :
    conductorRow chi p 0 0=0 := by
  ext a
  change dot (0 : Pair) (cross chi p a)-dot (0 : Pair) (a p)=0
  simp [dot]

/-- Kummer evaluation on a complete cube start is trivial in both
coordinates, independent of the chosen numerator pair. -/
theorem cubical_evaluation_neutral {G H : Type*} [CommGroup G] [CommGroup H]
    (eval : G →* H) (exp3 : ∀ a : H, a^3=1) (x y : G) :
    (eval (x^3),eval (y^3))=(1,1) := by simp [exp3]

/-- Passing all rows is a condition on one common vector. -/
theorem mem_common_kernel {V R : Type*} [AddCommGroup V] [Module K V]
    (rows : R → V →ₗ[K] K) (v : V) :
    v ∈ (LinearMap.pi rows).ker ↔ ∀ r, rows r v=0 := by
  simp [funext_iff]

/-- A block-diagonal list of axial rows leaves the two global choices
independent. Extra equations coupling axes would change this kernel. -/
theorem product_kernel {V W E F : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup E] [AddCommGroup F] [Module K V] [Module K W] [Module K E] [Module K F]
    (a : V →ₗ[K] E) (b : W →ₗ[K] F) (x : V×W) :
    x ∈ (a.prodMap b).ker ↔ x.1∈a.ker ∧ x.2∈b.ker := by
  simp

private theorem kernel_coordinates {A V W : Type*} [AddCommGroup A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
    [Module K W] (M : V →ₗ[K] W) (f : A →+ V) (test : ∀ a, M (f a)=0) :
    ∃ c : A →+ (Fin (finrank K M.ker) → K), c.ker=f.ker := by
  let lift : A →+ M.ker :=
    { toFun := fun a => ⟨f a,test a⟩
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun a b => Subtype.ext (f.map_add a b) }
  let e := (Module.finBasis K M.ker).equivFun
  refine ⟨e.toAddMonoidHom.comp lift,?_⟩
  ext a
  change e (lift a)=0 ↔ f a=0
  rw [← map_zero e,EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Exact local rows give a rank cap through their common global nullities.
The domain of each matrix may already be a support submodule. -/
theorem rank_from_symbol_kernels {A B V W E F : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup E] [AddCommGroup F]
    [Module K V] [Module K W] [Module K E] [Module K F]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (pi : A →+ B) (phi : B →+ A) (inj : Function.Injective phi)
    (comp : phi.comp pi=nsmulAddMonoidHom (α:=A) 3)
    (torsion : Nat.card (nsmulAddMonoidHom (α:=A) 3).ker=9)
    (cp : B →+ V) (cf : A →+ W) (kp : cp.ker=pi.range) (kf : cf.ker=phi.range)
    (Mp : V →ₗ[K] E) (Mf : W →ₗ[K] F)
    (vp : ∀ b, Mp (cp b)=0) (vf : ∀ a, Mf (cf a)=0) :
    finrank ℤ A+2≤finrank K Mp.ker+finrank K Mf.ker := by
  obtain ⟨p,hp⟩ := kernel_coordinates Mp cp vp
  obtain ⟨f,hf⟩ := kernel_coordinates Mf cf vf
  exact WholeSquareSexticIsogenyRankAudit.rank_from_character_images pi phi inj comp torsion
    p f (hp.trans kp) (hf.trans kf)

/- Conductor indices 0,1 are 3,7. The two rows of global valuation data
are the branch classes (1,7) and (7,9) on the model h=56, k=-7. -/
private def exampleChi (q p : Fin 2) : K := if q=p then 0 else 1

private def exampleTorsion (j : Fin 2) : Fin 2 → Pair :=
  ![![(0,0),(0,1)],![(0,2),(1,0)]] j

/-- In the two-prime example the two symbols at each place reduce to the
same conditions on the one common conductor vector. -/
theorem example_coupled_kernel (a : Fin 2 → Pair) :
    (∀ p j, globalSymbol exampleChi (exampleTorsion j) a p=0) ↔
      (a 0).2=0 ∧ (a 0).1=2*(a 1).2 := by
  revert a
  decide +kernel

#print axioms sum_global_symbols
#print axioms conductor_row_global
#print axioms valuation_row_global
#print axioms neutral_conductor_row
#print axioms cubical_evaluation_neutral
#print axioms mem_common_kernel
#print axioms product_kernel
#print axioms rank_from_symbol_kernels
#print axioms example_coupled_kernel

end OMA.SemiMagicCubes.WholeSquareSexticReciprocityMatrix
