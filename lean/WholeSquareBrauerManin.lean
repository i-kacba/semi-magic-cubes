import PrimitiveRootGrid
import WitnessSearch
import WholeSquareJointReciprocityPadic

/-! Arithmetic inputs and consequences for the projective and open Brauer–Manin tests. -/
namespace OMA.SemiMagicCubes.WholeSquareBrauerManin

open ResearchClaims OMA.WitnessSearch

/-- Any nonzero projective local tuple admits an integral representative with
a coordinate equal to one. The valuation condition allows zero coordinates. -/
theorem local_primitive_representative {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (x : I → ℚ_[p]) (non : ∃ i, x i ≠ 0) :
    ∃ a : ℚ_[p], a ≠ 0 ∧
      (∀ i, a*x i = 0 ∨ 0 ≤ (a*x i).valuation) ∧ ∃ i, a*x i = 1 := by
  classical
  let support := Finset.univ.filter fun i => x i ≠ 0
  obtain ⟨i,hi⟩ := non
  have hs : support.Nonempty := ⟨i,by simp [support, hi]⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image support (fun i => (x i).valuation) hs
  have jn : x j ≠ 0 := (Finset.mem_filter.mp hj).2
  refine ⟨(x j)⁻¹, inv_ne_zero jn, ?_, ⟨j,inv_mul_cancel₀ jn⟩⟩
  intro k
  by_cases zero : x k = 0
  · exact Or.inl (by simp [zero])
  · right
    rw [Padic.valuation_mul (inv_ne_zero jn) zero, Padic.valuation_inv]
    have h := hmin k (by simp [support, zero])
    omega

private def blendedCube (g : Grid ℝ) (t : ℝ) (i j : Fin 3) : ℝ :=
  (1-t)+t*(g i j)^3

/-- Interpolate cube values along the segment from the all-ones point. -/
noncomputable def realDeformation (g : Grid ℝ) (t : ℝ) : Grid ℝ :=
  fun i j => blendedCube g t i j ^ ((3:ℝ)⁻¹)

private theorem blendedCube_pos {g : Grid ℝ} (pos : ∀ i j, 0 < g i j) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin 3) : 0 < blendedCube g t i j := by
  by_cases zero : t=0
  · simp [blendedCube, zero]
  have tp : 0<t := lt_of_le_of_ne ht.1 (fun e => zero e.symm)
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos tp (pow_pos (pos i j) 3))

private theorem deformation_cube {g : Grid ℝ} (pos : ∀ i j, 0 < g i j) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin 3) :
    (realDeformation g t i j)^3 = blendedCube g t i j := by
  exact Real.rpow_inv_natCast_pow (blendedCube_pos pos ht i j).le (by decide : (3:ℕ) ≠ 0)

theorem deformation_continuous (g : Grid ℝ) : Continuous (realDeformation g) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3:ℝ)⁻¹)).comp
    ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))

theorem deformation_endpoints {g : Grid ℝ} (pos : ∀ i j, 0 < g i j) :
    realDeformation g 0 = (fun _ _ => 1) ∧ realDeformation g 1 = g := by
  constructor
  · funext i j
    simp [realDeformation, blendedCube]
  · funext i j
    apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
    simpa [blendedCube] using deformation_cube pos ⟨by norm_num,le_rfl⟩ i j

theorem deformation_preserves_cubes {g : Grid ℝ} (pos : ∀ i j, 0 < g i j)
    (add : CubeAdditive g) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∀ i j, 0 < realDeformation g t i j) ∧ CubeAdditive (realDeformation g t) := by
  refine ⟨fun i j => Real.rpow_pos_of_pos (blendedCube_pos pos ht i j) _, ?_⟩
  intro i j
  simp only [deformation_cube pos ht, blendedCube]
  linear_combination t * add i j

theorem deformation_distinct {g : Grid ℝ} (pos : ∀ i j, 0 < g i j)
    (inj : g.Injective2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (tp : 0<t) :
    (realDeformation g t).Injective2 := by
  intro i k j l eq
  have epow := congrArg (fun x : ℝ => x^3) eq
  simp only [deformation_cube pos ht, blendedCube] at epow
  have e := mul_left_cancel₀ tp.ne' (add_left_cancel epow)
  exact inj ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective e)

/-- The continuity premise stands for local constancy of an invariant on
the positive real path. There is no finiteness hypothesis on the classes. -/
theorem real_path_invariant {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    (eval : ℝ → B) (h : ContinuousOn eval (Set.Icc (0:ℝ) 1)) : eval 0 = eval 1 := by
  have connected := isPreconnected_Icc.image eval h
  exact connected.subsingleton
    ⟨0,⟨le_rfl,by norm_num⟩,rfl⟩ ⟨1,⟨by norm_num,le_rfl⟩,rfl⟩

private def cellIndex (i j : Fin 3) : ℕ := i.val+3*j.val

private theorem cellIndex_injective : Function.Injective2 cellIndex := by
  intro i k j l h
  change i.val+3*j.val=k.val+3*l.val at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

/-- At any finite place one can take a distinct nonzero grid with pivot one
whose entire normalized tuple consists of N-th powers. -/
theorem local_power_grid {p : ℕ} [Fact p.Prime] (N k : ℕ) (Npos : 0 < N) :
    ∃ g : Grid ℤ_[p], g 0 0 = 1 ∧ CubeAdditive g ∧ g.Injective2 ∧
      ∀ i j, g i j ≠ 0 ∧ (p:ℤ_[p])^(k+1)*(N:ℤ_[p])^2 ∣ g i j-1 ∧
        ∃ u : ℤ_[p], u^N = g i j := by
  let c (a : Fin 3 × Fin 3) : ℤ_[p] := (cellIndex a.1 a.2 : ℕ)
  let d := (p:ℤ_[p])^(k+1)*(N:ℤ_[p])^2
  obtain ⟨z,_,hz,inject,powers⟩ :=
    WholeSquareJointReciprocity.padic_all_normalized_polynomials c N k Npos
  have val (i j : Fin 3) : (z (i,j))^3 = 1+c (i,j)*(3*d)^3 := (hz (i,j)).1
  have pc : ‖(p:ℤ_[p])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl _)
  have dc : ‖d‖ < 1 := by
    rw [show d = (N:ℤ_[p])^2*((p:ℤ_[p])^k*(p:ℤ_[p])) by simp [d,pow_succ,mul_comm]]
    exact PadicInt.norm_lt_one_mul (PadicInt.norm_lt_one_mul pc)
  have ci : Function.Injective c := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    change (cellIndex i j : ℤ_[p]) = (cellIndex k l : ℤ_[p]) at e
    obtain ⟨r,s⟩ := cellIndex_injective (by exact_mod_cast e)
    exact Prod.ext r s
  refine ⟨fun i j => z (i,j), (hz (0,0)).2.2 (by simp [c,cellIndex]), ?_, ?_, ?_⟩
  · intro i j
    simp only [val, c, cellIndex, Fin.val_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · intro i k j l e
    have h := inject ci e
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro i j
    refine ⟨?_, (hz (i,j)).2.1, ?_⟩
    · obtain ⟨w,close⟩ := (hz (i,j)).2.1
      have h : ‖z (i,j)-1‖ < 1 := by
        rw [close,mul_comm]
        exact PadicInt.norm_lt_one_mul dc
      intro e
      simp [e] at h
    · simpa using powers (MvPolynomial.X (i,j)) (by simp)

/-- Arithmetic step after the prime-power characters identify the unit
residues at one prime. The positive rational factors come from the
finite idelic valuation vectors. -/
theorem primitive_grid_of_local_residues {p : ℕ} [Fact p.Prime]
    (q : Grid ℚ) (u : Grid ℤ_[p]) (x : Grid ℚ_[p])
    (positive : ∀ i j, 0<q i j)
    (eq : ∀ i j, (q i j : ℚ_[p]) * (u i j : ℚ_[p]) = x i j)
    (residues : ∀ i j n, PadicInt.toZModPow n (u i j) = 1)
    (distinct : x.Injective2) (add : CubeAdditive x) :
    ∃ g : Grid ℤ, SortedRootGrid g ∧ PrimitiveRoots.Primitive g := by
  have diagonal (i j : Fin 3) : (q i j : ℚ_[p]) = x i j := by
    have one : u i j = 1 := PadicInt.ext_of_toZModPow.mp (fun n => by simpa using residues i j n)
    simpa [one] using eq i j
  have qi : Function.Injective2 (fun i j => q i j^3) := by
    intro i k j l ec
    have e := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective ec
    apply distinct
    rw [← diagonal i j, ← diagonal k l, e]
  have qa : CubeAdditive q := by
    intro i j
    have e := add i j
    simp only [← diagonal] at e
    exact_mod_cast e
  exact PrimitiveRoots.semiMagic_iff_primitive.mp (official_of_rat_grid q positive qi qa)

#print axioms local_primitive_representative
#print axioms deformation_continuous
#print axioms deformation_endpoints
#print axioms deformation_preserves_cubes
#print axioms deformation_distinct
#print axioms real_path_invariant
#print axioms local_power_grid
#print axioms primitive_grid_of_local_residues
end OMA.SemiMagicCubes.WholeSquareBrauerManin
