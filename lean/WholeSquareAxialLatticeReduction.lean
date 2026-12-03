import WholeSquareAxialSaturationGrid
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.IndexNSmul

/-! Bounded-height coset representatives and actual lattice reduction on
the rational gap curves. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLatticeReduction

open Set WeierstrassCurve
open WholeSquareAxialHeightBridge (Point raw Rep primitive primitive_rep logH H H_ge_one ratioCanonical ratioCanonical_comparison)
open WholeSquareAxialPolarization (parallelogram ratio_zero ratio_zsmul pairing pairing_self pair_symm pairing_apply)
open WholeSquareAxialSaturation (markedSpan saturation le_saturation saturationIndex)
open ExclusiveDiagonalReduction (eqn_c)

noncomputable section

private theorem raw_cross {D : ℚ} (dn : D ≠ 0) {P Q : Point D}
    (h : primitive P = primitive Q) : (raw P).1*(raw Q).2 = (raw Q).1*(raw P).2 := by
  obtain ⟨a,_,ha⟩ := primitive_rep dn P
  obtain ⟨b,_,hb⟩ := primitive_rep dn Q
  rw [ha,hb,h]
  ring

/-- The projective ratio determines the actual point on the fixed twist. -/
theorem primitive_injective {D : ℚ} (dn : D ≠ 0) : Function.Injective (primitive (D := D)) := by
  intro P Q h
  have H := raw_cross dn h
  rcases P with _ | ⟨x,y,hx⟩ <;> rcases Q with _ | ⟨u,v,hu⟩
  · rfl
  · simp only [raw, mul_one, one_mul] at H
    exact False.elim (dn (by linear_combination H/72))
  · simp only [raw, mul_one, one_mul] at H
    exact False.elim (dn (by linear_combination -H/72))
  · simp only [raw] at H
    have e : D*(y-v) = 0 := by linear_combination H/72
    have ey := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left dn)
    rw [Affine.Point.some.injEq]
    refine ⟨(Odd.pow_injective (show Odd (3:ℕ) by decide)) ?_,ey⟩
    linear_combination -eqn_c hx.1 + eqn_c hu.1 + (y+v)*ey

/-- Northcott on the rational twist follows from the exact primitive ratio. -/
theorem height_sublevel_finite {D : ℚ} (dn : D ≠ 0) (B : ℝ) :
    {P : Point D | ratioCanonical dn P ≤ B}.Finite := by
  let c := Real.exp (B+Real.log 6/3)
  obtain ⟨N,hN⟩ := exists_nat_ge c
  have f : (Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (f.preimage (primitive_injective dn).injOn).subset
  intro P hp
  have hp' : Real.log (H P) ≤ B+Real.log 6/3 := by
    have h := (ratioCanonical_comparison dn P).1
    unfold logH at h
    linarith only [h,show ratioCanonical dn P ≤ B from hp]
  have hH : H P ≤ c := by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (H_ge_one P))]
    exact Real.exp_le_exp.mpr hp'
  have HN : H P ≤ (N:ℝ) := hH.trans hN
  unfold H WholeSquareAxialSecantHeight.height at HN
  obtain ⟨a,b⟩ := max_le_iff.mp HN
  exact ⟨⟨by exact_mod_cast (abs_le.mp a).1, by exact_mod_cast (abs_le.mp a).2⟩,
    ⟨by exact_mod_cast (abs_le.mp b).1, by exact_mod_cast (abs_le.mp b).2⟩⟩

private theorem marked_elements {G : Type*} [AddCommGroup G] (P Q R : G) :
    P ∈ markedSpan P Q R ∧ Q ∈ markedSpan P Q R ∧ R ∈ markedSpan P Q R :=
  ⟨⟨1,0,0,by simp⟩,⟨0,1,0,by simp⟩,⟨0,0,1,by simp⟩⟩

private theorem bounded_coset {D : ℚ} (dn : D ≠ 0) {P Q R : Point D}
    (nonneg : ∀ X : Point D, 0 ≤ ratioCanonical dn X)
    (V : saturation (markedSpan P Q R)) :
    ∃ W : saturation (markedSpan P Q R), (V:Point D)-(W:Point D) ∈ markedSpan P Q R ∧
      ratioCanonical dn W ≤ 4*(ratioCanonical dn P+ratioCanonical dn Q+ratioCanonical dn R) := by
  obtain ⟨n,hn,ns⟩ := V.property
  obtain ⟨a,b,c,ac⟩ := ns
  let m := (n:ℤ)
  have mp : 0 < m := by dsimp [m]; exact_mod_cast hn
  let X := (a/m) • P + (b/m) • Q + (c/m) • R
  have XL : X ∈ markedSpan P Q R := ⟨_,_,_,rfl⟩
  let W : saturation (markedSpan P Q R) := ⟨V-X,
    (saturation _).sub_mem V.property (le_saturation _ XL)⟩
  have hs : m • (W : Point D) = (a%m) • P + (b%m) • Q + (c%m) • R := by
    have ac' : m • (V:Point D) = a • P+b • Q+c • R := by simpa [m, natCast_zsmul] using ac
    change m • ((V:Point D)-X) = _
    rw [zsmul_sub,ac']
    simp only [X,Int.emod_def,zsmul_add,mul_zsmul,sub_zsmul]
    abel
  refine ⟨W, ?_, ?_⟩
  · change (V:Point D)-(V-X) ∈ markedSpan P Q R
    simpa only [sub_sub_cancel] using XL
  let q := ratioCanonical dn
  have sum2 (U T : Point D) : q (U+T) ≤ 2*(q U+q T) := by
    linarith only [parallelogram dn U T,nonneg (U-T)]
  have sum3 (U T S : Point D) : q (U+T+S) ≤ 4*(q U+q T+q S) := by
    linarith only [sum2 (U+T) S,sum2 U T,nonneg S]
  have coord (d : ℤ) (U : Point D) : q ((d%m) • U) ≤ (m:ℝ)^2*q U := by
    have low : (0:ℝ) ≤ (d%m:ℤ) := by exact_mod_cast Int.emod_nonneg d mp.ne'
    have high : ((d%m:ℤ):ℝ) ≤ m := by exact_mod_cast (Int.emod_lt_of_pos d mp).le
    rw [show q ((d%m) • U) = ((d%m:ℤ):ℝ)^2*q U from ratio_zsmul dn _ _]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low high 2) (nonneg U)
  have bound := sum3 ((a%m) • P) ((b%m) • Q) ((c%m) • R)
  have mul := ratio_zsmul dn m (W:Point D)
  rw [hs] at mul
  have f : (0:ℝ) < (m:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast mp)
  apply (mul_le_mul_iff_right₀ f).mp
  dsimp only [q] at bound
  linarith only [bound,mul,coord a P,coord b Q,coord c R,
    show 4*(ratioCanonical dn P+ratioCanonical dn Q+ratioCanonical dn R)*(m:ℝ)^2 =
      4*((m:ℝ)^2*ratioCanonical dn P+(m:ℝ)^2*ratioCanonical dn Q+(m:ℝ)^2*ratioCanonical dn R) by ring]

/-- The saturated span is finitely generated using only the actual height
comparison, even before invoking Mordell–Weil on the ambient group. -/
theorem saturation_finite {D : ℚ} (dn : D ≠ 0) (P Q R : Point D)
    (nonneg : ∀ X : Point D, 0 ≤ ratioCanonical dn X) :
    Module.Finite ℤ (saturation (markedSpan P Q R)) := by
  let L := markedSpan P Q R
  let S := saturation L
  let P' : S := ⟨P, le_saturation _ (marked_elements P Q R).1⟩
  let Q' : S := ⟨Q, le_saturation _ (marked_elements P Q R).2.1⟩
  let R' : S := ⟨R, le_saturation _ (marked_elements P Q R).2.2⟩
  let B := 4*(ratioCanonical dn P+ratioCanonical dn Q+ratioCanonical dn R)
  let A : Set S := {V | ratioCanonical dn V ≤ B} ∪ {P',Q',R'}
  have Af : A.Finite := (Set.Finite.preimage (f := fun V : S => (V : Point D))
    Subtype.coe_injective.injOn (height_sublevel_finite dn B)).union (Set.toFinite _)
  apply Module.Finite.of_fg_top
  refine ⟨Af.toFinset, ?_⟩
  rw [Af.coe_toFinset, eq_top_iff]
  intro V _
  obtain ⟨W,hW,cap⟩ := bounded_coset dn nonneg V
  obtain ⟨a,b,c,h⟩ := hW
  have h' : V = W + (a • P' + b • Q' + c • R') := by
    apply Subtype.ext
    change (V:Point D) = (W:Point D)+(a • P+b • Q+c • R)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  rw [h']
  have mem {X : S} (hx : X ∈ A) := Submodule.subset_span (R := ℤ) hx
  exact Submodule.add_mem _ (mem (Or.inl cap))
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a (mem (by simp [A])))
      (Submodule.smul_mem _ b (mem (by simp [A]))))
      (Submodule.smul_mem _ c (mem (by simp [A]))))

#print axioms height_sublevel_finite
#print axioms saturation_finite
/-- Exist a finite integral basis of the saturated span at its actual rank. -/
theorem saturation_basis {D : ℚ} (dn : D ≠ 0) (P Q R : Point D)
    {ell : ℝ} (pos : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X) :
    Nonempty (Module.Basis (Fin (Module.finrank ℤ (saturation (markedSpan P Q R)))) ℤ
      (saturation (markedSpan P Q R))) := by
  let S := saturation (markedSpan P Q R)
  have nonneg (X : Point D) : 0 ≤ ratioCanonical dn X := by
    by_cases h : X=0
    · simp [h, ratio_zero]
    · exact pos.le.trans (floor X h)
  let _ : Module.Finite ℤ S := saturation_finite dn P Q R nonneg
  let _ : Module.IsTorsionFree ℤ S := Module.IsTorsionFree.of_smul_eq_zero (fun n X h => by
    by_cases hn : n=0
    · exact Or.inl hn
    · refine Or.inr ?_
      apply Subtype.ext
      by_contra hx
      have nz : (X:Point D) ≠ 0 := hx
      have z : n • (X:Point D) = 0 := congrArg Subtype.val h
      have eq := ratio_zsmul dn n (X:Point D)
      rw [z, ratio_zero] at eq
      have n2 : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
      exact (mul_pos n2 (pos.trans_le (floor _ nz))).ne' eq.symm)
  exact ⟨Module.finBasis ℤ S⟩

private def cost {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} (b : Module.Basis (Fin r) ℤ S) := ∑ i, ratioCanonical dn (b i)

private theorem basis_cost_min {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} (b₀ : Module.Basis (Fin r) ℤ S)
    (nonneg : ∀ X : Point D, 0 ≤ ratioCanonical dn X) :
    ∃ b : Module.Basis (Fin r) ℤ S, ∀ b' : Module.Basis (Fin r) ℤ S, cost dn b ≤ cost dn b' := by
  classical
  let A := {b : Module.Basis (Fin r) ℤ S | cost dn b ≤ cost dn b₀}
  let T := {X : Point D | ratioCanonical dn X ≤ cost dn b₀}
  let _ : Finite T := (height_sublevel_finite dn (cost dn b₀)).to_subtype
  let f (z : A) (i : Fin r) : T := ⟨z.val i, (Finset.single_le_sum
    (f := fun j : Fin r => ratioCanonical dn (z.val j))
    (fun j _ => nonneg (z.val j)) (Finset.mem_univ i)).trans z.property⟩
  let _ : Finite A := Finite.of_injective f (fun u v h => by
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    exact congrArg (fun x : T => (x:Point D)) (congrFun h i))
  obtain ⟨b,hb,min⟩ := Set.exists_min_image A (cost dn) (Set.toFinite _)
    ⟨b₀,show cost dn b₀ ≤ cost dn b₀ from le_rfl⟩
  refine ⟨b,fun v => ?_⟩
  by_cases hv : cost dn v ≤ cost dn b₀
  · exact min v hv
  · exact (show cost dn b ≤ cost dn b₀ from hb).trans (le_of_not_ge hv)

private theorem replace_ge {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} {b : Module.Basis (Fin r) ℤ S} (minimal : ∀ b' : Module.Basis (Fin r) ℤ S, cost dn b ≤ cost dn b')
    (i : Fin r) (V : S) (hz : b.coord i V = 0) :
    ratioCanonical dn (b i) ≤ ratioCanonical dn (b i+V : S) := by
  classical
  let b' := b.map (LinearEquiv.transvection hz)
  have ev (j : Fin r) : b' j = b j + (b.coord i (b j)) • V :=
    LinearEquiv.transvection.apply hz (b j)
  have eq (j : Fin r) (hj : j ≠ i) : b' j = b j := by
    rw [ev]
    simp [Module.Basis.coord_apply,Module.Basis.repr_self,Ne.symm hj]
  have at_i : b' i = b i+V := by
    rw [ev]
    simp [Module.Basis.coord_apply,Module.Basis.repr_self]
  have rest : (∑ j ∈ Finset.univ.erase i, ratioCanonical dn (b j)) =
      ∑ j ∈ Finset.univ.erase i, ratioCanonical dn (b' j) :=
    Finset.sum_congr rfl fun j hj => by rw [eq j (Finset.ne_of_mem_erase hj)]
  have h := minimal b'
  unfold cost at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← rest, at_i] at h
  exact le_of_add_le_add_left h

/-- A reduced basis has ordered heights and the replacement inequality for
every integral combination of the other basis vectors. -/
theorem reduced_basis {D : ℚ} (dn : D ≠ 0) {S : AddSubgroup (Point D)}
    {r : ℕ} (b₀ : Module.Basis (Fin r) ℤ S)
    (nonneg : ∀ X : Point D, 0 ≤ ratioCanonical dn X) :
    ∃ b : Module.Basis (Fin r) ℤ S,
      Monotone (fun i => ratioCanonical dn (b i)) ∧
      ∀ i (V : S), b.coord i V = 0 → ratioCanonical dn (b i) ≤ ratioCanonical dn (b i+V : S) := by
  classical
  obtain ⟨b,h⟩ := basis_cost_min dn b₀ nonneg
  let ord := Tuple.sort (fun i => ratioCanonical dn (b i))
  let c := b.reindex ord.symm
  have ec (i) : c i = b (ord i) := by simp [c]
  have cost_eq : cost dn c = cost dn b := by
    unfold cost
    simp only [ec]
    exact Equiv.sum_comp ord (fun i : Fin r => ratioCanonical dn (b i))
  refine ⟨c, ?_, replace_ge dn (fun _ => cost_eq.le.trans (h _))⟩
  intro i j ij
  change ratioCanonical dn (c i) ≤ ratioCanonical dn (c j)
  rw [ec,ec]
  exact Tuple.monotone_sort (fun k : Fin r => ratioCanonical dn (b k)) ij

#print axioms saturation_basis
#print axioms reduced_basis

/-- Saturation preserves the marked rank, even in a larger ambient group. -/
theorem saturation_rank {D : ℚ} (dn : D ≠ 0) (P Q R : Point D)
    {ell : ℝ} (pos : 0 < ell) (floor : ∀ X : Point D, X ≠ 0 → ell ≤ ratioCanonical dn X) :
    Module.finrank ℤ (markedSpan P Q R) = Module.finrank ℤ (saturation (markedSpan P Q R)) := by
  let L := markedSpan P Q R
  let S := saturation L
  let J := L.addSubgroupOf S
  obtain ⟨b⟩ := saturation_basis dn P Q R pos floor
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let _ : Module.Finite ℤ S := Module.Finite.of_basis b
  let _ : AddGroup.FG S := Module.Finite.iff_addGroup_fg.mp inferInstance
  let _ : AddGroup.FG (S ⧸ J) := AddGroup.fg_of_surjective (f := QuotientAddGroup.mk' J)
    (QuotientAddGroup.mk'_surjective J)
  have torsion : IsAddTorsion (S ⧸ J) := by
    intro x
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective J x
    obtain ⟨n,np,hn⟩ := w.property
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨n,np,?_⟩
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hn
  let _ : J.FiniteIndex := AddSubgroup.finiteIndex_iff_finite_quotient.mpr
    (AddCommGroup.finite_of_fg_isAddTorsion _ torsion)
  exact ((AddSubgroup.addSubgroupOfEquivOfLe (le_saturation L)).symm.toIntLinearEquiv.finrank_eq).trans
    (AddSubgroup.finrank_eq_of_finiteIndex J)

#print axioms saturation_rank

end
end OMA.SemiMagicCubes.WholeSquareAxialLatticeReduction

