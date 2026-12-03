import Scale133GenusTwoGlobalOrdinaryCubicTransfer
import Scale133GenusTwoGlobalDyadicStrict

/-! A square-norm product of elements from the two cubic subfields has
square class from the rational division cubic. This includes ratios. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open UnitBound UnitImage Polynomial
noncomputable section

def baseBasis : Module.Basis (Fin 3) ℚ K :=
  (AdjoinRoot.powerBasis irr.ne_zero).basis.reindex (finCongr deg)

set_option backward.isDefEq.respectTransparency.types false in
theorem baseBasis_apply (i : Fin 3) : baseBasis i=tK^(i:ℕ) := by
  rw [baseBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,finCongr_symm_apply,Fin.val_cast]
  rfl

theorem norm_rational (z : K) : ∃ c : ℚ, Algebra.norm F (inc z)=(c:F) := by
  let v := baseBasis.equivFun z
  have E : baseBasis.equivFun.symm v=(v 0:K)+(v 1:K)*tK+(v 2:K)*tK^2 := by
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_three]
    simp [baseBasis_apply,Algebra.smul_def]
  have ez := (baseBasis.equivFun.symm_apply_apply z).symm.trans E
  have he : inc z=elem (v 0:ℚ) (v 1:ℚ) (v 2:ℚ) := by
    rw [ez]; simp only [elem,map_add,map_mul,map_pow,map_ratCast,inc_root]
  refine ⟨normForm (k ℚ) (v 0) (v 1) (v 2),?_⟩
  rw [he,norm_elem]
  simp [normForm,k]

def products : Set (Classes L) := {q | ∃ (a : Fˣ) (z : Kˣ),
    ((Units.map ι.toMonoidHom a*Units.map inc.toMonoidHom z : Lˣ):Classes L)=q}

theorem products_descend (q : ordinary) (h : q.val∈products) : q.val∈Set.range fieldMap := by
  obtain ⟨a,z,hz⟩ := h
  obtain ⟨u,eu,hs⟩ := q.2
  let U := Units.map ι.toMonoidHom a*Units.map inc.toMonoidHom z
  have n : fieldNormSq q.val=1 := eu ▸ (norm_class (fieldUnit L u)).mpr hs
  obtain ⟨y,hy⟩ := (norm_class U).mp (hz ▸ n)
  obtain ⟨c,hc⟩ := norm_rational (z:K)
  have hc' : c≠0 := by
    intro e
    apply (Units.map (Algebra.norm F) (Units.map inc.toMonoidHom z)).ne_zero
    change Algebra.norm F (inc (z:K))=0
    rw [hc,e]; norm_num
  have cF : (c:F)≠0 := by exact_mod_cast hc'
  have eq : (a:F)^3*(c:F)=y^2 := by
    change Algebra.norm F (ι (a:F)*inc (z:K))=y^2 at hy
    rwa [map_mul,Algebra.norm_algebraMap,cubic_relative_degree,hc] at hy
  have yn : y≠0 := by intro e; exact (mul_ne_zero (pow_ne_zero _ a.ne_zero) cF) (eq.trans (by rw [e]; norm_num))
  let r := y/((a:F)*(c:F))
  have er : (a:F)=(c:F)*r^2 := by dsimp only [r]; field_simp [a.ne_zero,cF]; linear_combination eq
  let C := Units.mk0 (c:K) (by exact_mod_cast hc')
  refine ⟨(C*z:Kˣ),?_⟩
  rw [←hz]
  symm
  apply (class_eq_iff_mul_square U (Units.map inc.toMonoidHom (C*z))).mpr
  refine ⟨Units.mk0 (ι r) ((map_ne_zero ι).mpr (div_ne_zero yn (mul_ne_zero a.ne_zero cF))),Units.ext ?_⟩
  change ι (a:F)*inc (z:K)=inc ((c:K)*(z:K))*(ι r)^2
  conv_lhs => rw [er,map_mul,map_pow,map_ratCast]
  rw [map_mul,map_ratCast]
  ring

theorem square_on_products (q : ordinary) (h : q.val∈products) : Dyadic.restriction q.val=1 :=
  full_cubic_pass q (products_descend q h)

theorem four_iff_mixed :
    Nat.card {q : ordinary // Dyadic.restriction q.val=1}=4 ↔
      ∃ q : ordinary, q.val∉products ∧ Dyadic.restriction q.val≠1 := by
  rw [Dyadic.ordinary_four_iff,←Dyadic.ordinary_failure_iff]
  exact ⟨fun ⟨q,h⟩ => ⟨q,fun m => h (square_on_products q m),h⟩,fun ⟨q,_,h⟩ => ⟨q,h⟩⟩

theorem strict_example_from_cubic : (Dyadic.exampleUnit:Classes L)∈Set.range fieldMap := by
  let z := Dyadic.scalar K*(12-tK)
  have e : inc z=(Dyadic.exampleUnit:L) := by
    change inc (Dyadic.scalar K*(12-tK))=ι (Dyadic.scalar F)*(ι (12:F)-θ)
    simp only [map_mul,map_sub,map_ofNat,Dyadic.scalar,map_div₀,inc_root]
  let Z := Units.mk0 z (by intro h; exact Dyadic.exampleUnit.ne_zero (e ▸ (h ▸ inc.map_zero)))
  refine ⟨(Z:Classes K),?_⟩
  exact congrArg (QuotientGroup.mk' (squares L)) (Units.ext e : Units.map inc.toMonoidHom Z=Dyadic.exampleUnit)

theorem strict_example_not_ordinary : (Dyadic.exampleUnit:Classes L)∉ordinary := by
  intro h
  exact Dyadic.example_fails (full_cubic_pass ⟨_,h⟩ strict_example_from_cubic)

#print axioms strict_example_from_cubic
#print axioms strict_example_not_ordinary
#print axioms baseBasis
#print axioms baseBasis_apply
#print axioms norm_rational
#print axioms products
#print axioms products_descend
#print axioms square_on_products
#print axioms four_iff_mixed

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
