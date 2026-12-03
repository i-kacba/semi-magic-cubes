import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-! A point over a cubic extension descends to a rational point on a
quartic double cover with nonsquare leading coefficient. -/
namespace OMA.SemiMagicCubes.Scale133Global.QuarticDescent
open Polynomial IntermediateField
noncomputable section

theorem square_descends {S : Type} [Field S] [Algebra ℚ S] [FiniteDimensional ℚ S]
    (hd : Module.finrank ℚ S=3) {r : ℚ} (v : S) (hv : v^2=algebraMap ℚ S r) :
    ∃ b : ℚ, b^2=r := by
  by_cases z : r=0
  · exact ⟨0,by simp [z]⟩
  have eq := congrArg (Algebra.norm ℚ) hv
  rw [map_pow,Algebra.norm_algebraMap,hd] at eq
  refine ⟨Algebra.norm ℚ v/r,?_⟩
  rw [div_pow,eq,div_eq_iff (pow_ne_zero _ z)]
  ring

theorem degree_four {h q : ℚ[X]} (hd : h.natDegree=4) (hn : ¬IsSquare h.leadingCoeff)
    (hq : q.natDegree<3) : (h-q^2).natDegree=4 := by
  have bound : (q^2).natDegree≤4 := natDegree_pow_le.trans (by omega)
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sub_le_of_le hd.le bound)
  change (h-q^2).coeff 4≠0
  rw [coeff_sub,show h.coeff 4=h.leadingCoeff from by rw [←hd,coeff_natDegree]]
  by_cases eq : (q^2).natDegree=4
  · have E : (q^2).coeff 4=q.leadingCoeff^2 := by rw [←eq,coeff_natDegree,leadingCoeff_pow]
    rw [E,sub_ne_zero]
    exact fun e => hn ⟨q.leadingCoeff,e.trans (pow_two _)⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
    exact leadingCoeff_ne_zero.mpr fun e => by simp [e] at hd

theorem interpolate {k S : Type} [Field k] [Field S] [Algebra k S] [FiniteDimensional k S]
    (hd : Module.finrank k S=3) (t y : S) (ht : t∉(⊥:IntermediateField k S)) :
    (minpoly k t).natDegree=3 ∧ ∃ q : k[X], q.natDegree<3 ∧ aeval t q=y := by
  let T := IntermediateField.adjoin k {t}
  have top : T=⊤ := by
    rcases (IntermediateField.isSimpleOrder_of_finrank_prime k S (by rw [hd]; decide)).eq_bot_or_eq_top T with hb|hb
    · exact (ht (hb ▸ IntermediateField.subset_adjoin k {t} (Set.mem_singleton _))).elim
    · exact hb
  have int := Algebra.IsIntegral.isIntegral (R:=k) t
  have md : (minpoly k t).natDegree=3 := by
    rw [←IntermediateField.adjoin.finrank int,show IntermediateField.adjoin k {t}=⊤ from top,
      IntermediateField.finrank_top',hd]
  let v : T := ⟨y,top ▸ IntermediateField.mem_top⟩
  obtain ⟨q,dq,eq⟩ := (IntermediateField.adjoin.powerBasis int).exists_eq_aeval v
  refine ⟨md,q,?_,?_⟩
  · change q.natDegree<(minpoly k t).natDegree at dq
    simpa only [md] using dq
  · have e := congrArg (fun z:T => (z:S)) eq
    exact (e.trans (IntermediateField.AdjoinSimple.coe_aeval_gen_apply k t q)).symm

theorem affine_cubic_descent {S : Type} [Field S] [Algebra ℚ S] [FiniteDimensional ℚ S]
    (degree : Module.finrank ℚ S=3) (h : ℚ[X]) (hd : h.natDegree=4)
    (hn : ¬IsSquare h.leadingCoeff) (t y : S) (hy : y^2=aeval t h) :
    ∃ a b : ℚ, b^2=h.eval a := by
  by_cases ht : t∈(⊥:IntermediateField ℚ S)
  · obtain ⟨a,ha⟩ := ht
    change algebraMap ℚ S a=t at ha
    refine ⟨a,square_descends degree y ?_⟩
    rw [←aeval_algebraMap_apply_eq_algebraMap_eval,ha]
    exact hy
  obtain ⟨md,q,dq,eq⟩ := interpolate degree t y ht
  let g := h-q^2
  have dg : g.natDegree=4 := degree_four hd hn dq
  have divides : minpoly ℚ t ∣ g := minpoly.dvd ℚ t (by
    simp only [g,map_sub,map_pow,eq,hy,sub_self])
  obtain ⟨l,hl⟩ := divides
  have dl : l.natDegree=1 := by
    have gn : g≠0 := by intro z; simp [z] at dg
    have ml : l≠0 := by intro z; exact gn (by simp [hl,z])
    rw [hl,natDegree_mul (minpoly.ne_zero (Algebra.IsIntegral.isIntegral t)) ml,md] at dg
    omega
  have dl' : l.degree=1 := by rw [degree_eq_natDegree (by intro z; simp [z] at dl),dl]; rfl
  obtain ⟨a,ha⟩ := exists_root_of_degree_eq_one dl'
  refine ⟨a,q.eval a,?_⟩
  have eg : g.eval a=0 := by rw [hl,eval_mul,ha.eq_zero,mul_zero]
  exact (sub_eq_zero.mp (by simpa only [g,eval_sub,eval_pow] using eg)).symm

#print axioms square_descends
#print axioms degree_four
#print axioms interpolate
#print axioms affine_cubic_descent

end
end OMA.SemiMagicCubes.Scale133Global.QuarticDescent
