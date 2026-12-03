import WholeSquareMixedCubicBlockRatios

/-! A finite Mordell--Lang pairing cover for the five marked cubics
reduces to two fixed physical ratios. The cover is an explicit external
hypothesis; its geometric derivation is in the accompanying note. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicBlock

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareMixedCubicBlockRatios WholeSquarePairedRectangleMenus
open WholeSquareProjectiveUniform (ShiftFiniteness)
open scoped BigOperators

abbrev Values := Five → ℚ
abbrev Signs := Five → ℤ

structure Incidence (d : Values) (e : Signs) (r : Values) : Prop where
  interval : ∀ i, 0<r i ∧ r i<1
  defects : ∀ i, ∃ z : ℚ, 0<z ∧ 1-(r i)^3=d i*z^3
  monomial : (∏ i : Five, (r i)^(e i))=1

structure PairingChart where
  perm : Equiv.Perm Five
  fixedValue : Values

def OnChart (e : Signs) (chart : PairingChart) (r : Values) : Prop :=
  (∀ i, chart.perm (chart.perm i)=i) ∧
  ∀ i, (chart.perm i=i → r i=chart.fixedValue i) ∧
    (chart.perm i≠i → r (chart.perm i)=r i ∧ e (chart.perm i)= -e i)

/-- Written geometric input. Rational Mordell--Lang, splitting over Q
and the divisor-support calculation give finitely many pairing charts.
A fixed coordinate of a chart carries one constant rational value. -/
def EllipticCosetPairing : Prop :=
  ∀ d : Values, ∀ e : Signs,
    (∀ i, 0<d i ∧ ¬ ∃ x : ℚ, d i=x^3) →
    (∀ i, e i=1 ∨ e i= -1) →
    ∃ B : Set PairingChart, B.Finite ∧
      ∀ r : Values, Incidence d e r → ∃ chart ∈ B, OnChart e chart r

private theorem fixed_alternative :
    ∀ p : Equiv.Perm Five, (∀ i, p (p i)=i) →
      (∃ i j, i≠j ∧ p i=i ∧ p j=j) ∨
      ∃ ρ : Equiv.Perm Five, p (ρ 0)=ρ 0 ∧ p (ρ 1)=ρ 2 ∧ p (ρ 3)=ρ 4 := by
  decide +kernel

/-- Two cancellation pairs would force the fifth positive ratio to be
one, in every orientation. -/
theorem two_fixed {d r : Values} {e : Signs} (es : ∀ i, e i=1 ∨ e i= -1)
    (inc : Incidence d e r) {chart : PairingChart} (hc : OnChart e chart r) :
    ∃ i j : Five, i≠j ∧ chart.perm i=i ∧ chart.perm j=j := by
  rcases fixed_alternative chart.perm hc.1 with h|h
  · exact h
  · obtain ⟨ρ,_,p₁,p₂⟩ := h
    have pair {i j : Five} (h : chart.perm i=j) (ij : i≠j) :
        (r i)^(e i)*(r j)^(e j)=1 := by
      obtain ⟨hr,he⟩ := (hc.2 i).2 (fun z => ij (z.symm.trans h))
      rw [h] at hr he
      rw [hr,he,←zpow_add₀ (inc.interval i).1.ne',add_neg_cancel,zpow_zero]
    have a := pair p₁ (ρ.injective.ne (by decide : (1:Five)≠2))
    have b := pair p₂ (ρ.injective.ne (by decide : (3:Five)≠4))
    have w : (r (ρ 0))^(e (ρ 0))=1 := by
      calc _ = (r (ρ 0))^(e (ρ 0)) *
          ((r (ρ 1))^(e (ρ 1))*(r (ρ 2))^(e (ρ 2))) *
          ((r (ρ 3))^(e (ρ 3))*(r (ρ 4))^(e (ρ 4))) := by rw [a,b,mul_one,mul_one]
        _ = ∏ k : Five, (r (ρ k))^(e (ρ k)) := by rw [Fin.prod_univ_five]; ac_rfl
        _ = _ := (Equiv.prod_comp ρ (fun k => (r k)^(e k))).trans inc.monomial
    have eq : r (ρ 0)=1 := by
      rcases es (ρ 0) with e|e
      · simpa only [e,zpow_one] using w
      · apply inv_injective
        simpa [e] using w
    exact ((inc.interval (ρ 0)).2.ne eq).elim

theorem finite_ratio_menu (geometry : EllipticCosetPairing) {d : Values}
    (dp : ∀ i, 0<d i) {e : Signs} (es : ∀ i, e i=1 ∨ e i= -1) :
    ∃ T : Set ℚ, T.Finite ∧ ∀ r : Values, Incidence d e r →
      ∃ i j : Five, i≠j ∧ r i∈T ∧ r j∈T := by
  by_cases ex : ∃ r, Incidence d e r
  · obtain ⟨r,ir⟩ := ex
    have dn (i : Five) : 0<d i ∧ ¬ ∃ x : ℚ, d i=x^3 := by
      obtain ⟨z,zp,hz⟩ := ir.defects i
      exact ⟨dp i,noncube_of_defect (ir.interval i).1 (dp i) zp hz⟩
    obtain ⟨B,fb,cover⟩ := geometry d e dn es
    let T := ⋃ chart ∈ B, Set.range chart.fixedValue
    have ft : T.Finite := fb.biUnion fun chart _ => Set.finite_range chart.fixedValue
    refine ⟨T,ft,?_⟩
    intro x hx
    obtain ⟨chart,hchart,hit⟩ := cover x hx
    obtain ⟨i,j,ne,hi,hj⟩ := two_fixed es hx hit
    have mem {i : Five} (h : chart.perm i=i) : x i ∈ T := by
      apply Set.mem_iUnion₂.mpr
      exact ⟨chart,hchart,i,((hit.2 i).1 h).symm⟩
    exact ⟨i,j,ne,mem hi,mem hj⟩
  · exact ⟨∅,Set.finite_empty,fun r h => (ex ⟨r,h⟩).elim⟩

private def fixedSlice (i j : I) (d : Values) : Set (Grid ℤ) :=
  {g ∈ candidates | ∀ k : Five, ∃ z : ℚ, 0<z ∧ mixed g (mark i j k)=d k*z^3}

theorem finite_fixed_classes (geometry : EllipticCosetPairing) (curves : FibreFinite)
    (shift : ShiftFiniteness) (i j : I) {d : Values} (dp : ∀ k, 0<d k) :
    (fixedSlice i j d).Finite := by
  obtain ⟨T,fT,menu⟩ := finite_ratio_menu geometry dp (signs_cases i j)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct curves shift fT).subset
  rintro g ⟨hg,hm⟩
  let r (k : Five) := ratio g (mark i j k)
  have inc : Incidence d (signs i j) r := by
    refine ⟨fun k => ratio_interval hg.1 _,?_,signed_monomial hg.1 i j⟩
    intro k
    obtain ⟨z,zp,hz⟩ := hm k
    exact mixed_defect hg.1 (mark i j k) zp hz
  obtain ⟨a,b,ne,ha,hb⟩ := menu r inc
  exact ⟨hg,mark i j a,mark i j b,(marks_injective i j).ne ne,
    ratio_hit hg.1 ha,ratio_hit hg.1 hb⟩

/-- A common finite menu of positive representatives for the five mixed
cube classes gives finiteness, allowing every choice of isolated card. -/
theorem finite_five_mixed_classes (geometry : EllipticCosetPairing) (curves : FibreFinite)
    (shift : ShiftFiniteness) {M : Set ℚ} (fM : M.Finite) (positive : ∀ m ∈ M, 0 < m) :
    {g ∈ candidates | ∃ i j : I, ∃ d : Values, (∀ k, d k∈M) ∧
      ∀ k : Five, ∃ z : ℚ, 0<z ∧ mixed g (mark i j k)=d k*z^3}.Finite := by
  let menu : Set Values := {d | ∀ k, d k∈M}
  have fm : menu.Finite := Set.Finite.pi' fun _ => fM
  let charts := ⋃ i : I, ⋃ j : I, ⋃ d ∈ menu, fixedSlice i j d
  have hc : charts.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    fm.biUnion fun d hd => finite_fixed_classes geometry curves shift i j (fun k => positive _ (hd k))
  apply hc.subset
  rintro g ⟨hg,i,j,d,hd,hm⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨d,hd,hg,hm⟩⟩⟩

#print axioms fixed_alternative
#print axioms two_fixed
#print axioms finite_ratio_menu
#print axioms finite_fixed_classes
#print axioms finite_five_mixed_classes
#print axioms WholeSquareTwoRectangleLines.finite_two_distinct
end OMA.SemiMagicCubes.WholeSquareMixedCubicBlock
