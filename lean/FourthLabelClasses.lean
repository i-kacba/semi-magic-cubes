import FourthLabelRatio

/-! A single diagonal class must pass the character test at every prime of P₃. -/

namespace OMA.SemiMagicCubes.FourthLabelRatio

open RowLabelDenominators ExclusiveDiagonalSignature

def candidates (p : ℕ) :=
  let rs := roots p
  seven.filter fun (a,b,c) => rs.any (fun n => charactersMatch p n a b c)

theorem mem_candidates (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ r.rootDen 3) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ candidates p := by
  obtain ⟨n,hn,good⟩ := root_test r r.differences hp hd
  exact List.mem_filter.mpr ⟨ExclusiveDiagonalSignatureRow.row_seven r hH hK,
    List.any_eq_true.mpr ⟨n,hn,good⟩⟩

theorem small_classes :
    candidates 7 = [(1,151,26),(37,1,38)] ∧
    candidates 19 = [(1,151,26),(7,1,8),(1,7,8),(31,151,182)] ∧
    candidates 67 = [(1,151,26),(37,1,38),(1147,64477,65624)] ∧
    candidates 109 = [(31,151,182),(4921,1,8),(1147,64477,65624)] ∧
    candidates 127 = [(4921,1,8)] := by decide +kernel

/-- Each of 7, 19 and 127 passes on some class, but a divisor 127 is incompatible
with either 7 or 19 in the same fourth root denominator. -/
theorem incompatible_127 (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (hd : 127 ∣ r.rootDen 3) : ¬7 ∣ r.rootDen 3 ∧ ¬19 ∣ r.rootDen 3 := by
  have one := mem_candidates r hH hK (p:=127) (by decide) hd
  rw [small_classes.2.2.2.2, List.mem_singleton] at one
  constructor
  · intro h
    have mem := mem_candidates r hH hK (p:=7) (by decide) h
    rw [small_classes.1,one] at mem
    exact (by decide : (4921,1,8) ∉ ([(1,151,26),(37,1,38)] : List (ℕ × ℕ × ℕ))) mem
  · intro h
    have mem := mem_candidates r hH hK (p:=19) (by decide) h
    rw [small_classes.2.1,one] at mem
    exact (by decide : (4921,1,8) ∉ ([(1,151,26),(7,1,8),(1,7,8),(31,151,182)] : List (ℕ × ℕ × ℕ))) mem

#print axioms mem_candidates
#print axioms small_classes
#print axioms incompatible_127

end OMA.SemiMagicCubes.FourthLabelRatio
