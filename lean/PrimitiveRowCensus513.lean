import PrimitiveRowCensus
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! The three shape-(1,513) rows from the primitive-row census through 120. -/

namespace OMA.SemiMagicCubes.PrimitiveRowCensus513

open PrimitiveRowCensus FourRectangles

def rows : List Row := [(1,8,64),(15,16,72),(9,16,120)]

/-- On this shape 513 y³ = z³ + 512 x³, so each endpoint pair forces y. -/
private def pairOK (x z : ℕ) :=
  let t := z^3+512*x^3
  let y := Nat.nthRoot 3 (t/513)
  x==0 || t%513!=0 || 513*y^3!=t || Nat.gcd (Nat.gcd x y) z != 1 || rows.contains (x,y,z)

set_option maxRecDepth 4096 in
private theorem table : (List.range 121).all (fun z => (List.range z).all fun x => pairOK x z)=true := by
  decide +kernel

/-- Both directions: the list contains exactly the primitive rows of this shape in the box. -/
theorem mem_iff (r : Row) : r ∈ rows ↔ r.Prim ∧ r.2.2≤120 ∧ r.shape=(1,513) := by
  constructor
  · intro h
    simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> unfold Row.Prim <;> decide +kernel
  · rintro ⟨pr,lim,sh⟩
    obtain ⟨x,y,z⟩ := r
    change z≤120 at lim
    obtain ⟨xp,xy,yz,g⟩ := pr
    have hr : Row.Prim (x,y,z) := ⟨xp,xy,yz,g⟩
    have a := hr.H_eq
    have b := hr.K_eq
    rw [sh] at a b
    change (Row.g (x,y,z))*1=_ at a
    change (Row.g (x,y,z))*513=_ at b
    have ya := hr.y_cube
    have za := hr.z_cube
    change x^3+_=y^3 at ya
    change x^3+_=z^3 at za
    have eq : z^3+512*x^3=513*y^3 := by omega
    have data := List.all_eq_true.mp (List.all_eq_true.mp table z (List.mem_range.mpr (by omega)))
      x (List.mem_range.mpr (xy.trans yz))
    have root : Nat.nthRoot 3 ((513*y^3)/513)=y := by
      rw [Nat.mul_div_cancel_left _ (by decide),Nat.nthRoot_pow (by decide)]
    change x>0 at xp
    change Nat.gcd (Nat.gcd x y) z=1 at g
    simpa [pairOK,eq,root,g,Nat.ne_of_gt xp] using data

theorem contents : (rows.map Row.g)=[511,721,3367] := by decide +kernel

private theorem classes : rows.all (fun r => rows.all fun s =>
    r==s || (Nat.nthRoot 3 (r.g*s.g^2))^3 != r.g*s.g^2)=true := by decide +kernel

/-- In this box, any two distinct primitive rows of shape (1,513) have different
rational cube classes of content. -/
theorem same_class_iff {r s : Row} (hr : r∈rows) (hs : s∈rows) :
    Cube ((r.g:ℚ)/s.g) ↔ r=s := by
  have sp := ((mem_iff s).mp hs).1.g_pos
  constructor
  · intro h
    have test := List.all_eq_true.mp (List.all_eq_true.mp classes r hr) s hs
    obtain ⟨k,hk⟩ := (cube_div_iff sp).mp h
    simpa [hk,Nat.nthRoot_pow (by decide : 3≠0)] using test
  · rintro rfl
    refine ⟨1,?_⟩
    have n : (r.g:ℚ)≠0 := by exact_mod_cast sp.ne'
    simp [n]

#print axioms mem_iff
#print axioms contents
#print axioms same_class_iff

end OMA.SemiMagicCubes.PrimitiveRowCensus513
