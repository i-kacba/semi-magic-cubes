import Scale133GenusTwoGlobalOrdinaryCubicData

/-! Compact square-class and quadratic-point certificates.
The two elaborator aliases recover the saved integer reconstruction from
the preceding private implementation. Its output is checked as literals. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitCover
open CubicUnitData
open Lean Elab Term

elab "cubicSavedSteps" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Scale133GenusTwoGlobalOrdinaryCubicData `OMA.SemiMagicCubes.Scale133Global.CubicUnitData.steps)
elab "cubicSavedStep" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Scale133GenusTwoGlobalOrdinaryCubicData `OMA.SemiMagicCubes.Scale133Global.CubicUnitData.step)

private def priorCoordinates : Triple :=
  (((cubicSavedSteps : List (Triple × ℤ)).take 18).foldl cubicSavedStep ⟨1,0,0⟩)

elab "priorUnitNumerals" : term => do
  let v := priorCoordinates
  return mkApp3 (mkConst ``Triple.mk) (toExpr v.x) (toExpr v.y) (toExpr v.z)

def prior : Triple := priorUnitNumerals
def small : Triple := ⟨1293049556300293067358596079034641503547734454295896346711536063820407077568931035798,154639760901005711550805321735044267267889761908471218510376651026335916262116833,117541626407855618458612462348785026385874164318949504161309240473191809905433750⟩
def offset : ℤ := 737151999280661232897281604488013335927614493815682817281168702621943755712

theorem prior_certificate : mul small (mul prior prior)=
    (⟨offset^2*u.x,offset^2*u.y,offset^2*u.z⟩ : Triple) := by decide +kernel

structure Entry where
  d : ℕ
  w : Triple
  c : ℤ
  x : ℚ
  y : ℚ

def row : Fin 4 → Entry := ![
  ⟨525829533,⟨-9574355987147952687544500173795431869,604859556031700045908562288414727,461335109534059258885939407148564⟩,943746740233621224612441532747689326722970138730506400150472035479676596,46847428869004/21208457831,185477901382262473384/40890789415391384051⟩,
  ⟨368431226122,⟨-6220595250903785828938460842482637723,5880950411873338067088016779198237,-2928871592547582598327064816530616⟩,772156423827508274682906708611745812773339204415868872850386210847008124,-160502241486377/3315881035098,926419161753439166393/3665022346307527969289868⟩,
  ⟨6306,⟨-17062678821189751529026564668784515797,6788942314476220235099581906451299,-2774548497185711261128446028177350⟩,10086722262037842120420292718301269538136617435018073745426420093750625290930,-98022594109/42445712275,30613126242972693577/10489476656127013375⟩,
  ⟨868016337,⟨-54700396341473240144170870880924933,21160413051096178589087258805463,-8542961527222154203402672558940⟩,85795158203056474964767412067971756974815467157318763650042912316334236,-359230808/289338779,649498059933364/83716929033210841⟩]

theorem row_certificate : ∀ i : Fin 4, let r := row i; let z := mul small (mul r.w r.w)
    (z.x:ℚ)=(r.x+3)*r.d*r.c^2 ∧ z.y*1147=(r.d:ℤ)*r.c^2 ∧ z.z*1147=4*(r.d:ℤ)*r.c^2 ∧
    r.x^3+(3*r.x-257908/1147)^2=r.d*r.y^2 ∧ r.c≠0 ∧ r.d≠0 := by decide +kernel

theorem product_square : (row 0).d*(row 1).d*(row 2).d=1105293678366^2 := by decide +kernel
theorem support : (1105293678366:ℕ).primeFactors={2,3,17,31,37,89,101,1051} := by
  rw [show (1105293678366:ℕ)=2*3*17*31*37*89*101*1051 by decide]
  repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  decide +kernel

#print axioms prior
#print axioms small
#print axioms offset
#print axioms prior_certificate
#print axioms Entry
#print axioms row
#print axioms row_certificate
#print axioms product_square
#print axioms support

end OMA.SemiMagicCubes.Scale133Global.UnitCover
