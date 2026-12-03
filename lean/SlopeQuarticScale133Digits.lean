import SlopeQuarticScale133Lift

/-! The two digits forced in each of the six deep residue disks for scale 133. -/

namespace OMA.SemiMagicCubes.SlopeQuarticScale133Digits

open RowSlopeSquare SlopeQuarticIntegral SlopeQuarticRamification SlopeQuarticScale133Lift

abbrev R := ZMod 130321

/-- In this ring, 361w = 0 means that the sextic was already zero modulo 361. -/
def passes (m n : R) : Bool :=
  let w := sextic 65624 1147 m n
  decide (361*w=0 → w=0)

theorem row_passes {q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow 152551 8727992 q 1) :
    passes q.num q.den=true := by
  simp only [passes,decide_eq_true_eq]
  have castW : (rowSextic q:R)=sextic 65624 1147 (q.num:R) q.den := by
    simp [rowSextic,sextic,direction,pole,SlopeQuarticIntegral.norm]
  rw [←castW]
  intro z
  have d : (130321:ℤ) ∣ 361*rowSextic q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 130321).mp
    (by simpa only [Int.cast_mul,Int.cast_ofNat] using z)
  have deep := row_jump qp q1 row 0 (show (361:ℤ) ∣ rowSextic q by omega)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 130321).mpr deep

theorem passes_scale (a m n : R) (unit : IsUnit a) : passes (a*m) (a*n)=passes m n := by
  have h : sextic 65624 1147 (a*m) (a*n)=a^6*sextic 65624 1147 m n := by
    unfold sextic direction pole SlopeQuarticIntegral.norm
    ring
  simp only [passes,h,show ∀ x : R, 361*(a^6*x)=a^6*(361*x) from fun x => by ring,
    (unit.pow 6).mul_right_eq_zero]

/-- At infinity the second coordinate is the parameter. All other charts have second coordinate 1. -/
def chart (i : Fin 6) (j : Fin 361) : R × R :=
  let x : R := ![0,0,1,101,293,69] i+361*(j.val:R)
  if i=0 then (1,x) else (x,1)

set_option maxHeartbeats 2000000 in
/-- Exact computation over all 361 lifts of each marked class modulo 361. This classifies
the valuation test alone; its six surviving directions need not have rational lifts. -/
theorem unique_digit : ∀ (i : Fin 6) (j : Fin 361),
    passes (chart i j).1 (chart i j).2=true ↔ j.val=![0,0,0,277,7,353] i := by
  decide +kernel

/-- Any primitive row whose coordinates have this projective reduction has the stated digit. -/
theorem row_digit {q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow 152551 8727992 q 1)
    (i : Fin 6) (j : Fin 361) (a : R) (hu : IsUnit a)
    (hm : (q.num:R)=a*(chart i j).1) (hn : (q.den:R)=a*(chart i j).2) :
    j.val=![0,0,0,277,7,353] i := by
  have h := row_passes qp q1 row
  rw [hm,hn,passes_scale _ _ _ hu] at h
  exact (unique_digit i j).mp h

#print axioms row_passes
#print axioms passes_scale
#print axioms unique_digit
#print axioms row_digit

end OMA.SemiMagicCubes.SlopeQuarticScale133Digits
