import SlopeScale133Height
import SlopeGapGrid133
import SlopeExcessScale

/-! Scale recognition from a single common slope and its consequence for the scale-133 shape. -/

namespace OMA.SemiMagicCubes.SlopeScaleRecognition

open RowSlopeSquare SlopeQuarticFibers

theorem scale_row {H K q v c : ℚ} (hc : 0<c) (row : HasRow H K q v) :
    HasRow (c^3*H) (c^3*K) q v := by
  obtain ⟨x,d,hx,hd,b,z⟩ := row
  refine ⟨c*x,c*d,mul_pos hc hx,mul_pos hc hd,?_,?_⟩
  · linear_combination c^3*b
  · linear_combination c^3*z

theorem scale_row_iff {H K q v c : ℚ} (hc : 0<c) :
    HasRow (c^3*H) (c^3*K) q v ↔ HasRow H K q v := by
  refine ⟨fun h => ?_,scale_row hc⟩
  have inv := scale_row (inv_pos.mpr hc) h
  simpa only [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 hc.ne'),one_mul] using inv

/-- At fixed gap ratio, two positive scales that realize one common slope differ by a cube. -/
theorem common_scale {H J k q : ℚ} (hH : 0<H) (hJ : 0<J) (hq : 0<q) (hq1 : q<1)
    (a : HasRow H (H*k) q 1) (b : HasRow J (J*k) q 1) : ∃ c : ℚ, 0<c ∧ H=c^3*J := by
  obtain ⟨y,d,py,pd,e⟩ := (row_iff_quartic hH hq hq1).mp a
  obtain ⟨z,f,pz,pf,j⟩ := (row_iff_quartic hJ hq hq1).mp b
  rw [←ordinate_unique py pz] at j
  refine ⟨d/f,div_pos pd pf,?_⟩
  rw [←e,←j,div_pow]; field_simp

def MeetsGrid (H K : ℚ) : Prop :=
  ∃ q : ℚ, 0<q ∧ q<1 ∧ HasRow H K q 1 ∧ q.den ∣ 459368

/-- At this gap ratio the grid recognizes exactly one positive rational cube class of scales. -/
theorem grid_recognizes {H K : ℚ} (kp : 0<K) (ratio : H/K=1147/65624) :
    MeetsGrid H K ↔ ∃ c : ℚ, 0<c ∧ H=c^3*152551 ∧ K=c^3*8727992 := by
  constructor
  · rintro ⟨q,hq,hq1,row,grid⟩
    have Hval := (div_eq_iff kp.ne').mp ratio
    have hp : 0<H := Hval ▸ mul_pos (by norm_num) kp
    have ke : K=H*(65624/1147) := by rw [Hval]; ring
    have cases := (SlopeGapGrid133.grid_iff_known kp ratio hq hq1 row).mp grid
    have base : HasRow 152551 8727992 q 1 := cases.elim
      (fun e => e ▸ SlopeScale133Height.attained.1) (fun e => e ▸ SlopeScale133Height.attained.2)
    rw [ke] at row
    obtain ⟨c,hc,scale⟩ := common_scale hp (by norm_num : (0:ℚ)<152551) hq hq1 row
      (by norm_num; exact base)
    exact ⟨c,hc,scale,by rw [ke,scale]; ring⟩
  · rintro ⟨c,hc,rfl,rfl⟩
    exact ⟨1/8,by norm_num,by norm_num,scale_row hc SlopeScale133Height.attained.1,by decide +kernel⟩

/-- Once one slope hits the grid, all slopes at that scale obey the strengthened cutoff. -/
theorem recognized_small_den_iff {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (hit : MeetsGrid H K) (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1) :
    q.den < 662716308 ↔ q=1/8 ∨ q=31/182 := by
  obtain ⟨c,hc,rfl,rfl⟩ := (grid_recognizes kp ratio).mp hit
  exact SlopeScale133Height.small_den_iff hq hq1 ((scale_row_iff hc).mp row)

/-- Even on an unrecognized scale, a third slope has an excess prime on the known
grid, with exponent fixed modulo three by the outer gap K. -/
theorem third_excess_congruence {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1) (a : q≠1/8) (b : q≠31/182) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (459368:ℕ).factorization p<q.den.factorization p ∧
      (q.den.factorization p : ℤ)%3=padicValRat p K%3 := by
  obtain ⟨p,hp,sp,ex⟩ := SlopeGapGrid133.third_excess kp ratio hq hq1 row a b
  let _ : Fact p.Prime := ⟨hp⟩
  have dvd : (H/K).den ∣ 459368 := by rw [ratio]; decide +kernel
  have le := (Nat.factorization_prime_le_iff_dvd (H/K).den_ne_zero (by decide : (459368:ℕ)≠0)).mpr dvd p hp
  exact ⟨p,hp,sp,ex,(SlopeExcessScale.denominator_congruence hq hq1 row (le.trans_lt ex)).2⟩

#print axioms third_excess_congruence
#print axioms scale_row
#print axioms scale_row_iff
#print axioms common_scale
#print axioms grid_recognizes
#print axioms recognized_small_den_iff

end OMA.SemiMagicCubes.SlopeScaleRecognition
