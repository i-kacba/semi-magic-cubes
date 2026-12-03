import SlopeQuarticInert

/-! Congruence restrictions for three concrete positive cube classes. -/

namespace OMA.SemiMagicCubes.SlopeQuarticControls

open RowSlopeSquare SlopeQuarticFibers SlopeQuarticIntegral SlopeQuarticLocalClasses SlopeQuarticInert

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem class_of_factor (p j : ℕ) [hp : Fact p.Prime] {a : ℤ} {C : ℚ}
    (unit : (a:ZMod p)≠0) (e : C=(p:ℚ)^j*a) : charAt p C=(j:ZMod 3) := by
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have an : (a:ℚ)≠0 := by exact_mod_cast (show a≠0 from fun z => unit (by simp [z]))
  have nd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mp unit
  have self : padicValRat p (p:ℚ)=1 := by
    rw [show (p:ℚ)=((p:ℤ):ℚ) by norm_num,padicValRat.of_int,padicValInt_self]
    norm_num
  rw [charAt,e,padicValRat.mul (pow_ne_zero _ pn) an,padicValRat.pow,self,
    padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd]
  simp

/-- At scale 133 every actual slope belongs to one of six projective residue classes at 19. -/
theorem scale133_at19 {q : ℚ} (qp : 0<q) (q1 : q<1) (row : HasRow 152551 8727992 q 1) :
    let m : ZMod 19 := q.num
    let n : ZMod 19 := q.den
    n=0 ∨ m=0 ∨ m=n ∨ m=6*n ∨ m=8*n ∨ m=12*n := by
  let k : ℚ := 65624/1147
  have row' : HasRow 152551 (152551*k) q 1 := by norm_num [k]; exact row
  have pt := (slopes_double_gap (by norm_num : (0:ℚ)<152551) qp q1).mpr row'
  have chi := class_of_factor 19 1 (a:=16058) (C:=2*152551) (by decide) (by norm_num)
  have sup := projective_support (p:=19) (u:=65624) (v:=1147) (m:=q.num) (n:=q.den)
    (by decide) (by exact_mod_cast q.den_pos) (by
      unfold goodShape SlopeQuarticIntegral.norm; decide) (rat_primitive _ _) (by
      simpa only [Int.cast_natCast,Rat.num_div_den,Int.cast_ofNat,k] using pt)
    (show charAt 19 (2*152551)≠0 from chi ▸ (by decide))
  have table : ∀ a b : ZMod 19, direction a b*pole 65624 1147 a b*norm a b=0 →
      b=0 ∨ a=0 ∨ a=b ∨ a=6*b ∨ a=8*b ∨ a=12*b := by decide +kernel
  apply table
  simpa only [Int.cast_natCast,Int.cast_ofNat] using sup

/-- Every further member of this class reduces to 2 on the affine slope chart modulo 5. -/
theorem common_at5 {q : ℚ} (pt : q ∈ slopesInClass (39178597/5855629) 14463403630) :
    (5:ℤ) ∣ q.num-2*q.den := by
  have ch := class_of_factor 5 1 (a:=2892680726) (C:=14463403630) (by decide) (by norm_num)
  have z := pole_power (p:=5) (m:=q.num) (n:=q.den) (u:=39178597) (v:=5855629) (by decide)
    (by decide) (by exact_mod_cast q.den_pos) (by unfold goodShape SlopeQuarticIntegral.norm; decide)
    (rat_primitive _ _) (by simpa only [Int.cast_ofNat,Int.cast_natCast,Rat.num_div_den] using pt)
    (show charAt 5 14463403630≠0 from ch ▸ (by decide))
  rw [ch] at z
  change (5:ℤ)^1 ∣ _ at z
  rw [pow_one] at z
  omega

/-- The two rows agree modulo five and give distinct projective slopes modulo twenty-five. -/
theorem two_at5 :
    let S := slopesInClass (39178597/5855629) 14463403630
    (19/37:ℚ) ∈ S ∧ (151/463:ℚ) ∈ S ∧ ¬(25:ℤ)∣19*463-151*37 := by
  refine ⟨⟨32263164/11403067,11403067/7902,?_⟩,
    ⟨61259544/17954677,17954677/9168,?_⟩,by decide⟩ <;>
    norm_num [OnBranch,classPolynomial,disc,branch]

/-- At this ratio every slope in the marked class is 13 modulo 25 in its reduced coordinates. -/
theorem common_at25 {q : ℚ} (pt : q ∈ slopesInClass (5306/703) 35150) :
    (25:ℤ) ∣ q.num-13*q.den := by
  have ch := class_of_factor 5 2 (a:=1406) (C:=35150) (by decide) (by norm_num)
  have z := pole_power (p:=5) (m:=q.num) (n:=q.den) (u:=5306) (v:=703) (by decide)
    (by decide) (by exact_mod_cast q.den_pos) (by unfold goodShape SlopeQuarticIntegral.norm; decide)
    (rat_primitive _ _) (by simpa only [Int.cast_ofNat,Int.cast_natCast,Rat.num_div_den] using pt)
    (show charAt 5 35150≠0 from ch ▸ (by decide))
  rw [ch] at z
  change (25:ℤ) ∣ _ at z
  omega

theorem marked_at25 : (1/2:ℚ) ∈ slopesInClass (5306/703) 35150 := by
  exact ⟨4209/1406,703/39,by norm_num [OnBranch,classPolynomial,disc,branch]⟩

#print axioms scale133_at19
#print axioms common_at5
#print axioms two_at5
#print axioms common_at25
#print axioms marked_at25

end OMA.SemiMagicCubes.SlopeQuarticControls
