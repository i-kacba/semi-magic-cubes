import Scale133GenusTwoLocalSieve
import Scale133GenusTwoPoints
import Scale133GenusTwoHeight

/-! Explicit global inputs for the finite sieve and the remaining cofactor in each height branch. -/

namespace OMA.SemiMagicCubes.Scale133Local

open Scale133GenusTwo

private theorem point_of_rhs {F : Type} [Field F] {k x y : F} (good : (curve k).Δ≠0)
    (h : y^2=x^3+(3*x-k)^2) : ∃ P : (curve k).Point, raw P=some (x,y) := by
  have eq := ((curve k).equation_iff x y).mpr (by
    simp only [curve,zero_mul,add_zero]
    linear_combination h)
  exact ⟨.some x y (((curve k).equation_iff_nonsingular_of_Δ_ne_zero good).mp eq),rfl⟩

/-- At every certified embedding the chart of an actual row gives a nonsingular local point. -/
theorem local_point {p : ℕ} [Fact p.Prime] {S : Sieve p} (v : S.Valid)
    {t a b c w : ZMod p} (t₃ : t^3=152551) (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) :
    ∃ P : (curve S.k).Point, raw P=project S.k t (rowMark a b c w) := by
  by_cases hw : w=0
  · simp only [rowMark,if_pos hw,project]; apply point_of_rhs v.good; ring
  by_cases hc : c=0
  · simp only [rowMark,if_neg hw,if_pos hc,project]; apply point_of_rhs v.good; ring
  let s := (a/w)^3
  let u := a*b/(c*w)
  simp only [rowMark,if_neg hw,if_neg hc,project]
  change ∃ P, raw P=if u+t=0 then none else
    some (S.k*t*u/(u+t)^2,S.k*(2*s+152551-u^3)/(u+t)^3)
  split
  · exact ⟨0,rfl⟩
  next pole =>
    apply point_of_rhs v.good
    apply elliptic_image pole
    obtain ⟨eb,ec,_⟩ := Sieve.normalized_cells v a b c w bg cg hw
    change (b/w)^3=s+152551 at eb
    change (c/w)^3=s+8727992 at ec
    have fiber : s*(s+152551)=u^3*(s+8727992) := by
      rw [←eb,←ec]; dsimp [s,u]; field_simp [hc,hw]
    have m : (S.k+2)*t^3=4*8727992-2*152551 := by rw [t₃]; linear_combination v.model
    have t₆ : t^6=152551^2 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,t₃]
    rw [m,t₆]
    linear_combination 4*fiber

/-- Spanning modulo two suffices at every two-power level, without an odd-index hypothesis. -/
theorem lift_span {G : Type*} [AddCommGroup G] {A B : G}
    (span : ∀ R : G, ∃ i j : Fin 2, ∃ Q : G, R=i.val • A+j.val • B+2 • Q) (n : ℕ) (R : G) :
    ∃ i j : Fin (2^n), ∃ Q : G, R=i.val • A+j.val • B+(2^n:ℕ) • Q := by
  induction n generalizing R with
  | zero => exact ⟨⟨0,by decide⟩,⟨0,by decide⟩,R,by simp⟩
  | succ n ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,Q,h⟩ := span R
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,T,f⟩ := ih Q
    refine ⟨⟨a+2*i,by rw [pow_succ]; omega⟩,⟨b+2*j,by rw [pow_succ]; omega⟩,T,?_⟩
    change R=(a+2*i) • A+(b+2*j) • B+(2^(n+1):ℕ) • T
    rw [h,f,pow_succ]
    simp only [add_nsmul,mul_nsmul,nsmul_add]
    rw [smul_comm i (2:ℕ) A,smul_comm j (2:ℕ) B]
    abel

/-- The good-reduction maps needed for the row and its two marked generators. -/
def Specializes {G : Type*} [AddCommGroup G] (R A B : G) {p : ℕ} [Fact p.Prime]
    (S : Sieve p) (a b c w : ℕ) : Prop :=
  ∀ t ∈ [S.tau₁,S.tau₂], ∃ f : G →+ (curve S.k).Point,
    raw (f R)=project S.k t (rowMark (a:ZMod p) b c w) ∧
    raw (f A)=project S.k t knownA ∧ raw (f B)=project S.k t knownB

theorem common_from_global {G : Type*} [AddCommGroup G] (R A B : G)
    (span : ∀ X : G, ∃ i j : Fin 2, ∃ Q : G, X=i.val • A+j.val • B+2 • Q)
    {a b c w : ℕ} (f : Specializes R A B sieve571 a b c w)
    (g : Specializes R A B sieve1213 a b c w) (h : Specializes R A B sieve1321 a b c w)
    (k : Specializes R A B sieve1741 a b c w) :
    ∃ i j : Fin 64, CommonRep a b c w i j ∧ sieve1213.RepRow a b c w i j := by
  obtain ⟨i,j,Q,e⟩ := lift_span span 6 R
  change R=i.val • A+j.val • B+64 • Q at e
  exact ⟨i,j,⟨Sieve.localRep_of_maps e f,Sieve.localRep_of_maps e h,Sieve.localRep_of_maps e k⟩,
    Sieve.localRep_of_maps e g⟩

abbrev coveredO : ℕ := 1321
abbrev coveredA : ℕ := 1313220631
abbrev coveredB : ℕ := 1313220631*1213

def remainingO := infinityModulus/coveredO
def remainingA := firstModulus/coveredA
def remainingB := secondModulus/coveredB

theorem product_splits :
    infinityModulus=coveredO*remainingO ∧ coveredO.Coprime remainingO ∧
    firstModulus=coveredA*remainingA ∧ coveredA.Coprime remainingA ∧
    secondModulus=coveredB*remainingB ∧ coveredB.Coprime remainingB := by decide +kernel

private theorem sep_dvd {a b c w D U N : ℕ} (h : D*a*b ≡ U*c*w [MOD N]) :
    N∣abscissaSeparation a b c w D U := by
  unfold abscissaSeparation
  rcases le_total (D*a*b) (U*c*w) with l|l
  · rw [max_eq_right l,min_eq_left l]; exact h.dvd'
  · rw [max_eq_left l,min_eq_right l]; exact h.symm.dvd'

/-- The remaining arithmetic divisors have 51, 86 and 86 prime factors.
All four finite maps, the three allowed coefficient pairs, and the factors already
covered here are discharged before calling the earlier numeric height theorem. -/
theorem height_with_remaining {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (diffA : 103*a*b≠660*c*w) (diffB : 1857*a*b≠20470*c*w)
    (global : ∃ i j : Fin 64, CommonRep a b c w i j ∧ sieve1213.RepRow a b c w i j)
    (restO : CommonRep a b c w 0 0 → remainingO∣w)
    (restA : CommonRep a b c w 1 0 → remainingA∣abscissaSeparation a b c w 103 660)
    (restB : CommonRep a b c w 0 1 → remainingB∣abscissaSeparation a b c w 1857 20470) :
    10^183 < w := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,r,t⟩ := global
  change CommonRep a b c w i j at r
  change sieve1213.RepRow a b c w i j at t
  obtain ⟨eO,o,eA,A,eB,B⟩ := product_splits
  apply height_from_marked_certificate hw bg cg diffA diffB
  rcases row_classes64 bg cg hi hj r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [eO]; exact Or.inl (o.mul_dvd_of_dvd_of_dvd (Sieve.branchO valid1321 bg cg r.2.1 (by decide)) (restO r))
  · rw [eA]; exact Or.inr (Or.inl (A.mul_dvd_of_dvd_of_dvd (sep_dvd (localA_product bg cg r)) (restA r)))
  · have f := (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime coveredA 1213)).mp
      ⟨localB_product bg cg r,Sieve.branchB valid1213 bg cg t (by decide) (by decide)⟩
    rw [eB]; exact Or.inr (Or.inr (B.mul_dvd_of_dvd_of_dvd (sep_dvd f) (restB r)))

/-- The finite conclusion applies to the actual normalized compatible bases. -/
theorem compatible_zero_character {T : ℚ} (h : ThirdRowDenominator.Compatible T) :
    ∃ a b c w : ℕ, 0<w ∧ T.num.natAbs=a^3 ∧ T.den=133*w^3 ∧
      (sieve1321.pair (rowMark (a:ZMod 1321) b c w)=0 ↔ 1321∣w) ∧
      ¬sieve571.RepRow a b c w 1 1 := by
  obtain ⟨_,a,b,c,w,hw,ha,hd,bg,cg⟩ := ThirdRowDenominator.compatible_iff.mp h
  exact ⟨a,b,c,w,hw,ha,hd,zero_character_iff bg cg,never_sum_at571 bg cg⟩

#print axioms local_point
#print axioms lift_span
#print axioms common_from_global
#print axioms product_splits
#print axioms height_with_remaining
#print axioms compatible_zero_character

end OMA.SemiMagicCubes.Scale133Local
