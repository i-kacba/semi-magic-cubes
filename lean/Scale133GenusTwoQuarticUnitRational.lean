import Scale133GenusTwoQuarticUnitData
import Scale133GenusTwoQuarticCubicDescent
import Mathlib.RingTheory.Coprime.Lemmas

/-! The two conic equations for the concrete unit descend from any cubic
number field to the same explicit rational quartic. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitQuartic
open Polynomial QuarticDescent
noncomputable section

def polynomial : ℚ[X] :=
  C 1517481*X^4+C 49506814*X^3+C 81596433*X^2+C 1720500*X+C 40805672

def Normal (R : Type) [Field R] [CharZero R] : Prop :=
  ∃ a b c : R, 1147*form (six CubicUnitData.Triple.y) a b c=1 ∧
    form (six CubicUnitData.Triple.z) a b c=4*form (six CubicUnitData.Triple.y) a b c

theorem leading_nonsquare : ¬IsSquare (1517481:ℚ) := by norm_num

theorem poly_facts : polynomial.natDegree=4 ∧ polynomial.leadingCoeff=1517481 := by
  have hd : polynomial.natDegree=4 := by unfold polynomial; compute_degree!
  exact ⟨hd,by rw [←coeff_natDegree,hd]; norm_num [polynomial,coeff_add,coeff_C_mul,coeff_X_pow]⟩

theorem eval_poly {R : Type} [Field R] [CharZero R] (x : R) : aeval x polynomial=quart x := by
  simp only [polynomial,quart,map_add,map_mul,map_pow,aeval_X,map_ofNat]

theorem normal_iff {R : Type} [Field R] [CharZero R] (no : ∀ s : R, s^2≠1517481) :
    Normal R ↔ ∃ t y : R, y≠0 ∧ y^2=quart t := by
  have fn : (factor:R)≠0 := by exact_mod_cast constants_ne.2.1
  constructor
  · rintro ⟨a,b,c,h,f⟩
    have d := conic_frame a b c
    rw [f,sub_self] at d
    have cone : b^2=a*c := sub_eq_zero.mp <|
      (mul_eq_zero.mp d.symm).resolve_left (by exact_mod_cast constants_ne.2.2)
    have E := cover_frame a b c
    rw [h,cone,sub_self,mul_zero,add_zero] at E
    have cn : c≠0 := by
      intro z
      have bn : b=0 := by apply eq_zero_of_pow_eq_zero (n:=2); simpa [z] using cone
      rw [z,bn] at E
      simp only [tern,zero_pow (by decide : 2≠0),mul_zero,add_zero] at E
      have nz : (factor:R)*a≠0 := fun e => by
        have g : (factor:R)^2*(1517481*a^2)=0 := by linear_combination 1517481*(factor:R)*a*e
        rw [g] at E; exact one_ne_zero E
      apply no (((factor:R)*a)⁻¹)
      rw [inv_pow,inv_eq_one_div,div_eq_iff (pow_ne_zero _ nz)]
      linear_combination E
    let t := b/c
    have ba : b=t*c := (div_mul_cancel₀ _ cn).symm
    have aa : a=t^2*c := by
      apply mul_right_cancel₀ cn
      rw [←cone,ba,mul_pow]; ring
    have eq : 1=((factor:R)*c)^2*quart t := by
      rw [aa,ba] at E
      dsimp only [tern,quart] at E ⊢
      linear_combination E
    refine ⟨t,((factor:R)*c)⁻¹,inv_ne_zero (mul_ne_zero fn cn),?_⟩
    rw [inv_pow,inv_eq_one_div,div_eq_iff (pow_ne_zero _ (mul_ne_zero fn cn))]
    simpa only [mul_comm] using eq
  · rintro ⟨t,y,yn,eq⟩
    let c := ((factor:R)*y)⁻¹
    let b := t*c
    let a := t^2*c
    have cone : b^2=a*c := by dsimp [a,b]; ring
    have val : (factor:R)^2*tern a b c=1 := by
      have hv : tern a b c=c^2*quart t := by dsimp [a,b,tern,quart]; ring
      rw [hv,←eq]
      dsimp [c]
      field_simp
    refine ⟨a,b,c,?_,?_⟩
    · rw [cover_frame,val,cone,sub_self,mul_zero,add_zero]
    · apply sub_eq_zero.mp
      rw [conic_frame,cone,sub_self,mul_zero]

def binary {R : Type} [CommRing R] (P : Fin 5 → ℤ) (n d : R) : R :=
  (P 0:R)*n^4+(P 1:R)*n^3*d+(P 2:R)*n^2*d^2+(P 3:R)*n*d^3+(P 4:R)*d^4

def coeffsH : Fin 5 → ℤ := ![1517481,49506814,81596433,1720500,40805672]

theorem quart_eq_binary {R : Type} [CommRing R] (t : R) : quart t=binary coeffsH t 1 := by
  simp [quart,binary,coeffsH]

theorem projective_residue : ∃ p : ℕ, 1<p ∧ ∀ a b : ZMod p,
    binary coeffsH a b=0 → a=0 ∧ b=0 := by
  exact ⟨19,by decide,by decide +kernel⟩

theorem rational_no_root (P : Fin 5 → ℤ) {p : ℕ} (hp : 1<p)
    (test : ∀ a b : ZMod p, binary P a b=0 → a=0 ∧ b=0)
    (x : ℚ) : binary P x 1≠0 := by
  intro eq
  let : NeZero p := ⟨by omega⟩
  let : Fact (1<p) := ⟨hp⟩
  have dn : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  have xn : (x.num:ℚ)=x*x.den := (eq_div_iff dn).mp (Rat.num_div_den x).symm |>.symm
  have hom : binary P (x.num:ℚ) (x.den:ℚ)=binary P x 1*(x.den:ℚ)^4 := by
    rw [xn]; unfold binary; ring
  have rat : binary P (x.num:ℚ) (x.den:ℚ)=0 := by rw [hom,eq,zero_mul]
  have int : binary P x.num (x.den:ℤ)=0 := by
    dsimp only [binary] at rat ⊢
    exact_mod_cast rat
  have mod := congrArg (Int.castRingHom (ZMod p)) int
  simp only [binary,map_add,map_mul,map_pow,map_natCast,map_intCast,map_zero] at mod
  obtain ⟨a,b⟩ := test (x.num:ZMod p) (x.den:ZMod p) mod
  obtain ⟨v,w,bez⟩ := x.isCoprime_num_den
  have bad := congrArg (Int.castRingHom (ZMod p)) bez
  simp only [map_add,map_mul,map_natCast,map_one] at bad
  change (v:ZMod p)*(x.num:ZMod p)+(w:ZMod p)*(x.den:ZMod p)=1 at bad
  rw [a,b,mul_zero,mul_zero,add_zero] at bad
  exact zero_ne_one bad

theorem rational_nonzero (x : ℚ) : quart x≠0 := by
  obtain ⟨p,hp,test⟩ := projective_residue
  rw [quart_eq_binary]
  exact rational_no_root coeffsH hp test x

theorem rational_iff {S : Type} [Field S] [CharZero S] [FiniteDimensional ℚ S]
    (hd : Module.finrank ℚ S=3) : Normal S ↔ ∃ t y : ℚ, y^2=quart t := by
  have ns : ∀ a : S, a^2≠1517481 := by
    intro a ha
    obtain ⟨b,hb⟩ := square_descends hd a (r:=1517481) (by simpa only [map_ofNat] using ha)
    exact leading_nonsquare ⟨b,hb.symm.trans (pow_two _)⟩
  rw [normal_iff ns]
  constructor
  · rintro ⟨t,y,_,hy⟩
    obtain ⟨a,b,h⟩ := affine_cubic_descent hd polynomial poly_facts.1
      (poly_facts.2 ▸ leading_nonsquare) t y ((eval_poly t).symm ▸ hy)
    exact ⟨a,b,by simpa [polynomial,quart] using h⟩
  · rintro ⟨t,y,hy⟩
    have yn : y≠0 := fun e => rational_nonzero t (hy.symm.trans (by simp [e]))
    refine ⟨(t:S),(y:S),by exact_mod_cast yn,?_⟩
    have e := congrArg (Rat.castHom S) hy
    simpa only [quart,map_add,map_mul,map_pow,map_ofNat,Rat.coe_castHom] using e

#print axioms polynomial
#print axioms Normal
#print axioms leading_nonsquare
#print axioms poly_facts
#print axioms eval_poly
#print axioms normal_iff
#print axioms binary
#print axioms coeffsH
#print axioms quart_eq_binary
#print axioms rational_no_root
#print axioms projective_residue
#print axioms rational_nonzero
#print axioms rational_iff

end
end OMA.SemiMagicCubes.Scale133Global.UnitQuartic
