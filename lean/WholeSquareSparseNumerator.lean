import WholeSquareMomentNumerator
import RowPrimePatternControl
import SixGapSharpness

/-! A split phase with an arbitrarily deep numerator and unit moment readouts. -/
namespace OMA.SemiMagicCubes.WholeSquareSparseNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareQuarticNumerator (numerator)
open WholeSquareQuarticNumeratorWidth (uncovered)
open WholeSquareCofactorCenterMoment (defect)
open WholeSquareCofactorCenterCRT (total)
open WholeSquareOrdinaryTransversals (even odd ordinary)
open WholeSquareMomentNumerator
open scoped BigOperators

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "P" => ℤ_[13]
local notation "F" => ZMod 13

def index (i j : Fin 3) : ℤ := 3*(i.val : ℤ)+(j.val : ℤ)

def values (s : ℕ) : Grid ℤ := fun i j => 27*(1+(13:ℤ)^s*index i j)

def approximant (s : ℕ) (w : ℤ) : Grid ℤ :=
  fun i j => 3*w^(phase i j)*(1+9*(13:ℤ)^s*index i j)

private theorem distinct_indices {i j k l : Fin 3} (h : (i,j) ≠ (k,l)) :
    ((27*(index i j-index k l) : ℤ) : F) ≠ 0 :=
  (by decide +kernel : ∀ i j k l : Fin 3, (i,j) ≠ (k,l) →
    ((27*(index i j-index k l) : ℤ) : F) ≠ 0) i j k l h

private theorem eq_of_dvd_sub {x y : ℤ} {s : ℕ} (h : (13:ℤ)^s ∣ x-y) :
    (x : ZMod (13^s)) = (y : ZMod (13^s)) := by
  have hh : ((13^s : ℕ) : ℤ) ∣ x-y := by exact_mod_cast h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  exact sub_eq_zero.mp (by simpa only [Int.cast_sub] using z)

private theorem approx_red {s : ℕ} (hs : 0 < s) {w : ℤ} (hw : (w : F)=3) (i j : Fin 3) :
    (approximant s w i j : F) = (seed i j : F) := by
  have z : (13:F)^s = 0 := by
    rw [show (13:F) = 0 by decide,zero_pow hs.ne']
  simp [approximant,seed,hw,z]

private theorem approx_cube {s : ℕ} (hs : 0<s) {w : ℤ}
    (hw : (13:ℤ)^(s+1) ∣ w^3-1) (i j : Fin 3) :
    (13:ℤ)^(s+1) ∣ approximant s w i j^3-values s i j := by
  let R := ZMod (13^(s+1))
  let q : R := 13^s
  have qc : (13:R)*q=0 := by
    have h : (Nat.castRingHom R) (13^(s+1))=0 := ZMod.natCast_self (13^(s+1))
    rw [map_pow,map_ofNat,pow_succ'] at h
    exact h
  have qs : q^2=0 := by
    obtain ⟨t,ht⟩ : ∃ t, s=t+1 := ⟨s-1,by omega⟩
    have qf : q=13*(13:R)^t :=
      (congrArg (fun e : ℕ => (13:R)^e) ht).trans (pow_succ' _ _)
    calc
      q^2 = (13*q)*(13:R)^t := by linear_combination q*qf
      _ = 0 := by rw [qc,zero_mul]
  have wc : (w : R)^3=1 := by
    have eq := eq_of_dvd_sub hw
    simpa only [Int.cast_pow,Int.cast_one] using eq
  have pc : ((w : R)^phase i j)^3=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,wc,one_pow]
  let x : R := (index i j : ℤ)
  have lin : (1+9*q*x)^3=1+q*x := by
    linear_combination 2*x*qc + (243*x^2+729*q*x^3)*qs
  have eq : ((approximant s w i j^3-values s i j : ℤ) : R) = 0 := by
    change (Int.castRingHom R) (approximant s w i j^3-values s i j) = 0
    simp only [approximant,values,map_sub,map_pow,map_mul,map_add,map_ofNat,map_one,
      Int.coe_castRingHom]
    change (3*(w:R)^phase i j*(1+9*q*x))^3-27*(1+q*x)=0
    rw [mul_pow,mul_pow,pc,lin]
    ring
  exact_mod_cast ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)

private theorem cube_depth {g : Grid ℤ} {s : ℕ}
    (h : ∀ i j, (13:ℤ)^(s+1) ∣ g i j^3-values s i j)
    {i j k l : Fin 3} (ne : (i,j) ≠ (k,l)) :
    padicValInt 13 (g i j^3-g k l^3) = s := by
  obtain ⟨t,ht⟩ := dvd_sub (h i j) (h k l)
  have fact : g i j^3-g k l^3 = (13:ℤ)^s*(27*(index i j-index k l)+13*t) := by
    rw [pow_succ] at ht
    dsimp [values] at ht
    linear_combination ht
  rw [fact]
  apply SixGapSharpness.padicValInt_eq (dvd_mul_right _ _)
  rw [pow_succ]
  intro div
  have d : (13:ℤ) ∣ 27*(index i j-index k l)+13*t :=
    (mul_dvd_mul_iff_left (pow_ne_zero s (by decide : (13:ℤ)≠0))).mp div
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr d
  apply distinct_indices ne
  simpa only [Int.cast_add,Int.cast_mul,show ((13:ℤ):F)=0 by decide,zero_mul,add_zero] using z

private theorem ne_of_depth {x : ℤ} {s : ℕ} (hs : 0<s) (h : padicValInt 13 x = s) : x ≠ 0 := by
  rintro rfl
  simp at h
  omega

private theorem ordinary_depth {g : Grid ℤ} {s : ℕ} (hs : 0<s)
    (red : ∀ i j, (g i j : F) = (seed i j : F))
    (h : ∀ i j, (13:ℤ)^(s+1) ∣ g i j^3-values s i j)
    {i j k l : Fin 3} (ne : (i,j) ≠ (k,l)) :
    (g i j-g k l ≠ 0) ∧
    padicValInt 13 (g i j-g k l) = if phase i j=phase k l then s else 0 := by
  let a := g i j
  let b := g k l
  let e := a^2+a*b+b^2
  have prod : a^3-b^3=(a-b)*e := by dsimp [e]; ring
  have depth : padicValInt 13 (a^3-b^3)=s := cube_depth h ne
  have nz : (a-b)*e ≠ 0 := prod ▸ ne_of_depth hs depth
  have an := left_ne_zero_of_mul nz
  have en := right_ne_zero_of_mul nz
  change a-b ≠ 0 ∧ _
  refine ⟨an,?_⟩
  by_cases same : phase i j=phase k l
  · have unit : ¬ (13:ℤ) ∣ e := by
      intro d
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr d
      have check : ∀ i j k l : Fin 3, phase i j=phase k l →
          (((seed i j)^2+seed i j*seed k l+(seed k l)^2 : ℤ) : F) ≠ 0 := by decide +kernel
      apply check i j k l same
      simpa only [e,a,b,Int.cast_pow,Int.cast_mul,Int.cast_add,red] using z
    rw [prod,padicValInt.mul an en,padicValInt.eq_zero_of_not_dvd unit,add_zero] at depth
    simpa only [if_pos same] using depth
  · have unit : ¬ (13:ℤ) ∣ a-b := by
      intro d
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr d
      have check : ∀ i j k l : Fin 3, phase i j≠phase k l →
          ((seed i j-seed k l : ℤ) : F) ≠ 0 := by decide +kernel
      exact check i j k l same (by simpa only [a,b,Int.cast_sub,red] using z)
    rw [if_neg same]
    exact padicValInt.eq_zero_of_not_dvd unit

private theorem axes_depth {g : Grid ℤ} {s : ℕ} (hs : 0<s)
    (red : ∀ i j, (g i j : F) = (seed i j : F))
    (h : ∀ i j, (13:ℤ)^(s+1) ∣ g i j^3-values s i j) :
    SixGaps.gapProduct g ≠ 0 ∧ padicValInt 13 (SixGaps.gapProduct g)=6*s ∧
      rootSteps g ≠ 0 ∧ padicValInt 13 (rootSteps g)=6*s := by
  have cs (i j k l : Fin 3) (ne : (i,j) ≠ (k,l)) :=
    cube_depth h ne
  have cn (i j k l : Fin 3) (ne : (i,j) ≠ (k,l)) :=
    ne_of_depth hs (cs i j k l ne)
  have os (i j k l : Fin 3) (ne : (i,j) ≠ (k,l)) :=
    (ordinary_depth hs red h ne).2
  have on (i j k l : Fin 3) (ne : (i,j) ≠ (k,l)) :=
    (ordinary_depth hs red h ne).1
  unfold SixGaps.gapProduct rootSteps WholeSquareLineContentHeight.allRootSteps
    WholeSquareLineContentHeight.rootStepProduct
  simp only [Fin.prod_univ_three,SixGaps.gap,SixGaps.transpose,indexPair,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  have C : ∀ i j k l : Fin 3, (i,j) ≠ (k,l) →
      (g i j^3-g k l^3 ≠ 0 ∧ padicValInt 13 (g i j^3-g k l^3)=s) :=
    fun i j k l h => ⟨cn i j k l h,cs i j k l h⟩
  have O : ∀ i j k l : Fin 3, (i,j) ≠ (k,l) →
      (g i j-g k l ≠ 0 ∧ padicValInt 13 (g i j-g k l)=if phase i j=phase k l then s else 0) :=
    fun i j k l h => ⟨on i j k l h,os i j k l h⟩
  constructor
  · repeat' first | apply mul_ne_zero | exact (C _ _ _ _ (by decide)).1
  constructor
  · repeat' rw [padicValInt.mul (by repeat' first | apply mul_ne_zero |
        exact (C _ _ _ _ (by decide)).1) (by repeat' first | apply mul_ne_zero |
        exact (C _ _ _ _ (by decide)).1)]
    repeat' rw [(C _ _ _ _ (by decide)).2]
    omega
  constructor
  · repeat' first | apply mul_ne_zero | exact (O _ _ _ _ (by decide)).1
  · repeat' rw [padicValInt.mul (by repeat' first | apply mul_ne_zero |
        exact (O _ _ _ _ (by decide)).1) (by repeat' first | apply mul_ne_zero |
        exact (O _ _ _ _ (by decide)).1)]
    repeat' rw [(O _ _ _ _ (by decide)).2]
    simp [phase,Matrix.cons_val_two]
    omega

/-- A concrete cross-parity agreement survives the unit energy test. -/
theorem sparse_cross_depth (s : ℕ) {w : ℤ} (hw : (w : F)=3) :
    padicValInt 13 (odd (approximant s w) 0-even (approximant s w) 1)=s := by
  have eq : odd (approximant s w) 0-even (approximant s w) 1 =
      (13:ℤ)^s*(27*(1-w)) := by
    norm_num [even,odd,ordinary,approximant,phase,index,Matrix.cons_val_two]
    ring
  have un : ¬ (13:ℤ) ∣ 27*(1-w) := by
    intro h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr h
    push_cast at e
    rw [hw] at e
    exact (by decide : (27:F)*(1-3) ≠ 0) e
  rw [eq]
  apply SixGapSharpness.padicValInt_eq (dvd_mul_right _ _)
  rw [pow_succ]
  exact fun h => un ((mul_dvd_mul_iff_left (pow_ne_zero s (by decide : (13:ℤ)≠0))).mp h)

private theorem positive_numerator {g : Grid ℤ} (h : SixGaps.gapProduct g ≠ 0) :
    0 < numerator g 1 := by
  unfold numerator WholeSquareGapRemainder.remainder
  have d := Int.gcd_dvd_left ((SixGaps.gapProduct g)^2)
    ((1:ℤ)*WholeSquareQuarticNumerator.weight g)
  have eq := Int.ediv_mul_cancel d
  exact pos_of_mul_pos_left (eq.symm ▸ sq_pos_of_ne_zero h) (by positivity)

/-- At every depth the additive values have actual 13-adic cube roots in the
chosen phase. The integer approximants realize the exact numerator valuation
and leave at least four copies of the depth after every moment-times-gap carrier. -/
theorem arbitrary_depth {s : ℕ} (hs : 0<s) :
    SixGapSharpness.IsAdditive (values s) ∧
    (∃ roots : Grid P, ∀ i j,
      roots i j^3=(values s i j : P) ∧ PadicInt.toZMod (roots i j)=(seed i j : F)) ∧
    ∃ (g : Grid ℤ) (r : ℤ), total g=3*r ∧
      (∀ i j, (g i j : F) = (seed i j : F) ∧ (13:ℤ)^(s+1) ∣ g i j^3-values s i j) ∧
      padicValInt 13 (numerator g 1)=6*s ∧
      padicValInt 13 (odd g 0-even g 1)=s ∧
      (∀ i j k l : Fin 3, (i,j) ≠ (k,l) →
        4*s ≤ padicValInt 13 (uncovered g (defect g r*(g i j-g k l)))) := by
  obtain ⟨w,hw,-,w9⟩ := SplitGap.lift_inverse (p := 13) (c := 9)
    (by decide) (by decide) (N := s+1) (by omega)
  have w3 : (w : F)=3 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr w9
    push_cast at e
    have eq : (w:F)*9=3*9 := by
      rw [show (3:F)*9=1 by decide]
      exact sub_eq_zero.mp e
    exact mul_right_cancel₀ (by decide : (9:F)≠0) eq
  let g := approximant s w
  have red (i j : Fin 3) : (g i j : F) = (seed i j : F) := approx_red hs w3 i j
  have cube (i j : Fin 3) : (13:ℤ)^(s+1) ∣ g i j^3-values s i j := approx_cube hs hw i j
  let r := ∑ i : Fin 3, ∑ j : Fin 3, w^(phase i j)*(1+9*(13:ℤ)^s*index i j)
  have rr : total g=3*r := by
    simp only [total,g,approximant,r,Finset.mul_sum,mul_assoc]
  obtain ⟨kn,dn,mn,-,-,-,-⟩ := sparse_readouts red rr
  obtain ⟨δn,δd,jn,jd⟩ := axes_depth hs red cube
  have nd : padicValInt 13 (numerator g 1)=6*s := by
    rw [numerator_depth δn (fun e => kn (e.symm ▸ dvd_zero _))
      (fun e => dn (e.symm ▸ dvd_zero _)) jn, δd,jd,
      padicValInt.eq_zero_of_not_dvd kn,padicValInt.eq_zero_of_not_dvd dn]
    omega
  refine ⟨?_,?_,g,r,rr,fun i j => ⟨red i j,cube i j⟩,nd,sparse_cross_depth s w3,?_⟩
  · intro i j
    simp [values,index]
    ring
  · have lift (i j : Fin 3) : ∃ t : P, t^3=(values s i j : P) ∧
        PadicInt.toZMod t=(seed i j : F) := by
      have powdiv : (13:ℤ)^1 ∣ 13^(s+1) := pow_dvd_pow _ (by omega)
      have div : (13:ℤ) ∣ g i j^3-values s i j := by simpa using powdiv.trans (cube i j)
      have der : ((3*g i j^2 : ℤ) : F) ≠ 0 := by
        push_cast
        rw [red]
        exact (by decide +kernel : ∀ i j : Fin 3, (3:F)*(seed i j : F)^2 ≠ 0) i j
      obtain ⟨t,ct,rt⟩ := RowPrimePatternControl.root_near der
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr div)
      exact ⟨t,ct,rt.trans (red i j)⟩
    choose roots hroots using lift
    exact ⟨roots,hroots⟩
  · intro i j k l ne
    obtain ⟨nonzero,d⟩ := ordinary_depth hs red cube ne
    have m0 : defect g r ≠ 0 := fun e => mn (e.symm ▸ dvd_zero _)
    rw [uncovered_depth (positive_numerator δn) (mul_ne_zero m0 nonzero),nd,
      padicValInt.mul m0 nonzero,padicValInt.eq_zero_of_not_dvd mn,d]
    split <;> omega

#print axioms sparse_cross_depth
#print axioms arbitrary_depth

end OMA.SemiMagicCubes.WholeSquareSparseNumerator
