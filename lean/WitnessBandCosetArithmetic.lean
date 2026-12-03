import WitnessDriftMordellBridge

/-! Exact affine arithmetic and a certificate that a point is outside two marks. -/

namespace OMA.WitnessBandCosetJoin

open WeierstrassCurve
open OMA.WitnessDriftMordellSearch (Word Pt signed signed_eq)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW
  (curve coords coords_add coords_nsmul eq_zero_of_coords zsmul_emod mulN addN)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good redHom negY_c addX_c addY_c eqn_c)

def affineCoords {B : ℚ} : (curve B).toAffine.Point → Option Pt
  | .zero => none
  | .some x y _ => some (x,y)

theorem affineCoords_injective {B : ℚ} : Function.Injective (@affineCoords B) := by
  intro P Q e
  cases P <;> cases Q <;> simp only [affineCoords, Option.some.injEq, Prod.mk.injEq] at e
  · rfl
  · contradiction
  · contradiction
  · rcases e with ⟨rfl,rfl⟩
    rfl

theorem affineCoords_neg {B : ℚ} (P : (curve B).toAffine.Point) :
    affineCoords (-P) = (affineCoords P).map (fun p => (p.1,-p.2)) := by
  cases P with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; simp [affineCoords]

theorem affineCoords_add {B : ℚ} (P Q : (curve B).toAffine.Point) :
    affineCoords (P+Q)=mordellAdd (affineCoords P) (affineCoords Q) := by
  cases P with
  | zero => rfl
  | some x y hP =>
    cases Q with
    | zero => rfl
    | some u v hQ =>
      have opposite : (x=u ∧ (y≠v ∨ y=0)) ↔ x=u ∧ y=(curve B).toAffine.negY u v := by
        rw [negY_c]
        constructor
        · rintro ⟨rfl,h⟩
          refine ⟨rfl,?_⟩
          have e : (y-v)*(y+v)=0 := by nlinarith [eqn_c hP.1,eqn_c hQ.1]
          rcases mul_eq_zero.mp e with e|e
          · rcases h with hn|hz
            · exact (hn (sub_eq_zero.mp e)).elim
            · linarith
          · linarith
        · rintro ⟨e,h⟩
          refine ⟨e,?_⟩
          by_cases he : y=v
          · right; linarith
          · exact Or.inl he
      by_cases h : x=u ∧ y=(curve B).toAffine.negY u v
      · rw [Affine.Point.add_of_Y_eq h.1 h.2]
        simp [affineCoords,mordellAdd,opposite.mpr h]
      · rw [Affine.Point.add_some h]
        simp only [affineCoords,mordellAdd,if_neg (mt opposite.mp h),addX_c,addY_c]
        have slope : (curve B).toAffine.slope x u y v =
            if x=u then 3*x^2/(2*y) else (v-y)/(u-x) := by
          by_cases hx : x=u
          · rw [if_pos hx,Affine.slope_of_Y_ne hx (fun e => h ⟨hx,e⟩)]
            simp [curve]
            ring
          · rw [if_neg hx,Affine.slope_of_X_ne hx]
            rw [← neg_div_neg_eq (v-y) (u-x)]
            congr 1 <;> ring
        rw [slope]
        congr 2
        ring

def multiples (p : Pt) : ℕ → Option Pt
  | 0 => none
  | n+1 => mordellAdd (multiples p n) (some p)

def signedCalc (p : Pt) (n : ℤ) : Option Pt :=
  if n < 0 then (multiples p n.natAbs).map (fun q => (q.1,-q.2)) else multiples p n.natAbs

theorem affineCoords_nsmul {B : ℚ} {P : (curve B).toAffine.Point} {p : Pt}
    (h : affineCoords P=some p) (n : ℕ) :
    affineCoords (n • P)=multiples p n := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih => rw [succ_nsmul,affineCoords_add,ih,h]; rfl

theorem affineCoords_zsmul {B : ℚ} {P : (curve B).toAffine.Point} {p : Pt}
    (h : affineCoords P=some p) (n : ℤ) :
    affineCoords (n • P)=signedCalc p n := by
  rw [← signed_eq]
  unfold signed signedCalc
  split <;> simp [affineCoords_neg,affineCoords_nsmul h]

theorem outside_marks {p : ℕ} [Fact p.Prime] (hp : p≠2) {B : ℚ} {B₀ : ZMod p}
    (good : Good p B B₀) {P Q R : (curve B).toAffine.Point}
    {a b c : Option (ℕ × ℕ)} (hP : coords (redHom good P)=a)
    (hQ : coords (redHom good Q)=b) (hR : coords (redHom good R)=c)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hA : mulN p a m=none) (hB : mulN p b n=none)
    (hC : ∀ i : Fin m, ∀ j : Fin n, c ≠ addN p (mulN p a i.val) (mulN p b j.val))
    (i j : ℤ) : R ≠ i • P + j • Q := by
  let f := redHom good
  have P₀ : m • f P=0 := eq_zero_of_coords ((coords_nsmul hp hP m).trans hA)
  have Q₀ : n • f Q=0 := eq_zero_of_coords ((coords_nsmul hp hQ n).trans hB)
  have hi := Int.emod_lt_of_pos i (show (0:ℤ) < m by exact_mod_cast hm)
  have hj := Int.emod_lt_of_pos j (show (0:ℤ) < n by exact_mod_cast hn)
  let i₀ : Fin m := ⟨(i % m).toNat, by omega⟩
  let j₀ : Fin n := ⟨(j % n).toNat, by omega⟩
  intro e
  have r := congrArg (fun T => coords (f T)) e
  change coords (f R)=coords (f (i • P + j • Q)) at r
  rw [map_add,map_zsmul,map_zsmul,zsmul_emod hm P₀,zsmul_emod hn Q₀,
    coords_add hp,coords_nsmul hp hP,coords_nsmul hp hQ,hR] at r
  exact hC i₀ j₀ r

end OMA.WitnessBandCosetJoin
