import WitnessDiagonalMWSieve
import Mathlib.Data.ZMod.Basic

/-! Finite-field orbit tables, including the values over the group identity. -/

namespace OMA.WitnessDiagonalMWSieve

open OMA.WitnessDiagonalRatios (Seed)
open OMA.WitnessFixedDiagonalGapRatio (gapRatio mark)

abbrev ModPoint (p : ℕ) := ZMod p × ZMod p

def modQ (p : ℕ) (x : ℚ) : ZMod p := (x.num:ZMod p)/(x.den:ZMod p)
def modT {p : ℕ} (h : ZMod p) : ModPoint p := (h^2/(1-h^2),0)

def modAdd {p : ℕ} (h : ZMod p) : Option (ModPoint p) → Option (ModPoint p) → Option (ModPoint p)
  | none, q => q
  | p₀, none => p₀
  | some (u,v), some (w,z) =>
    if u=w ∧ v+z=0 then none
    else
      let a := 9*(1-h^2)
      let b := 9*(1-2*h^2)
      let c := 3*(1-4*h^2)
      let m := if u=w then (3*a*u^2+2*b*u+c)/(2*v) else (z-v)/(w-u)
      let x := (m^2-b)/a-u-w
      some (x,m*(u-x)-v)

def walk {p : ℕ} (h : ZMod p) (P : ModPoint p) (n : ℕ) : Option (ModPoint p) :=
  ((fun Q => modAdd h Q (some P))^[n]) none

theorem periodic_walk {p d : ℕ} {h : ZMod p} {P : ModPoint p}
    (hd : walk h P d=none) (n : ℕ) : walk h P n=walk h P (n%d) := by
  let f := fun Q => modAdd h Q (some P)
  change (f^[d]) none=none at hd
  change (f^[n]) none=(f^[n%d]) none
  have hr : ∀ m : ℕ, (f^[d*m]) none=none := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,Function.iterate_add_apply,hd,ih]
  calc
    (f^[n]) none=(f^[n%d+d*(n/d)]) none := by rw [Nat.mod_add_div]
    _ = (f^[n%d]) none := by rw [Function.iterate_add_apply,hr]

def modValue {p : ℕ} (h : ZMod p) (negative : Bool) : Option (ModPoint p) → ZMod p
  | none => 54*(1+3*h^2)
  | some (u,v) => affineValue h u (if negative then -v else v)

def cube (p : ℕ) (x : ZMod p) : Bool := (List.range p).any (fun r => (r:ZMod p)^3==x)

theorem residue_of_cube (p : ℕ) [Fact (Nat.Prime p)] [NeZero p] (x : ℚ) :
    cube p (modQ p (x^3))=true := by
  have he : modQ p (x^3)=(modQ p x)^3 := by
    unfold modQ
    rw [Rat.num_pow,Rat.den_pow,Int.cast_pow,Nat.cast_pow,div_pow]
  apply List.any_eq_true.mpr
  refine ⟨(modQ p x).val,List.mem_range.mpr (ZMod.val_lt _),?_⟩
  rw [ZMod.natCast_zmod_val,he]
  exact beq_self_eq_true _

structure Site where
  p : ℕ
  order : ℕ

def reducedMark (s : Seed) (p : ℕ) : ModPoint p := (modQ p (mark s).1,modQ p (mark s).2)

def siteGood (s : Seed) (d : Site) : Prop :=
  let p := d.p
  let r := gapRatio s
  let a := modQ p r
  let T := modT a
  p.Prime ∧ 3<p ∧ r.den%p≠0 ∧ (mark s).1.den%p≠0 ∧ (mark s).2.den%p≠0 ∧
    1-a^2≠0 ∧ 3*T.1^2+3*T.1+1≠0

instance (s : Seed) (d : Site) : Decidable (siteGood s d) := by
  unfold siteGood
  infer_instance

def periodCheck (s : Seed) (d : Site) : Bool :=
  let a := modQ d.p (gapRatio s)
  let P := reducedMark s d.p
  decide (0<d.order) && (walk a P d.order).isNone &&
    (List.range' 1 (d.order-1)).all (fun n => (walk a P n).isSome)

def allowed (s : Seed) (d : Site) (negative translate : Bool) (n : ℕ) : Bool :=
  let a := modQ d.p (gapRatio s)
  let P := walk a (reducedMark s d.p) n
  cube d.p (modValue a negative (if translate then modAdd a P (some (modT a)) else P))

theorem allowed_periodic {s : Seed} {d : Site} (hc : periodCheck s d=true)
    (negative translate : Bool) (n : ℕ) :
    allowed s d negative translate n=allowed s d negative translate (n%d.order) := by
  have he : walk (modQ d.p (gapRatio s)) (reducedMark s d.p) d.order=none := by
    cases h : walk (modQ d.p (gapRatio s)) (reducedMark s d.p) d.order with
    | none => rfl
    | some p => simp [periodCheck,h] at hc
  unfold allowed
  rw [periodic_walk he n]

end OMA.WitnessDiagonalMWSieve

#print axioms OMA.WitnessDiagonalMWSieve.periodic_walk
#print axioms OMA.WitnessDiagonalMWSieve.residue_of_cube
#print axioms OMA.WitnessDiagonalMWSieve.allowed_periodic
