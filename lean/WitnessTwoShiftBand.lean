import WitnessGapJoin
import WitnessRankTwoGap

/-! Complete arithmetic search for a positive two-shift row with bounded denominator. -/

namespace OMA.WitnessTwoShiftBand

open OMA.WitnessGapJoin (cofactor factor)
open OMA.WitnessRankTwoGap (cubeNat)

def H : ℕ := 10621
def K : ℕ := 6229477
def small (d : ℕ) : ℕ := H*d^3
def large (d : ℕ) : ℕ := K*d^3
def forced (d a : ℕ) : ℕ := a^3+large d

def IsRepresentation (D a b : ℕ) : Prop := 0<a ∧ a<b ∧ a^3+D=b^3
instance (D a b : ℕ) : Decidable (IsRepresentation D a b) := by
  unfold IsRepresentation
  infer_instance

def firstRoot (D t : ℕ) : ℕ :=
  (Nat.nthRoot 2 ((4*(D/t)-t*t)/3)-t)/2

theorem firstRoot_exact {D a t : ℕ} (ht : 0<t) (h : D=t*cofactor a t) :
    firstRoot D t=a := by
  have hd : D/t=cofactor a t := by rw [h,Nat.mul_div_cancel_left _ ht]
  have he : 4*cofactor a t=t*t+3*(2*a+t)^2 := by unfold cofactor; ring
  have hs : 4*cofactor a t-t*t=3*(2*a+t)^2 := by omega
  rw [firstRoot,hd,hs,Nat.mul_div_cancel_left _ (by decide : 0<3),
    Nat.nthRoot_pow (by decide : 2≠0)]
  omega

def candidate (D t : ℕ) : Option (ℕ × ℕ) :=
  if D % t=0 then
    let a := firstRoot D t
    if IsRepresentation D a (a+t) then some (a,a+t) else none
  else none

def steps (D : ℕ) : List ℕ := (List.range (Nat.nthRoot 3 D)).map (·+1)
def reps (D : ℕ) : List (ℕ × ℕ) := (steps D).filterMap (candidate D)

theorem reps_exact {D a b : ℕ} : (a,b) ∈ reps D ↔ IsRepresentation D a b := by
  simp only [reps,List.mem_filterMap]
  constructor
  · rintro ⟨t,_,ht⟩
    unfold candidate at ht
    split at ht
    · dsimp only at ht
      split at ht
      · next h => cases ht; exact h
      · contradiction
    · contradiction
  · intro h
    let t := b-a
    have hab := h.2.1
    have ht : 0<t := Nat.sub_pos_of_lt hab
    have hb : a+t=b := by dsimp [t]; omega
    have hf : D=t*cofactor a t := by
      have he := factor a t
      rw [hb] at he
      exact Nat.add_left_cancel (h.2.2.trans he.symm)
    have hpow : t^3≤D := by
      calc
        t^3 = t*(t*t) := by ring
        _ ≤ t*cofactor a t := Nat.mul_le_mul_left t (by unfold cofactor; omega)
        _ = D := hf.symm
    have hbound : t≤Nat.nthRoot 3 D := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr hpow
    have hidx : t-1<Nat.nthRoot 3 D := by omega
    have hmem : t ∈ steps D :=
      List.mem_map.mpr ⟨t-1,List.mem_range.mpr hidx,by omega⟩
    have hm : D % t=0 := Nat.mod_eq_zero_of_dvd ⟨cofactor a t,hf⟩
    exact ⟨t,hmem,by simp [candidate,hm,firstRoot_exact ht hf,hb,h]⟩

def primitivePairs (d : ℕ) := (reps (small d)).filter (fun p => decide (p.1.Coprime d))
def rejects (d : ℕ) : Bool := (primitivePairs d).all (fun p => !cubeNat (forced d p.1))
def block (start : ℕ) : List ℕ := (List.range 9).map (fun i => start+i)

def BlockCheck (start allPairs primPairs : ℕ) : Prop :=
  let B := block start
  (B.map (fun d => (reps (small d)).length)).sum=allPairs ∧
    (B.map (fun d => (primitivePairs d).length)).sum=primPairs ∧ B.all rejects=true

instance (start allPairs primPairs : ℕ) : Decidable (BlockCheck start allPairs primPairs) := by
  unfold BlockCheck
  infer_instance

theorem mem_block {start d : ℕ} : d ∈ block start ↔ start≤d ∧ d<start+9 := by
  simp only [block,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨by omega,by omega⟩
  · rintro ⟨hl,hu⟩
    exact ⟨d-start,by omega,by omega⟩

theorem reject_in_block {start n m d : ℕ} (h : BlockCheck start n m)
    (hlo : start≤d) (hhi : d<start+9) : rejects d=true :=
  List.all_eq_true.mp h.2.2 d (mem_block.mpr ⟨hlo,hhi⟩)

theorem common_denominator {x y : ℚ} {N : ℕ} (h : x^3+(N:ℚ)=y^3) :
    x.den=y.den := by
  have hd := congrArg Rat.den h
  simp only [Rat.add_natCast_den,Rat.den_pow] at hd
  exact (Nat.pow_left_strictMono (n := 3) (by decide)).injective hd

theorem scale_num {x : ℚ} (hx : 0<x) : (x.num.natAbs : ℚ)=(x.den:ℚ)*x := by
  have hn : 0≤x.num := Rat.num_nonneg.mpr hx.le
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  calc
    (x.num.natAbs : ℚ) = (x.num:ℚ) := by
      have he : (x.num.natAbs:ℤ)=x.num := Int.natAbs_of_nonneg hn
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k:ℚ)) he
    _ = (x.den:ℚ)*((x.num:ℚ)/(x.den:ℚ)) := by field_simp
    _ = (x.den:ℚ)*x := by rw [Rat.num_div_den]

theorem numerator_gap {x y : ℚ} {N : ℕ} (hx : 0<x) (hy : 0<y) (h : x^3+(N:ℚ)=y^3) :
    x.num.natAbs^3+N*x.den^3=y.num.natAbs^3 := by
  have hr : ((x.num.natAbs^3+N*x.den^3 : ℕ) : ℚ)=((y.num.natAbs^3 : ℕ) : ℚ) := by
    push_cast
    rw [scale_num hx,scale_num hy,← common_denominator h]
    linear_combination (x.den:ℚ)^3 * h
  exact_mod_cast hr

theorem primitive_of_rational {x y : ℚ} (hx : 0<x) (hy : 0<y) (he : x^3+(H:ℚ)=y^3) :
    (x.num.natAbs,y.num.natAbs) ∈ primitivePairs x.den := by
  have hgap := numerator_gap hx hy he
  have hx' : 0<x.num.natAbs := by
    have ht : 0<(x.num.natAbs:ℚ) := by rw [scale_num hx]; positivity
    exact_mod_cast ht
  have hp : 0<H*x.den^3 := Nat.mul_pos (by decide) (Nat.pow_pos x.pos)
  have hc : x.num.natAbs^3<y.num.natAbs^3 := by omega
  have ht := (Nat.pow_left_strictMono (n := 3) (by decide)).lt_iff_lt.mp hc
  exact List.mem_filter.mpr ⟨reps_exact.mpr ⟨hx',ht,hgap⟩,decide_eq_true_eq.mpr x.reduced⟩

theorem no_rational_of_checked {x y z : ℚ} (hc : rejects x.den=true)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (he : x^3+(H:ℚ)=y^3) (hf : x^3+(K:ℚ)=z^3) : False := by
  have hm := primitive_of_rational hx hy he
  have ht := List.all_eq_true.mp hc _ hm
  have hv := numerator_gap hx hz hf
  change (!cubeNat (x.num.natAbs^3+K*x.den^3))=true at ht
  rw [hv] at ht
  simp [cubeNat,Nat.nthRoot_pow (by decide : 3≠0)] at ht

end OMA.WitnessTwoShiftBand

#print axioms OMA.WitnessTwoShiftBand.firstRoot_exact
#print axioms OMA.WitnessTwoShiftBand.reps_exact
#print axioms OMA.WitnessTwoShiftBand.mem_block
#print axioms OMA.WitnessTwoShiftBand.reject_in_block
#print axioms OMA.WitnessTwoShiftBand.common_denominator
#print axioms OMA.WitnessTwoShiftBand.numerator_gap
#print axioms OMA.WitnessTwoShiftBand.primitive_of_rational
#print axioms OMA.WitnessTwoShiftBand.no_rational_of_checked
