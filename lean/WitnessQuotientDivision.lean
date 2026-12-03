import WitnessAdjacentMordellJoin

/-! Finite divisibility obstructions for the five marked points on the old Jacobian. -/

namespace OMA.WitnessQuotientDivision

open WeierstrassCurve
open OMA.WitnessAdjacentMordellJoin (modRat)
open OMA.WitnessDriftMordellSearch (RP)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords coords_add coords_nsmul addN mulN)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg intg_iff redHom redP_some_int redP_some_inf equation_c eqn_c)

def K : ℕ := 30875270770694991653714997
abbrev E := (curve (K:ℚ)).toAffine

def mark : Fin 5 → ℚ × ℚ :=
  ![(-290337261,2530035735696),(-261949677,3591782829792),
    (3105000003,173107648538532),(5806233363,442462001284512),
    (40086847227/121,10913990929048080/1331)]

theorem smooth : (curve (K:ℚ)).Δ ≠ 0 := by decide +kernel

theorem on_curve (i : Fin 5) : (mark i).2^2=(mark i).1^3+(K:ℚ) := by
  fin_cases i <;> decide +kernel

noncomputable def generator (i : Fin 5) : E.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (equation_c (on_curve i)))

def vectors (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range n).flatMap (fun i => (vectors n k).map (i::·))

def firstOne (v : List ℕ) : Bool := ((v.dropWhile (· == 0)).head? == some 1)

def directions (n : ℕ) : List (List ℕ) := (vectors n 5).filter firstOne

theorem vectors_exact (n k : ℕ) (v : List ℕ) :
    v∈vectors n k ↔ v.length=k ∧ ∀ x∈v, x<n := by
  induction k generalizing v with
  | zero => cases v <;> simp [vectors]
  | succ k ih =>
    cases v with
    | nil => simp [vectors]
    | cons x v =>
      simp only [vectors,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      constructor
      · rintro ⟨i,hi,w,hw,e,f⟩
        subst i; subst w
        exact ⟨((ih _).mp hw).1,hi,((ih _).mp hw).2⟩
      · rintro ⟨hl,hx,ht⟩
        exact ⟨x,hx,v,(ih _).mpr ⟨hl,ht⟩,rfl,rfl⟩

theorem directions_exact (n : ℕ) (v : List ℕ) :
    v∈directions n ↔ v.length=5 ∧ (∀ x∈v, x<n) ∧ firstOne v=true := by
  simp [directions,vectors_exact,and_assoc]

def places (n : ℕ) : List ℕ := if n=2 then [5,7,11,19] else [5,7,11,17,47]

def redMark (p : ℕ) (i : Fin 5) : RP :=
  if (mark i).1.den%p=0 then none
  else some ((modRat p (mark i).1).val,(modRat p (mark i).2).val)

def pairs (v : List ℕ) : List (ℕ × Fin 5) := v.zip (List.finRange 5)

def localTarget (p : ℕ) (v : List ℕ) : RP :=
  (pairs v).foldr (fun q acc => addN p (mulN p (redMark p q.2) q.1) acc) none

def points (p : ℕ) : List RP :=
  none :: (List.range p).flatMap (fun x =>
    ((List.range p).filter (fun y => y^2%p==(x^3+K)%p)).map (fun y => some (x,y)))

def image (p n : ℕ) : List RP := (points p).map (fun t => mulN p t n)

def sieve (n : ℕ) (ps : List ℕ) (vs : List (List ℕ)) : List (List ℕ) :=
  ps.foldl (fun w p => w.filter (fun v => (image p n).contains (localTarget p v))) vs

theorem sieve_exact (n : ℕ) (ps : List ℕ) (vs : List (List ℕ)) (v : List ℕ) :
    v∈sieve n ps vs ↔ v∈vs ∧ ∀ p∈ps, localTarget p v∈image p n := by
  induction ps generalizing vs with
  | nil => simp [sieve]
  | cons p ps ih =>
    change v∈sieve n ps (vs.filter (fun v => (image p n).contains (localTarget p v))) ↔ _
    rw [ih,List.mem_filter]
    simp [and_assoc]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked (n : ℕ) (hn : n=2 ∨ n=3) :
    (directions n).length=(if n=2 then 31 else 121) ∧
    sieve n (places n) (directions n)=[] ∧
    (places n).all (fun p => decide (p.Prime ∧ 3 < p ∧ K%p≠0))=true := by
  rcases hn with rfl|rfl <;> decide +kernel

theorem good_at (p : ℕ) [Fact p.Prime] (h : 3 < p) (hK : K%p≠0) :
    Good p (K:ℚ) (K:ZMod p) := by
  have nz (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 := by
    intro e
    exact (not_le_of_gt hl) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp e))
  refine ⟨by simp [Intg], by simp, nz 2 (by decide) (by omega), nz 3 (by decide) h, ?_⟩
  intro e
  exact hK (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff K p).mp e))

theorem mark_reduces {p : ℕ} [Fact p.Prime] (g : Good p (K:ℚ) (K:ZMod p))
    (i : Fin 5) : coords (redHom g (generator i))=redMark p i := by
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP g (generator i))=_
  unfold generator
  by_cases h : (mark i).1.den%p=0
  · have hi : ¬ Intg p (mark i).1 := fun e => (intg_iff.mp e) (Nat.dvd_of_mod_eq_zero h)
    rw [redP_some_inf g _ hi]
    simp [coords,redMark,h]
  · have hi : Intg p (mark i).1 := intg_iff.mpr (fun e => h (Nat.mod_eq_zero_of_dvd e))
    rw [redP_some_int g _ hi]
    simp [coords,redMark,h,modRat,Rat.cast_def,div_eq_mul_inv]

noncomputable def groupTarget (v : List ℕ) : E.Point :=
  (pairs v).foldr (fun q acc => q.1 • generator q.2+acc) 0

theorem target_reduces {p : ℕ} [Fact p.Prime] (g : Good p (K:ℚ) (K:ZMod p))
    (h2 : p≠2) (v : List ℕ) : coords (redHom g (groupTarget v))=localTarget p v := by
  unfold groupTarget localTarget
  generalize pairs v=L
  induction L with
  | nil => simp only [List.foldr_nil,map_zero]; rfl
  | cons q L ih =>
    simp only [List.foldr_cons,map_add,map_nsmul,coords_add h2,
      coords_nsmul h2 (mark_reduces g q.2),ih]

theorem point_in_roster {p : ℕ} [Fact p.Prime] (R : (curve (K:ZMod p)).toAffine.Point) :
    coords R ∈ points p := by
  rcases R with _ | ⟨x,y,h⟩
  · simp [coords,points]
  · have e : y.val^2%p=(x.val^3+K)%p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
      push_cast [ZMod.natCast_zmod_val]
      exact eqn_c h.1
    change some (x.val,y.val)∈points p
    apply List.mem_cons.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨x.val,List.mem_range.mpr (ZMod.val_lt x),List.mem_map.mpr ⟨y.val,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt y),beq_iff_eq.mpr e⟩

theorem no_preimage (n : ℕ) (hn : n=2 ∨ n=3) (v : List ℕ) (hv : v∈directions n) :
    ¬ ∃ R : E.Point, n • R=groupTarget v := by
  rintro ⟨R,hR⟩
  have check := checked n hn
  have localMem (p : ℕ) (hp : p∈places n) : localTarget p v∈image p n := by
    have facts : p.Prime ∧ 3 < p ∧ K%p≠0 :=
      of_decide_eq_true (List.all_eq_true.mp check.2.2 p hp)
    let : Fact p.Prime := ⟨facts.1⟩
    let g := good_at p facts.2.1 facts.2.2
    have h2 : p≠2 := by have := facts.2.1; omega
    let T := redHom g R
    have e := congrArg (fun U => coords (redHom g U)) hR
    rw [map_nsmul,coords_nsmul h2 (rfl : coords T=coords T),target_reduces g h2] at e
    exact List.mem_map.mpr ⟨coords T,point_in_roster T,e⟩
  have h := (sieve_exact n (places n) (directions n) v).mpr ⟨hv,localMem⟩
  simp [check.2.1] at h

end OMA.WitnessQuotientDivision

#print axioms OMA.WitnessQuotientDivision.directions_exact
#print axioms OMA.WitnessQuotientDivision.checked
#print axioms OMA.WitnessQuotientDivision.no_preimage
