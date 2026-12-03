import WitnessDiagonalCover

/-! Exact residue and height certificates for the conic search. -/

namespace OMA.WitnessDiagonalCover

open OMA.WitnessDiagonalSumQuotient
open OMA.WitnessMovingWeight (cubeResidue homogeneous_cube_pass)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

def moduli : List ℕ :=
  [9,19,31,37,43,61,73,79,97,103,109,127,139,151,157,163,181,193,199,211]

def modular (m n : ℤ) (p : ℕ) : Bool :=
  cubeResidue p (form (m%(p:ℤ)) (n%(p:ℤ)))

def passes (m n : ℤ) : Bool := moduli.all (modular m n)

theorem passes_of_cube {m n z : ℤ} (he : form m n=z^3) : passes m n=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hp₀ : p≠0 := by
    intro hn
    subst p
    exact (by decide : 0 ∉ moduli) hp
  exact homogeneous_cube_pass hp₀ coeffs he

def row (n : ℕ) : List ℤ :=
  ((List.range 129).map (fun i : ℕ => (i:ℤ)-64)).filter (fun m => m.natAbs.Coprime n)

theorem row_exact {m : ℤ} {n : ℕ} : m ∈ row n ↔
    (-64 : ℤ) ≤ m ∧ m ≤ 64 ∧ m.natAbs.Coprime n := by
  simp only [row,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hc⟩
    refine ⟨?_,?_,hc⟩
    · change (-64 : ℤ) ≤ (i:ℤ)-64
      omega
    · change (i:ℤ)-64 ≤ 64
      omega
  · rintro ⟨hm₀,hm₁,hc⟩
    have he : ((m+64).toNat:ℤ)=m+64 := Int.toNat_of_nonneg (by omega)
    have hi : (m+64).toNat<129 := by omega
    refine ⟨⟨(m+64).toNat,hi,?_⟩,hc⟩
    change ((m+64).toNat:ℤ)-64=m
    omega

def rowChecked (n : ℕ) : Bool :=
  (row n).all (fun m => decide (den m n≠0) && !passes m n)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem all_checked :
    (List.range' 1 64).all rowChecked=true ∧ den 1 0≠0 ∧ passes 1 0=false := by
  decide +kernel

def rectPositive (m n : ℤ) : Bool :=
  decide (0<num m n*den m n ∧ num m n*den m n<6*(den m n)^2 ∧ 5*h m n+m*j m n≠0)

theorem parameter_counts :
    ((List.range' 1 64).map (fun n => (row n).length)).sum+1=5040 ∧
    ((List.range' 1 64).map (fun n => ((row n).filter (fun m => rectPositive m n)).length)).sum +
      (if rectPositive 1 0 then 1 else 0)=819 := by
  decide +kernel

theorem no_bounded_cube {m : ℤ} {n : ℕ} (hm₀ : -64 ≤ m) (hm₁ : m ≤ 64)
    (hn₀ : 0<n) (hn₁ : n≤64) (hc : m.natAbs.Coprime n) :
    ¬ ∃ z : ℚ, z^3=eval (chartX m n) := by
  rintro ⟨z,hz⟩
  have hn : n ∈ List.range' 1 64 := List.mem_range'_1.mpr ⟨hn₀,by omega⟩
  have hr := List.all_eq_true.mp all_checked.1 n hn
  have e := List.all_eq_true.mp hr m (row_exact.mpr ⟨hm₀,hm₁,hc⟩)
  obtain ⟨hd,hbad⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨k,hk⟩ := int_cube_of_lift (of_decide_eq_true hd) hz
  change (!passes m n)=true at hbad
  rw [passes_of_cube hk] at hbad
  cases hbad

theorem no_infinite_slope : ¬ ∃ z : ℚ, z^3=eval (chartX 1 0) := by
  rintro ⟨z,hz⟩
  obtain ⟨k,hk⟩ := int_cube_of_lift all_checked.2.1 hz
  have he := passes_of_cube hk
  rw [all_checked.2.2] at he
  cases he

theorem no_grid_in_range {m : ℤ} {n : ℕ} (hm₀ : -64 ≤ m) (hm₁ : m ≤ 64)
    (hn₀ : 0<n) (hn₁ : n≤64) (hc : m.natAbs.Coprime n)
    {x y u : ℚ} (hx : x=chartX m n) (hs : y+u=13)
    (he : x^3+(12-x)^3=y^3+u^3) :
    ¬ ∃ w : ℚ, w^3=forced x y u := by
  rintro ⟨w,hw⟩
  apply no_bounded_cube hm₀ hm₁ hn₀ hn₁ hc
  refine ⟨469*w,?_⟩
  rw [←hx,←quotient_cubic,←quotient_identity hs he,←hw,mul_pow]

def cubicCoeffs : List ℤ := [305538220400832,-160362631929888,27359898799104,-1520097539437]

def pointCount (p : ℕ) : ℕ :=
  let R := List.range p
  let num (k : ℤ) := (R.filter (fun z => (z:ℤ)^3%(p:ℤ)==k%(p:ℤ))).length
  (R.map (fun x => num (OMA.WitnessMovingWeight.homogeneous cubicCoeffs x 1))).sum +
    num (-1520097539437)

def cubicDisc : ℤ :=
  let (a,b,c,d) := ((-1520097539437:ℤ),27359898799104,-160362631929888,305538220400832)
  18*a*b*c*d-4*b^3*d+b^2*c^2-4*a*c^3-27*a^2*d^2

theorem reduction_data :
    pointCount 5=6 ∧ pointCount 31=43 ∧
    (3*cubicDisc)%5≠0 ∧ (3*cubicDisc)%31≠0 := by decide +kernel

theorem bad_prime_classes_nonempty :
    ([16,9,27,81,49,343,169,4489] : List ℕ).all (modular 0 1)=true := by
  decide +kernel

def sampleX : ℚ := chartX (-30) 13
def sampleB : ℚ := chartB (-30) 13
def sampleY : ℚ := (13-sampleB)/2
def sampleU : ℚ := (13+sampleB)/2
def sampleW : ℚ := forced sampleX sampleY sampleU
def sampleRoots : List ℚ :=
  [sampleX,sampleY,sampleU,12-sampleX,low sampleX sampleY,high sampleX sampleY,
    low sampleX sampleU,high sampleX sampleU]

def sampleValues : Fin 3 → Fin 3 → ℚ :=
  let g := sampleRoots
  ![![g[7]!^3,g[1]!^3,g[4]!^3],![g[0]!^3,sampleW,g[3]!^3],![g[5]!^3,g[2]!^3,g[6]!^3]]

theorem sample_real :
    sampleB^2=disc sampleX ∧ sampleRoots.length=8 ∧ sampleRoots.Nodup ∧
    sampleRoots.all (fun r => decide (0<r))=true ∧ 0<sampleW ∧
    sampleW ∉ sampleRoots.map (·^3) ∧ sampleW=117381300016759641199/271116398895048 := by
  decide +kernel

theorem sample_noncube : ¬ ∃ w : ℚ, w^3=sampleW := by
  have hbad : cubeRat sampleW=false := by decide +kernel
  rintro ⟨w,hw⟩
  rw [←hw,cubeRat_of_cube] at hbad
  cases hbad

theorem sample_class :
    (moduli.take 9).all (modular (-30) 13)=true ∧ modular (-30) 13 103=false ∧
    (moduli.filter (modular (-30) 13)).length=14 := by decide +kernel

def sampleSum : ℚ := 117608287993548715063/271116398895048

theorem sample_sums :
    (∀ i, ∑ j, sampleValues i j=sampleSum) ∧
    (∀ j, ∑ i, sampleValues i j=sampleSum) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

theorem sample_primitive :
    ((OMA.WitnessFixedStepTriples.Control.primitive sampleRoots).min?).getD 0=171185 := by
  decide +kernel

end OMA.WitnessDiagonalCover

#print axioms OMA.WitnessDiagonalCover.passes_of_cube
#print axioms OMA.WitnessDiagonalCover.row_exact
#print axioms OMA.WitnessDiagonalCover.all_checked
#print axioms OMA.WitnessDiagonalCover.parameter_counts
#print axioms OMA.WitnessDiagonalCover.no_bounded_cube
#print axioms OMA.WitnessDiagonalCover.no_infinite_slope
#print axioms OMA.WitnessDiagonalCover.no_grid_in_range
#print axioms OMA.WitnessDiagonalCover.reduction_data
#print axioms OMA.WitnessDiagonalCover.bad_prime_classes_nonempty
#print axioms OMA.WitnessDiagonalCover.sample_real
#print axioms OMA.WitnessDiagonalCover.sample_noncube
#print axioms OMA.WitnessDiagonalCover.sample_class
#print axioms OMA.WitnessDiagonalCover.sample_sums
#print axioms OMA.WitnessDiagonalCover.sample_primitive
