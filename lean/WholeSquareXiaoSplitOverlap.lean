import WholeSquareXiaoRootOverlap
import SixGapSharpness

/-! A split phase survives all complementary minors on an exact eight-root square. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoSplitOverlap

open ResearchClaims WholeSquareXiaoMatching
open WholeSquareXiaoRootOverlap (rootMinor)
open scoped BigOperators

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem lift_unit {a w : ℤ} (ha : ¬ (7:ℤ) ∣ 3*a^2)
    (hw : (7:ℤ) ∣ a^3-w) :
    ∃ z : ℤ_[7], z^3=(w:ℤ_[7]) ∧ (PadicInt.toZMod z : ZMod 7)=(a:ZMod 7) := by
  let F : Polynomial ℤ_[7] := Polynomial.X^3-Polynomial.C (w:ℤ_[7])
  have eval (t : ℤ_[7]) : F.aeval t=t^3-(w:ℤ_[7]) := by simp [F]
  have deriv (t : ℤ_[7]) : F.derivative.aeval t=3*t^2 := by
    simp [F]
    left
    norm_num
  have hd : ‖F.derivative.aeval (a:ℤ_[7])‖=1 := by
    rw [deriv]
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      SixGapSharpness.norm_int_eq_one (p:=7) ha
  have hnorm : ‖F.aeval (a:ℤ_[7])‖ < ‖F.derivative.aeval (a:ℤ_[7])‖^2 := by
    rw [eval,hd,one_pow]
    have h := (PadicInt.norm_int_lt_one_iff_dvd (p:=7) (a^3-w)).mpr hw
    push_cast at h
    exact h
  obtain ⟨z,hz,hclose,-⟩ := hensels_lemma hnorm
  rw [eval,sub_eq_zero] at hz
  rw [hd] at hclose
  have hzker : z-(a:ℤ_[7]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[7] →+* ZMod 7) := by
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    exact (PadicInt.norm_lt_one_iff_dvd _).mp hclose
  exact ⟨z,hz,sub_eq_zero.mp (by simpa only [RingHom.mem_ker,map_sub,map_intCast] using hzker)⟩

/-- The missing value in the eight-cube square recorded with modulus 19. -/
def missing : ℤ := 78858130142098

def knownRoots : Grid ℤ := ![![0,18036,106029],![62253,100183,31059],![98532,64260,37975]]

def cubeTable (i j : I) : ℤ :=
  if i=0 ∧ j=0 then missing else (knownRoots i j)^3

def commonSum : ℤ := missing+18036^3+106029^3

def sortedValues (i j : I) : ℤ := cubeTable (j-i) (j+i+1)

theorem exact_eight :
    (∀ i j : I, (i,j)≠(0,0) → 0<knownRoots i j ∧ cubeTable i j=(knownRoots i j)^3) ∧
    (∀ i : I, (∑ j, cubeTable i j)=commonSum) ∧
    (∀ j : I, (∑ i, cubeTable i j)=commonSum) ∧
    Nat.Coprime 18036 100183 := by decide +kernel

theorem missing_not_cube : ¬∃ z : ℤ, z^3=missing := by
  rintro ⟨z,hz⟩
  have obstruction : ∀ t : ZMod 19, t^3≠(missing:ZMod 19) := by decide +kernel
  apply obstruction (z:ZMod 19)
  simpa only [Int.cast_pow] using congrArg (fun w : ℤ => (w:ZMod 19)) hz

/-- Sorting both physical axes cyclically shifts the crossed columns. -/
theorem sorted_cross (i j : I) : cross sortedValues i j=cubeTable i (j+1) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem ordered_values :
    SixGapSharpness.IsAdditive sortedValues ∧
    (∀ i j : I, 0<sortedValues i j) ∧
    (∀ i j k : I, j<k → sortedValues i j<sortedValues i k) ∧
    (∀ i j k : I, i<k → sortedValues i j<sortedValues k j) ∧
    (∀ i j k l : I, sortedValues i j=sortedValues k l → i=k ∧ j=l) := by
  unfold SixGapSharpness.IsAdditive
  decide +kernel

def scale : I → ℤ := ![1,1,7]

def seed : Grid ℤ := ![![5,18036,15147],![62253,100183,4437],![14076,9180,775]]

noncomputable def residual (z : ℤ_[7]) (i j : I) : ℤ_[7] :=
  if i=0 ∧ j=0 then z else (seed i j:ℤ_[7])

local notation "red" => (PadicInt.toZMod : ℤ_[7] →+* ZMod 7)

noncomputable def padicMinor (r : Grid ℤ_[7]) (i j : I) :=
  r (i+1) (j+1)*r (i+2) (j+2)-r (i+1) (j+2)*r (i+2) (j+1)

private theorem reduce_residual {z : ℤ_[7]} (hz : red z=5) (i j : I) :
    red (residual z i j)=(seed i j:ZMod 7) := by
  fin_cases i <;> fin_cases j <;> simp [residual,seed,hz,map_ofNat]

private theorem residual_units {z : ℤ_[7]} (hz : red z=5) :
    (∀ i j, red (residual z i j)≠0) ∧
    (∀ i j, red (padicMinor (residual z) i j)≠0) := by
  have entries : ∀ i j, (seed i j:ZMod 7)≠0 := by decide +kernel
  have minors : ∀ i j, (rootMinor seed i j:ZMod 7)≠0 := by decide +kernel
  constructor
  · intro i j
    rw [reduce_residual hz]
    exact entries i j
  · intro i j
    simpa only [padicMinor,map_sub,map_mul,reduce_residual hz,rootMinor,Int.cast_sub,Int.cast_mul]
      using minors i j

/-- The displayed factors are the exact local row and column factors,
since every entry of the residual table reduces to a nonzero element. -/
theorem exact_local_overlap :
    ∃ z : ℤ_[7], z^3=(missing:ℤ_[7]) ∧ red z=5 ∧
      (∀ i j, (cubeTable i j:ℤ_[7])=((scale i:ℤ_[7])*residual z i j*(scale j:ℤ_[7]))^3) ∧
      (∀ i j, red (residual z i j)≠0) ∧
      (∀ i j, red (padicMinor (residual z) i j)≠0) := by
  obtain ⟨z,hz,phase⟩ := lift_unit (a:=5) (w:=missing) (by decide +kernel) (by decide +kernel)
  refine ⟨z,hz,phase,?_,residual_units phase⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [cubeTable,knownRoots,scale,residual,seed,hz]

/-- All complementary minors retain their unit reduction after physical sorting. -/
theorem sorted_residual_minors {z : ℤ_[7]} (hz : red z=5) (i j : I) :
    red (padicMinor (fun k l => residual z k (l+1)) i j)≠0 := by
  simpa only [padicMinor,add_assoc,add_left_comm,add_comm]
    using (residual_units hz).2 i (j+1)

/-- The two factor depths are 1, the common cube sum has order 3,
and the exact denominator excess at 7 is therefore 7 cubed. -/
theorem exact_deficit :
    (7:ℤ)^3∣commonSum ∧ ¬ (7:ℤ)^4∣commonSum ∧
    (7:ℕ)^6/((7:ℕ)^6).gcd commonSum.natAbs=(7:ℕ)^3 := by decide +kernel

private def cubeDifference : ℤ := missing*100183^3-(18036*62253)^3

/-- The two diagonal products reduce to 2 and 1. The quadratic factor
has depth 3, while the ordinary difference is a unit. -/
theorem exact_norm_depth {z : ℤ_[7]} (hz : z^3=(missing:ℤ_[7])) (phase : red z=5) :
    let x := z*100183
    let y : ℤ_[7] := 18036*62253
    red x=2 ∧ red y=1 ∧
    (7:ℤ_[7])^3∣x^2+x*y+y^2 ∧ ¬ (7:ℤ_[7])^4∣x^2+x*y+y^2 := by
  let x := z*100183
  let y : ℤ_[7] := 18036*62253
  have rx : red x=2 := by rw [show x=z*100183 by rfl,map_mul,phase,map_ofNat]; decide +kernel
  have ry : red y=1 := by rw [show y=18036*62253 by rfl,map_mul,map_ofNat,map_ofNat]; decide +kernel
  have unit : IsUnit (x-y) := by
    by_contra hu
    have d := (PadicInt.norm_lt_one_iff_dvd (x-y)).mp ((PadicInt.not_isUnit_iff).mp hu)
    obtain ⟨k,hk⟩ := d
    have seven : red (7:ℤ_[7])=0 := by rw [map_ofNat]; decide +kernel
    have e : (2:ZMod 7)-1=0 := by
      have eq := congrArg red hk
      change red (x-y)=red (7*k) at eq
      simpa only [map_sub,rx,ry,map_mul,seven,zero_mul] using eq
    exact (by decide +kernel : (2:ZMod 7)-1≠0) e
  have calcDiff : (cubeDifference:ℤ_[7])=(x-y)*(x^2+x*y+y^2) := by
    dsimp [cubeDifference,x,y]
    push_cast
    linear_combination -(100183:ℤ_[7])^3*hz
  have iff (n : ℕ) :
      (7:ℤ_[7])^n∣x^2+x*y+y^2 ↔ (7:ℤ)^n∣cubeDifference := by
    rw [←unit.dvd_mul_left,←calcDiff]
    exact PadicInt.pow_p_dvd_int_iff n cubeDifference
  exact ⟨rx,ry,(iff 3).mpr (by decide +kernel),fun h => (by decide +kernel : ¬ (7:ℤ)^4∣cubeDifference)
    ((iff 4).mp h)⟩

#print axioms exact_eight
#print axioms missing_not_cube
#print axioms sorted_cross
#print axioms ordered_values
#print axioms exact_local_overlap
#print axioms sorted_residual_minors
#print axioms exact_deficit
#print axioms exact_norm_depth

end OMA.SemiMagicCubes.WholeSquareXiaoSplitOverlap
