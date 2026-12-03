import WholeSquareRungeCRT

/-! Simultaneous fixed-axis-ratio local prescriptions and the count of
phase vectors up to complex conjugation at joint infinity. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint
open CRT

/-- Two ordered nonreal branch labels with no fixed label. All four
labels occur in each shifted triple as k varies. -/
def nextLabel (k : Fin 4) : Fin 4 := k+1

theorem mismatched : (∀ k,nextLabel k≠k) ∧ Function.Surjective nextLabel := by decide +kernel

/-- The nonzero sign orbit of a vector of cubic-root exponents has a
unique representative whose first nonzero exponent is 1. -/
def canonical : List (ZMod 3) → Prop
  | [] => True
  | x :: tail => if x=0 then canonical tail else x=1

theorem signs (v : List (ZMod 3)) :
    canonical v ∨ canonical (v.map Neg.neg) := by
  induction v with
  | nil => exact Or.inl trivial
  | cons x v ih =>
    by_cases zero : x=0
    · simpa [canonical,zero] using ih
    · have choice : ∀ t : ZMod 3,t≠0 → t=1 ∨ -t=1 := by decide
      simpa [canonical,zero] using choice x zero

theorem unique_sign (v : List (ZMod 3)) (c : canonical v) (d : canonical (v.map Neg.neg)) :
    ∀ x∈v,x=0 := by
  induction v with
  | nil => simp
  | cons x v ih =>
    by_cases zero : x=0
    · simp [canonical,zero] at c d
      simpa [zero] using ih c d
    · have a : x=1 := by simpa [canonical,zero] using c
      have b : -x=1 := by simpa [canonical,zero] using d
      subst x; exact (by decide : -(1 : ZMod 3)≠1) b |>.elim

private def words : ℕ → List (List (ZMod 3))
  | 0 => [[]]
  | k+1 => ([0,1,-1] : List (ZMod 3)).flatMap fun t => (words k).map (t :: ·)

private def representatives : ℕ → List (List (ZMod 3))
  | 0 => [[]]
  | k+1 => (representatives k).map (0 :: ·) ++ (words k).map (1 :: ·)

theorem counted_representatives : (representatives 3).length=14 ∧
    (representatives 4).length=41 ∧ (representatives 5).length=122 := by decide +kernel

def signOrbits (k : ℕ) := 1+∑ i∈Finset.range k,3^i

theorem joint_pole_counts : signOrbits 3=14 ∧ signOrbits 4=41 ∧ signOrbits 5=122 := by
  decide +kernel

theorem sign_orbit_formula (k : ℕ) : 2*signOrbits k=3^k+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold signOrbits at *
    rw [Finset.sum_range_succ,pow_succ]
    omega

/-- CRT on the three affine parameters, leaving both directional gap
ratios fixed. All six anchor positions can receive independent local data. -/
theorem fixed_ratios_crt {ι : Type*} [Fintype ι] (a b : I → ℕ) (q t h v : ι → ℕ)
    (nz : ∀ s,q s≠0) (cop : Pairwise (fun i j => (q i).Coprime (q j))) :
    ∃ T H V : ℕ, (∀ s,T ≡ t s [MOD q s] ∧ H ≡ h s [MOD q s] ∧ V ≡ v s [MOD q s]) ∧
      ∀ s i j, T+H*a j^3+V*b i^3 ≡ t s+h s*a j^3+v s*b i^3 [MOD q s] := by
  classical
  let recov (f : ι → ℕ) := Nat.chineseRemainderOfFinset f q Finset.univ
    (fun s _ => nz s) (fun _ _ _ _ ne => cop ne)
  have pick (f : ι → ℕ) (s : ι) := (recov f).property s (Finset.mem_univ _)
  exact ⟨recov t,recov h,recov v,fun s => ⟨pick t s,pick h s,pick v s⟩,
    fun s i j => ((pick t s).add ((pick h s).mul_right _)).add ((pick v s).mul_right _)⟩

#print axioms mismatched
#print axioms signs
#print axioms unique_sign
#print axioms counted_representatives
#print axioms joint_pole_counts
#print axioms sign_orbit_formula
#print axioms fixed_ratios_crt
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
