import WholeSquareProductShapeLocalFinite

/-! A single ordered rational interior shape survives all finite sets of local boundary tests. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape.Local.Sample
open CubeProgressions

def k : ℚ := 1-(1/9)^3
def v : ℚ := 1-(1/10)^3
def w : ℚ := 1-(14329251/384234031)^3

theorem ordered : Ordered k v w := by norm_num [Ordered,k,v,w]

theorem roots : (1/9:ℚ)^3=1-k ∧ (1/10:ℚ)^3=1-v ∧
    (14329251/384234031:ℚ)^3=1-w ∧ (2/15:ℚ)^3=1-k*v ∧
    (389010439/3458106279:ℚ)^3=1-k*w := by norm_num [k,v,w]

theorem interior : Interior k v w :=
  ⟨⟨_,roots.2.1⟩,⟨_,roots.2.2.1⟩,⟨_,roots.2.2.2.1⟩,⟨_,roots.2.2.2.2⟩⟩

/-- This same fixed shape works for every finite set. The one positive rational
perturbation and one admissible scale in the conclusion work simultaneously at its primes. -/
theorem finite_parameters (S : Finset Nat.Primes) :
    ∃ t : ℚ, 0<t ∧ t<1/100 ∧ InRange v w (scale t) ∧ Passes S k v w (scale t) :=
  finite_lifts ordered ⟨_,roots.1⟩ interior.1 interior.2.1 S

theorem finite_scales (S : Finset Nat.Primes) :
    ∃ h : ℚ, InRange v w h ∧ Passes S k v w h := by
  obtain ⟨t,_,_,range,localCubes⟩ := finite_parameters S
  exact ⟨scale t,range,localCubes⟩

theorem no_finite_prime_obstruction :
    ¬ ∃ S : Finset Nat.Primes, ∀ h : ℚ, InRange v w h → ¬ Passes S k v w h := by
  rintro ⟨S,excluded⟩
  obtain ⟨h,admissible,ok⟩ := finite_scales S
  exact excluded h admissible ok

theorem no_individual_prime_obstruction (p : Nat.Primes) :
    ∃ h : ℚ, InRange v w h ∧ @BoundaryAt p.val ⟨p.property⟩ k v w h := by
  obtain ⟨h,admissible,ok⟩ := finite_scales {p}
  exact ⟨h,admissible,ok p (Finset.mem_singleton_self _)⟩

#print axioms ordered
#print axioms roots
#print axioms interior
#print axioms finite_parameters
#print axioms finite_scales
#print axioms no_finite_prime_obstruction
#print axioms no_individual_prime_obstruction
end OMA.SemiMagicCubes.WholeSquareProductShape.Local.Sample
