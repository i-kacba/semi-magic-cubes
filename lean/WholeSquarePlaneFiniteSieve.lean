import WholeSquarePlaneSieveBridge
import WholeSquareTieIndexCertificate
import WholeSquareTieEllipticPairEffectiveReview

/-! The finite sieve eliminates the entire low-rank branch given the arm height bound. -/
namespace OMA.SemiMagicCubes.WholeSquarePlaneFiniteSieve

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSixShiftGlobal (Plane)
open WholeSquareSixShiftShared (cells)
open WholeSquareSixShiftBands (readValue)
open WholeSquareTieEllipticPairEffective
open WholeSquarePlaneSieveBridge (physical_indices)
open WholeSquareTieIndexCertificate (no_equation_19100)

theorem large_arm {a : Indices} (hs : surfaceIndices a)
    (hn : a.1 ≠ 1) (hm : a.2.1 ≠ 1) :
    19100 < |a.1| ∨ 19100 < |a.2.1| := by
  by_contra! h
  obtain ⟨hc,_,he⟩ := hs
  have n : WholeSquareTieIndexSieve.eligible 19100 a.1 :=
    ⟨(abs_le.mp h.1).1,(abs_le.mp h.1).2,hc.1,hn⟩
  have m : WholeSquareTieIndexSieve.eligible 19100 a.2.1 :=
    ⟨(abs_le.mp h.2).1,(abs_le.mp h.2).2,hc.2.1,hm⟩
  rcases he with e|e|e
  · exact no_equation_19100 0 n m hc.2.2 (by simpa [WholeSquareTieIndexSieve.RationalEquation,marks] using e)
  · exact no_equation_19100 1 n m hc.2.2 (by simpa [WholeSquareTieIndexSieve.RationalEquation,marks] using e)
  · exact no_equation_19100 2 n m hc.2.2 (by simpa [WholeSquareTieIndexSieve.RationalEquation,marks] using e)

theorem plane_requires_large_arm {g : Grid ℤ} (hg : g ∈ candidates) (low : Plane (cells hg)) :
    ∃ a : Indices, surfaceIndices a ∧ WholeSquarePlaneSieveBridge.eligible a ∧
      (19100 < |a.1| ∨ 19100 < |a.2.1|) := by
  obtain ⟨a,hs,ha⟩ := physical_indices hg low
  exact ⟨a,hs,ha,large_arm hs ha.2.1 ha.2.2.1⟩

theorem no_plane_of_arm_bound
    (bound : ∀ a : Indices, surfaceIndices a → WholeSquarePlaneSieveBridge.eligible a →
      |a.1| ≤ 19100 ∧ |a.2.1| ≤ 19100)
    {g : Grid ℤ} (hg : g ∈ candidates) : ¬ Plane (cells hg) := by
  intro low
  obtain ⟨a,hs,ha,h⟩ := plane_requires_large_arm hg low
  obtain ⟨n,m⟩ := bound a hs ha
  exact h.elim (not_lt_of_ge n) (not_lt_of_ge m)

open WholeSquareTieEllipticPairEffectiveReview (naturalHeight signed_indices ambient_quadric_cutoff)
open WholeSquareSixShiftArithmetic (B)

theorem no_plane_of_height_estimates
    (geometry : ∀ a : Indices, surfaceIndices a → WholeSquarePlaneSieveBridge.eligible a →
      let H := ((a.1:ℝ)^2 + (a.2.1:ℝ)^2 + (a.2.2:ℝ)^2) * naturalHeight B
      ∃ (d R hL hD hP : ℝ), 0 ≤ d ∧ d ≤ 9*10^4 ∧ d*R ≤ 18*H/10^2 ∧
        hL ≤ 6*d*R+60*d ∧ hD ≤ 700 ∧ 3*H ≤ hP+15 ∧ hP ≤ 2*hL+d*hD+28*d)
    {g : Grid ℤ} (hg : g ∈ candidates) : ¬ Plane (cells hg) := by
  apply no_plane_of_arm_bound _ hg
  intro a hs ha
  obtain ⟨d,R,hL,hD,hP,d0,dmax,residual,line,quadric,point,bezout⟩ := geometry a hs ha
  have h := ambient_quadric_cutoff d0 dmax residual line quadric point bezout
  have c := signed_indices (a:=a.1) (b:=a.2.1) (c:=a.2.2) rfl h
  exact ⟨c.1,c.2.1⟩

#print axioms no_plane_of_height_estimates
#print axioms large_arm
#print axioms plane_requires_large_arm
#print axioms no_plane_of_arm_bound
end OMA.SemiMagicCubes.WholeSquarePlaneFiniteSieve
