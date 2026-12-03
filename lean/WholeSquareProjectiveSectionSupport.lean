import WholeSquareProjectiveTransversalFiniteness
import WholeSquareIdentityPowers

/-! Prime support of the ninth-cube section and finite menus of rectangle ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveSectionSupport

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalAbelianIntegral WholeSquareProjectiveTransversalBudget
open WholeSquareCanonicalFibres

/-- At a crossed corner the primitive section divides the *actual* selected
projective coordinate times two cube divisors and the fixed corner multiple. -/
theorem section_divides {g : Grid ℤ} (pos : ∀ i j, 0<g i j)
    {D s a b c d L K : ℤ} (gp : 0<D) (sp : 0<s) (lp : 0<L)
    (ab : a<b) (ac : a<c)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (la : a∣L) (lb : b∣L) (lc : c∣L) (ld : d∣L) (dv : ∀ σ, D ∣ transProd g σ)
    (row : (g 2 1)^3-(g 2 0)^3=(b^3-a^3)*s^3)
    (col : (g 1 2)^3-(g 0 2)^3=(c^3-a^3)*s^3)
    (last : (g 2 2)^3+(g 0 0)^3=(g 2 0)^3+(g 0 2)^3)
    (score : g 0 1*g 1 0*g 2 2=K*D) :
    let h := gcd3 s (g 2 0) (g 2 1)
    let j := gcd3 s (g 0 2) (g 1 2)
    ∃ n x u : ℤ, 0<n ∧ g 2 2*s=h*j*n ∧
      branchValue a (g 2 0/h) (g 0 2/j) (s/h) (s/j)=n^3 ∧
      x^3∣b^3-a^3 ∧ u^3∣c^3-a^3 ∧ n*b*c ∣ K*L*x*u := by
  dsimp only
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  obtain ⟨n,np,en,fe,_⟩ := projective_section_budget pos gp sp lp ab ac
    sa sb sc sd la lb lc ld dv row col last score.le
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  obtain ⟨x,xe,xd⟩ := exterior_quotient sp (sub_pos.mpr (mono ab)) row
  obtain ⟨u,ue,ud⟩ := exterior_quotient sp (sub_pos.mpr (mono ac)) col
  obtain ⟨t,et⟩ := exterior_content sa sb sc sd la lb lc ld dv
  change (Int.gcd (g 2 0) (g 2 1):ℤ)=h*x at xe
  change (Int.gcd (g 0 2) (g 1 2):ℤ)=j*u at ue
  change g 2 2*s=h*j*n at en
  rw [xe,ue] at et
  rw [sb,sc] at score
  have nz : s*h*j≠0 := by
    intro z
    have e : s*(g 2 2*s)=0 := by rw [en]; linear_combination n*z
    exact (mul_pos sp (mul_pos (pos 2 2) sp)).ne' e
  refine ⟨n,x,u,np,en,fe,xd,ud,t,?_⟩
  apply mul_left_cancel₀ nz
  calc (s*h*j)*(K*L*x*u) = K*(D*t) := by rw [←et]; ring
       _ = (s*b*(s*c)*g 2 2)*t := by rw [←mul_assoc,←score]
       _ = _ := by linear_combination s*b*c*t*en

/-- Away from fixed corner constants, a prime in the section must divide
the selected coordinate, regardless of the exponent of that prime. -/
theorem section_prime {p : ℕ} (hp : p.Prime) {n b c K L x u H V : ℤ}
    (pn : (p:ℤ)∣n) (div : n*b*c∣K*L*x*u) (hx : x^3∣H) (hu : u^3∣V) :
    (p:ℤ)∣K ∨ (p:ℤ)∣L*H*V := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have h := pr.dvd_or_dvd (((pn.mul_right b).mul_right c).trans div)
  rcases h with klx|pu
  · rcases pr.dvd_or_dvd klx with kl|px
    · rcases pr.dvd_or_dvd kl with pk|pl
      · exact Or.inl pk
      · exact Or.inr ((pl.mul_right H).mul_right V)
    · exact Or.inr ((dvd_mul_of_dvd_right ((px.trans (dvd_pow_self x (by decide : 3 ≠ 0))).trans hx) L).mul_right V)
  · exact Or.inr (dvd_mul_of_dvd_right ((pu.trans (dvd_pow_self u (by decide : 3 ≠ 0))).trans hu) _)

/-- Finite menu of proper fractions a/b when b³-a³ has bounded fourth-power
cofactor. The external Darmon--Granville input uses the reciprocal b/a. -/
def ratioMenu (B : ℕ) : Set ℚ :=
  (fun t : ℚ => t⁻¹) '' (⋃ c ∈ Set.Icc (1:ℕ) B, WholeSquareIdentityPowers.quarticParameter c)

theorem finite_ratio_menu (dg : WholeSquareIdentityPowers.DarmonGranville) (B : ℕ) :
    (ratioMenu B).Finite :=
  ((Set.finite_Icc _ _).biUnion fun c hc => dg c hc.1).image _

/-- Neither a denominator nor a transversal coordinate is bounded in these
hypotheses. The two anchored rectangles together reconstruct the primitive grid. -/
theorem finite_two_power_ratios (dg : WholeSquareIdentityPowers.DarmonGranville)
    (curves : FibreFinite) (B : ℕ) :
    {g ∈ candidates | ratio g 1 ∈ ratioMenu B ∧ ratio g 2 ∈ ratioMenu B}.Finite :=
  finite_two_ratios curves (finite_ratio_menu dg B)

#print axioms section_divides
#print axioms section_prime
#print axioms finite_ratio_menu
#print axioms finite_two_power_ratios
end OMA.SemiMagicCubes.WholeSquareProjectiveSectionSupport
