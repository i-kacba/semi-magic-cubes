import WholeSquarePrimitiveTransversalCharts
import WholeSquareIdentityBoundary

/-! Exact fixed-support arithmetic for any transversal chart. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSupport

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareProjectiveTransversalFiniteness
open WholeSquareIdentityHesse (supported integralAt)

def ratio (g : Grid ℤ) (σ τ : Perm) : ℚ := (transProd g τ : ℚ) / transProd g σ

private def raw (g : Grid ℤ) (σ : Perm) : ℕ := (transProd g σ).natAbs

private theorem raw_pos {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) :
    0 < transProd g σ :=
  mul_pos (mul_pos (hg.1.2.1 0 _) (hg.1.2.1 1 _)) (hg.1.2.1 2 _)

private theorem raw_eq (g : Grid ℤ) (σ : Perm) :
    raw g σ = transversalContent g * (projectiveCoordinate g σ).natAbs := by
  have e := Int.ediv_mul_cancel (content_dvd g σ)
  change projectiveCoordinate g σ * (transversalContent g : ℤ) = transProd g σ at e
  simpa only [raw,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] using (congrArg Int.natAbs e).symm

private theorem den_eq {g : Grid ℤ} (hg : g∈candidates) (σ τ : Perm) :
    (ratio g σ τ).den = raw g σ / (raw g τ).gcd (raw g σ) := by
  unfold ratio raw
  rw [←Rat.divInt_eq_div,Rat.den_divInt,if_neg (raw_pos hg σ).ne']
  simp only [Int.gcd,Nat.gcd_comm]

/-- A common denominator for all five affine coordinates is exactly a
multiple of the chosen primitive transversal coordinate. -/
theorem denominator_iff {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) (d : ℕ) :
    (∀ τ : Perm, (ratio g σ τ).den ∣ d) ↔ (projectiveCoordinate g σ).natAbs ∣ d := by
  have pos : 0 < transversalContent g := by exact_mod_cast content_pos hg.1.2.1
  constructor
  · intro h
    have divs (τ : Perm) : raw g σ ∣ d * raw g τ := by
      have q := h τ
      rw [den_eq hg] at q
      have eq := Nat.div_mul_cancel (Nat.gcd_dvd_right (raw g τ) (raw g σ))
      rw [←eq]
      exact mul_dvd_mul q (Nat.gcd_dvd_left ..)
    have all : raw g σ ∣ d * transversalContent g := by
      change raw g σ ∣ d * (Finset.univ : Finset Perm).gcd (raw g)
      have big : raw g σ ∣ (Finset.univ : Finset Perm).gcd (fun τ => d * raw g τ) :=
        Finset.dvd_gcd_iff.mpr fun τ _ => divs τ
      simpa only [Finset.gcd_mul_left,normalize_eq] using big
    rw [raw_eq g, mul_comm d] at all
    exact (Nat.mul_dvd_mul_iff_left pos).mp all
  · intro h τ
    have e (κ : Perm) :
        transProd g κ = (transversalContent g:ℤ)*projectiveCoordinate g κ := by
      rw [mul_comm]
      exact (Int.ediv_mul_cancel (content_dvd g κ)).symm
    have nz : ((transversalContent g : ℕ):ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have r : ratio g σ τ = (projectiveCoordinate g τ:ℚ)/(projectiveCoordinate g σ:ℚ) := by
      rw [ratio,e τ,e σ]
      push_cast
      exact mul_div_mul_left _ _ nz
    rw [r,←Rat.divInt_eq_div]
    exact (Int.natCast_dvd.mp (Rat.den_dvd _ _)).trans h

/-- The arithmetic equivalence uses the full common gcd, including the
nine residual corner overlaps. -/
theorem integral_iff {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) (S : Finset ℕ) :
    (∀ τ : Perm, integralAt S (ratio g σ τ)) ↔ supported S (projectiveCoordinate g σ) := by
  constructor
  · intro h p hp hpK
    have dk : (projectiveCoordinate g σ).natAbs ∣ ∏ τ : Perm, (ratio g σ τ).den :=
      (denominator_iff hg σ _).mp fun τ => Finset.dvd_prod_of_mem _ (Finset.mem_univ τ)
    have hd := (Int.natCast_dvd.mp hpK).trans dk
    obtain ⟨τ,_,ht⟩ := (hp.prime.dvd_finsetProd_iff (fun τ : Perm => (ratio g σ τ).den)).mp hd
    exact h τ p hp (Int.natCast_dvd_natCast.mpr ht)
  · intro h τ p hp hτ
    have ht := Int.natCast_dvd_natCast.mp hτ
    have hk := ht.trans ((denominator_iff hg σ _).mpr dvd_rfl τ)
    exact h p hp (Int.natCast_dvd.mpr hk)

theorem residual_denominator_iff {g : Grid ℤ} (hg : g∈candidates) (σ : Perm) (d : ℕ) :
    (∀ τ : Perm, (ratio g σ τ).den ∣ d) ↔
      WholeSquareProjectiveCellFactors.cells g σ /
        WholeSquarePrimitiveTransversalCharts.overlapProduct g ∣ d := by
  rw [denominator_iff hg,WholeSquarePrimitiveTransversalCharts.coordinate hg,Int.natAbs_natCast]

private theorem avoiding_cell : ∀ i j : Fin 3, ∃ τ : Perm, τ i≠j := by decide +kernel

/-- A prime at just one root survives the full gcd in precisely the two
transversals through that cell. -/
theorem singleton_support {g : Grid ℤ} {p : ℕ} (hp : p.Prime)
    (i j : Fin 3) (loc : ∀ r s, (p:ℤ) ∣ g r s ↔ r=i ∧ s=j) (τ : Perm) :
    (p:ℤ) ∣ projectiveCoordinate g τ ↔ τ i=j := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have d (κ : Perm) : (p:ℤ)∣transProd g κ ↔ κ i=j := by
    have eq : transProd g κ=∏ r : Fin 3, g r (κ r) := by rw [transProd,Fin.prod_univ_three]
    rw [eq,prime.dvd_finsetProd_iff]
    simp only [Finset.mem_univ,true_and,loc]
    exact ⟨fun ⟨r,h,e⟩ => h ▸ e,fun h => ⟨i,rfl,h⟩⟩
  have unit : ¬ (p:ℤ)∣(transversalContent g:ℤ) := by
    obtain ⟨κ,h⟩ := avoiding_cell i j
    intro q
    exact h ((d κ).mp (q.trans (content_dvd g κ)))
  have e : transProd g τ = (transversalContent g:ℤ)*projectiveCoordinate g τ := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (content_dvd g τ)).symm
  rw [←d τ,e]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,fun h => (prime.dvd_or_dvd h).resolve_left unit⟩

/-- On the nonnegative closure of the ordered score chamber, the largest
cycle remains comparable to the maximum. A vanishing smaller cycle
forces the two largest scores to agree. -/
theorem ordered_boundary {k p q u v r : ℝ} (k0 : 0≤k) (kp : k≤p) (kq : k≤q)
    (pu : p≤u) (qu : q≤u) (uv : u≤v) (r0 : 0<r)
    (prod : k*u*v=p*q*r) (cube : k^3+u^3+v^3=p^3+q^3+r^3) :
    r<2*v ∧ (u=0 → k=0 ∧ p=0 ∧ q=0 ∧ v=r) ∧ (k=0 → p=0 ∨ q=0) := by
  have mono := Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)
  have u0 := k0.trans (kp.trans pu)
  have v0 : 0<v := by
    by_contra! h
    have vZ : v=0 := le_antisymm h (u0.trans uv)
    have uZ : u=0 := le_antisymm (uv.trans_eq vZ) u0
    rw [uZ,vZ] at cube
    nlinarith only [cube,mono.monotone kp,mono.monotone (k0.trans kq),mono r0,pow_pos r0 3]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    nlinarith only [cube,mono.monotone h,mono.monotone uv,mono.monotone kp,
      pow_nonneg (k0.trans kq) 3,pow_pos v0 3]
  · intro h
    have pZ : p=0 := le_antisymm (pu.trans_eq h) (k0.trans kp)
    have qZ : q=0 := le_antisymm (qu.trans_eq h) (k0.trans kq)
    have kZ : k=0 := le_antisymm (kp.trans_eq pZ) k0
    refine ⟨kZ,pZ,qZ,mono.injective ?_⟩
    simpa [kZ,pZ,qZ,h] using cube
  · intro h
    rw [h,zero_mul,zero_mul] at prod
    exact mul_eq_zero.mp ((mul_eq_zero.mp prod.symm).resolve_right r0.ne')

/-- On a fixed Hesse level, the opposite triple is recovered from one
more point on the same elliptic curve and the fixed product. -/
theorem companion_chart {t d p q r : ℚ} (rn : r≠0) (dn : d≠0)
    (prod : p*q*r=d) (cube : p^3+q^3+r^3=3*t*d) :
    p/r=p^2*q/d ∧ q/r=p*q^2/d ∧
      1+(p/r)^3+(q/r)^3=3*t*(p/r)*(q/r) ∧ r^3*(p/r)*(q/r)=d := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (div_eq_div_iff rn dn).mpr
    linear_combination -p*prod
  · apply (div_eq_div_iff rn dn).mpr
    linear_combination -q*prod
  · field_simp [rn]
    linear_combination cube - 3*t*prod
  · calc
      r^3*(p/r)*(q/r)=p*q*r := by field_simp [rn]
      _ = d := prod

#print axioms denominator_iff
#print axioms integral_iff
#print axioms residual_denominator_iff
#print axioms singleton_support
#print axioms ordered_boundary
#print axioms companion_chart

end OMA.SemiMagicCubes.WholeSquareTransversalSupport
