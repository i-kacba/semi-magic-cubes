import RowThreeSplitFinitenessKnown
import RowThreeSplitReduction
import RowThreeSplitLabelSieve

/-! Composition of the two finite sieve certificates with the line theorem.
The local residue test and the bounded integer test are separate hypotheses. -/

namespace OMA.SemiMagicCubes.ThirdRowThreeSplit

open RowThreeSplitMasks RowThreeSplitCharts ThirdRowDenominator

def LocalMaskInclusion : Prop :=
  ∀ k n, (∀ pm ∈ table, Chart pm.1 k n) → Allowed k n

def BoundedLabels : Prop :=
  ∀ k n, 0<n → n≤6*8727992 → Allowed k n → n∈known k

private theorem primes_of_table {pm : ℕ × (Fin 4 → ℕ)} (hm : pm∈table) :
    pm.1.Prime ∧ pm.1≠3 := by
  have check : table.all (fun e => decide (e.1.Prime ∧ e.1≠3))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ hm)

/-- Conditional classification at the common denominator class of the two
known bases, with unrestricted exponents and at most three split primes. -/
theorem compatible_iff_of_sieves (localTest : LocalMaskInclusion) (bounded : BoundedLabels)
    {T : ℚ} {w : ℕ} (hd : T.den=133*w^3)
    (few : (w.primeFactors.filter (fun p => p%3=1)).card≤3) :
    Compatible T ↔ T=13824/133 ∨ T=1520875/3591 := by
  constructor
  · intro h
    obtain ⟨ht,a,b,c,u,hu,ha,du,hb,hc⟩ := compatible_iff.mp h
    have uw : u=w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
    subst u
    have wd : w∣T.den := by rw [hd]; exact dvd_mul_of_dvd_right (dvd_pow_self w (by decide : 3 ≠ 0)) _
    have cop : a.Coprime w := (Nat.coprime_pow_left_iff (by decide : 0<3) a w).mp
      (ha ▸ T.reduced.coprime_dvd_right wd)
    have wp : 0<w^3 := pow_pos hu _
    have ab : a<b := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
    have bc : b<c := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
    obtain ⟨k,n,np,nb,line⟩ := RowThreeSplitLines.finite_lines hu ab bc cop hb hc few
    have pass : Allowed k n := localTest k n (by
      intro pm hm
      obtain ⟨hp,h3⟩ := primes_of_table hm
      exact RowThreeSplitReduction.row_chart hp h3 hu ab bc cop hb hc line)
    exact RowThreeSplitFiniteness.base_of_known ht hu ha hd hb hc (bounded k n np nb pass) line
  · obtain ⟨b₁,b₂,_,d₁,d₂,_⟩ := PrimitiveRowFibers.two_bases
    rintro (rfl|rfl)
    · exact ⟨b₁,1,by rw [d₁]; norm_num⟩
    · exact ⟨b₂,1/3,by rw [d₂]; norm_num⟩

/-- The arithmetic label sieve is discharged. The local geometric inclusion is
sufficient for the complete at-most-three-prime classification. -/
theorem compatible_iff_of_local (localTest : LocalMaskInclusion) {T : ℚ} {w : ℕ}
    (hd : T.den=133*w^3) (few : (w.primeFactors.filter (fun p => p%3=1)).card≤3) :
    Compatible T ↔ T=13824/133 ∨ T=1520875/3591 :=
  compatible_iff_of_sieves localTest RowThreeSplitLabelSieve.mem_known hd few

#print axioms compatible_iff_of_local
#print axioms compatible_iff_of_sieves

end OMA.SemiMagicCubes.ThirdRowThreeSplit
