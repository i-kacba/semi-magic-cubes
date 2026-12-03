import WholeSquareRootPairSieveNormBudget
import WholeSquareOmittedGapNumerator

/-! Exact minimum, median and maximum contributions of all six axial gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareNumeratorNormMedian

open ResearchClaims WholeSquarePhasePartition WholeSquareQuarticNumerator
open WholeSquareMixedMinor WholeSquarePairContentHeight WholeSquareLineContentHeight
open WholeSquareGapRemainder (remainder)
open scoped BigOperators

def u (g : Grid ℤ) (i : Fin 3) : ℕ := gcdThree (d g i 0) (d g i 1) (d g i 2)

private theorem u_dvd_c (g : Grid ℤ) (i : Fin 3) : u g i ∣ c g i :=
  (Nat.gcd_dvd_left _ _).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))

theorem step_product {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (∏ j, d g i j) = u g i * c g i * l g i := by
  let a := d g i 0
  let b := d g i 1
  let e := d g i 2
  have ha : a≠0 := (pair_nz hg i 0).1
  have hb : b≠0 := (pair_nz hg i 1).1
  have he : e≠0 := (pair_nz hg i 2).1
  have ab : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have ae : a.gcd e ≠ 0 := Nat.gcd_ne_zero_left ha
  have be : b.gcd e ≠ 0 := Nat.gcd_ne_zero_left hb
  rw [Fin.prod_univ_three]
  change a*b*e = gcdThree a b e * lcmThree (a.gcd b) (a.gcd e) (b.gcd e) * lcmThree a b e
  apply Nat.factorization_inj (mul_ne_zero (mul_ne_zero ha hb) he)
    (mul_ne_zero (mul_ne_zero (gcdThree_ne_zero ha) (lcmThree_ne_zero ab ae be))
      (lcmThree_ne_zero ha hb he))
  ext p
  simp only [Nat.factorization_mul (mul_ne_zero ha hb) he, Nat.factorization_mul ha hb,
    Nat.factorization_mul (mul_ne_zero (gcdThree_ne_zero ha) (lcmThree_ne_zero ab ae be))
      (lcmThree_ne_zero ha hb he), Nat.factorization_mul (gcdThree_ne_zero ha) (lcmThree_ne_zero ab ae be),
    Finsupp.add_apply, factorization_gcdThree ha hb he, factorization_lcmThree ab ae be,
    factorization_lcmThree ha hb he, Nat.factorization_gcd ha hb, Nat.factorization_gcd ha he,
    Nat.factorization_gcd hb he, Finsupp.inf_apply]
  omega

theorem gap_balance {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (SixGaps.gap g i).natAbs^2 * u g i = (∏ j, d g i j) * (n g i)^2 * s g i := by
  rw [gap_eq_nl hg i, step_product hg i, l_eq_sc]
  ring

theorem norm_balance {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (∏ j, q g i j) * n g i = ((n g i)^2 * s g i)^2 * (c g i / u g i) := by
  have dn (j : Fin 3) := (pair_nz hg i j).1
  have un : u g i ≠ 0 := gcdThree_ne_zero (dn 0)
  have dp : (∏ j, d g i j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => dn j)
  have prod : (∏ j, d g i j) * (∏ j, q g i j) = (SixGaps.gap g i).natAbs^3 := by
    rw [← Finset.prod_mul_distrib]
    simp only [← gap_eq_mul hg i, Fin.prod_univ_three]
    ring
  have cu := Nat.div_mul_cancel (u_dvd_c g i)
  apply mul_left_cancel₀ dp
  calc
    _ = (SixGaps.gap g i).natAbs^3 * n g i := by rw [← prod]; ring
    _ = _ := by
      rw [gap_eq_nl hg i, step_product hg i, l_eq_sc]
      calc
        _ = (n g i)^4 * (s g i)^3 * (c g i)^2 * c g i := by ring
        _ = (n g i)^4 * (s g i)^3 * (c g i)^2 * ((c g i / u g i) * u g i) := by rw [cu]
        _ = _ := by ring

def both (g : Grid ℤ) (f : Grid ℤ → Fin 3 → ℤ) : ℤ :=
  (∏ i, f g i) * ∏ i, f (SixGaps.transpose g) i

private theorem both_mul (g : Grid ℤ) (a b : Grid ℤ → Fin 3 → ℤ) :
    both g (fun f i => a f i * b f i) = both g a * both g b := by
  simp only [both, Finset.prod_mul_distrib]
  ring

private theorem both_sq (g : Grid ℤ) (a : Grid ℤ → Fin 3 → ℤ) :
    both g (fun f i => (a f i)^2) = (both g a)^2 := by
  simp only [pow_two, both_mul]

private theorem both_congr {g : Grid ℤ} (hg : SortedRootGrid g)
    {a b : Grid ℤ → Fin 3 → ℤ} (h : ∀ {f}, SortedRootGrid f → ∀ i, a f i=b f i) :
    both g a=both g b := by
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl (fun i _ => h hg i))
    (Finset.prod_congr rfl (fun i _ => h (f:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) i))

def normGcds (g : Grid ℤ) := both g (fun f i => (n f i : ℤ))
def spread (g : Grid ℤ) := both g (fun f i => (s f i : ℤ))
def stepGcds (g : Grid ℤ) := both g (fun f i => (u f i : ℤ))
def medianQuotient (g : Grid ℤ) := both g (fun f i => ((c f i / u f i : ℕ) : ℤ))
def allNorms (g : Grid ℤ) := both g (fun f i => (∏ j, (q f i j : ℤ)))
def packet (g : Grid ℤ) := normGcds g ^ 2 * spread g
def charge (g : Grid ℤ) (V : ℤ) := stepGcds g * (minor g * (Matrix.of g).det * V)^2

private theorem steps_eq {g : Grid ℤ} (hg : SortedRootGrid g) :
    both g (fun f i => ∏ j, (d f i j : ℤ)) = rootSteps g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      (∏ i, ∏ j, (d f i j : ℤ))=allRootSteps f := by
    simp only [d_cast hf]
    exact Fin.prod_univ_three _
  exact congrArg₂ (· * ·) (axis hg) (axis (AxialSearch.transpose_grid hg))

theorem full_step_balance {g : Grid ℤ} (hg : SortedRootGrid g) :
    (SixGaps.gapProduct g)^2 * stepGcds g = rootSteps g * packet g := by
  have h {f : Grid ℤ} (hf : SortedRootGrid f) (i : Fin 3) :
      SixGaps.gap f i ^ 2 * (u f i : ℤ) =
        (∏ j, (d f i j : ℤ)) * ((n f i : ℤ)^2 * (s f i : ℤ)) := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) (gap_balance hf i)
    push_cast at e
    simpa only [abs_of_nonneg (ResidualGapProduct.gap_pos hf i).1.le,mul_assoc] using e
  have e := both_congr hg h
  simp only [both_mul, both_sq, steps_eq hg] at e
  exact e

theorem full_norm_balance {g : Grid ℤ} (hg : SortedRootGrid g) :
    allNorms g * normGcds g = packet g ^ 2 * medianQuotient g := by
  have h {f : Grid ℤ} (hf : SortedRootGrid f) (i : Fin 3) :
      (∏ j, (q f i j : ℤ)) * (n f i : ℤ) =
        (((n f i : ℤ)^2 * (s f i : ℤ))^2) * ((c f i / u f i : ℕ) : ℤ) := by
    exact_mod_cast norm_balance hf i
  have e := both_congr hg h
  simp only [both_mul, both_sq] at e
  exact e

#print axioms step_product
#print axioms gap_balance
#print axioms norm_balance
#print axioms full_step_balance
#print axioms full_norm_balance

end OMA.SemiMagicCubes.WholeSquareNumeratorNormMedian
