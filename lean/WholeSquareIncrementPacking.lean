import WholeSquareIncrementDiscriminants
import WholeSquareParallelStepHeight

/-! Assemble the inert increment bounds on the concrete primitive grid. -/
namespace OMA.SemiMagicCubes.WholeSquareIncrementPacking

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareParallelStepHeight
open WholeSquareIncrementDiscriminants

noncomputable def inertPart (n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => p % 3 = 2)).prod (· ^ ·)

private theorem filter_le (n : ℕ) :
    n.factorization.filter (fun p => p % 3 = 2) ≤ n.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp

private theorem inertPart_pos (n : ℕ) : 0 < inertPart n := by
  apply Nat.pos_of_ne_zero
  unfold inertPart
  exact Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mono (filter_le n) hp)).ne_zero

private theorem inertPart_depth (n p : ℕ) :
    (inertPart n).factorization p = if p % 3 = 2 then n.factorization p else 0 := by
  unfold inertPart
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le n),Finsupp.filter_apply]

private def rowArm (g : Grid ℤ) (i : Fin 3) : ℕ := Int.gcd (g i 2) (g 2 2)
private def colArm (g : Grid ℤ) (j : Fin 3) : ℕ := Int.gcd (g 2 j) (g 2 2)

/-- The lcm of the inert parts of the four gcds with the southeast root. -/
noncomputable def armLcm (g : Grid ℤ) : ℕ :=
  Nat.lcm (Nat.lcm (inertPart (rowArm g 0)) (inertPart (rowArm g 1)))
    (Nat.lcm (inertPart (colArm g 0)) (inertPart (colArm g 1)))

private theorem armLcm_pos (g : Grid ℤ) : 0 < armLcm g :=
  Nat.lcm_pos (Nat.lcm_pos (inertPart_pos _) (inertPart_pos _))
    (Nat.lcm_pos (inertPart_pos _) (inertPart_pos _))

def gridStepContent (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  stepGcd (g i 2-g i j) (g 2 2-g 2 j) * stepGcd (g 2 j-g i j) (g 2 2-g i 2)

private theorem step_pos {h : ℤ} (hp : 0 < h) (k : ℤ) : 0 < stepGcd h k := by
  exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left k hp.ne')

private theorem scale (h k : ℤ) : h = stepGcd h k * numerator h k := by
  unfold numerator
  exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left h k)).symm

private theorem num_pos {h : ℤ} (hp : 0 < h) (k : ℤ) : 0 < numerator h k :=
  pos_of_mul_pos_right (scale h k ▸ hp) (step_pos hp k).le

private theorem reduced_steps {h k : ℤ} (hp : 0 < h) {p : ℕ} (pr : p.Prime) :
    ¬ ((p:ℤ) ∣ numerator h k ∧ (p:ℤ) ∣ numerator k h) := by
  rintro ⟨hd,kd⟩
  let d := stepGcd h k
  have dp : 0 < d := step_pos hp k
  have comm : stepGcd k h = d := by simp [stepGcd,d,Int.gcd_comm]
  have dsH : d*(p:ℤ) ∣ h := (scale h k).symm ▸ mul_dvd_mul_left d hd
  have dsK : d*(p:ℤ) ∣ k := by
    have eq := scale k h
    rw [comm] at eq
    exact eq.symm ▸ mul_dvd_mul_left d kd
  have le := Int.le_of_dvd dp (Int.dvd_coe_gcd dsH dsK)
  have p1 : (1:ℤ) < p := by exact_mod_cast pr.one_lt
  nlinarith only [le, mul_pos dp (sub_pos.mpr p1)]

private theorem contents_pos {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3}
    (hi : i < 2) (hj : j < 2) : 0 < gridStepContent g i j := by
  exact mul_pos (step_pos (sub_pos.mpr (hg.2.2.1 i hj)) _)
    (step_pos (sub_pos.mpr (hg.2.2.2.1 j hi)) _)

private theorem weight_pos {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3}
    (hi : i < 2) (hj : j < 2) : 0 < gridWeight g i j := by
  exact mul_pos (num_pos (sub_pos.mpr (hg.2.2.1 i hj)) _)
    (num_pos (sub_pos.mpr (hg.2.2.2.1 j hi)) _)

private def rowDepth (p : ℕ) (g : Grid ℤ) (i : Fin 3) : ℕ :=
  min (padicValInt p (g i 2)) (padicValInt p (g 2 2))
private def colDepth (p : ℕ) (g : Grid ℤ) (j : Fin 3) : ℕ :=
  min (padicValInt p (g 2 j)) (padicValInt p (g 2 2))
private def distance (a b : ℕ) : ℕ := a-b+(b-a)

/-- Each rectangle's two step contents pay for its full inert arm distance. -/
theorem rectangle_credit {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3}
    (hi : i < 2) (hj : j < 2) {p : ℕ} [pr : Fact p.Prime] (hp : p % 3 = 2) :
    distance (rowDepth p g i) (colDepth p g j) ≤ padicValInt p (gridStepContent g i j) := by
  let a := g i j
  let b := g i 2
  let c := g 2 j
  let z := g 2 2
  have ab : a < b := hg.2.2.1 i hj
  have ac : a < c := hg.2.2.2.1 j hi
  have bz : b < z := hg.2.2.2.1 2 hi
  have cz : c < z := hg.2.2.1 2 hj
  have ap : 0 < a := hg.2.1 i j
  have eq : a^3+z^3=b^3+c^3 := by
    simpa [a,b,c,z,add_comm] using AxialSearch.rectangle hg i 2 j 2
  let A := stepGcd (b-a) (z-c)
  let B := stepGcd (c-a) (z-b)
  have hA := (step_pos (sub_pos.mpr ab) (z-c)).ne'
  have hB := (step_pos (sub_pos.mpr ac) (z-b)).ne'
  have n₁ := (num_pos (sub_pos.mpr ab) (z-c)).ne'
  have n₂ := (num_pos (sub_pos.mpr cz) (b-a)).ne'
  have n₃ := (num_pos (sub_pos.mpr ac) (z-b)).ne'
  have n₄ := (num_pos (sub_pos.mpr bz) (c-a)).ne'
  have ex₂ : z-c=A*numerator (z-c) (b-a) := by
    simpa [A,stepGcd,Int.gcd_comm] using scale (z-c) (b-a)
  have ex₄ : z-b=B*numerator (z-b) (c-a) := by
    simpa [B,stepGcd,Int.gcd_comm] using scale (z-b) (c-a)
  have hc := reduced_steps (k:=z-c) (sub_pos.mpr ab) pr.out
  have vc := reduced_steps (k:=z-b) (sub_pos.mpr ac) pr.out
  have h := inert_numerator_credit hp ap (ap.trans ac) ab cz eq hA n₁ n₂
    (scale (b-a) (z-c)) ex₂ hc
  have tr : a^3+z^3=c^3+b^3 := by rw [eq,add_comm (b^3) (c^3)]
  have v := inert_numerator_credit hp ap (ap.trans ab) ac bz tr hB n₃ n₄
    (scale (c-a) (z-b)) ex₄ vc
  have e := inert_rectangle_depth hp ap ab ac bz cz eq hA hB n₁ n₂ n₃ n₄
    (scale (b-a) (z-c)) ex₂ (scale (c-a) (z-b)) ex₄ hc vc
  rw [padicValInt.mul n₁ n₃] at e
  change distance (rowDepth p g i) (colDepth p g j) ≤ padicValInt p (A*B)
  rw [padicValInt.mul hA hB]
  change padicValInt p (numerator (b-a) (z-c)) + padicValInt p (numerator (c-a) (z-b)) =
    2*distance (rowDepth p g i) (colDepth p g j) at e
  omega

private theorem capped_min_zero {g : Grid ℤ} (hg : g ∈ candidates) {p : ℕ} [pr : Fact p.Prime] :
    min (min (rowDepth p g 0) (rowDepth p g 1)) (min (colDepth p g 0) (colDepth p g 1)) = 0 := by
  by_contra hn
  have pos : 0 < min (min (rowDepth p g 0) (rowDepth p g 1))
      (min (colDepth p g 0) (colDepth p g 1)) := Nat.pos_of_ne_zero hn
  simp only [lt_min_iff, rowDepth, colDepth] at pos
  have dvd {x : ℤ} (h : 0 < padicValInt p x) : (p:ℤ) ∣ x := by
    simpa only [pow_one] using (pow_dvd_pow (p:ℤ) h).trans (padicValInt_dvd x)
  apply primitive_frame hg.1 hg.2 pr.out
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    exacts [dvd pos.1.1.1, dvd pos.1.2.1, dvd pos.1.1.2]
  · intro j
    fin_cases j
    exacts [dvd pos.2.1.1, dvd pos.2.2.1, dvd pos.2.1.2]

private theorem gcd_depth {p : ℕ} [pr : Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Int.gcd a b).factorization p = min (padicValInt p a) (padicValInt p b) := by
  rw [Int.gcd_def, Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]
  simp only [Finsupp.inf_apply,Nat.factorization_def _ pr.out]
  rfl

private theorem armLcm_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    (armLcm g).factorization p = if p % 3 = 2 then
      max (max (rowDepth p g 0) (rowDepth p g 1)) (max (colDepth p g 0) (colDepth p g 1)) else 0 := by
  have val {a b : ℕ} (an : a ≠ 0) (bn : b ≠ 0) :
      (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_lcm an bn]
    rfl
  unfold armLcm
  rw [val (Nat.lcm_pos (inertPart_pos _) (inertPart_pos _)).ne'
      (Nat.lcm_pos (inertPart_pos _) (inertPart_pos _)).ne',
    val (inertPart_pos _).ne' (inertPart_pos _).ne',
    val (inertPart_pos _).ne' (inertPart_pos _).ne']
  simp only [inertPart_depth]
  split_ifs with h
  · simp only [rowArm,colArm,gcd_depth (hg.2.1 _ _).ne' (hg.2.1 _ _).ne',rowDepth,colDepth]
  · rfl

def stepProduct (g : Grid ℤ) (j l : Fin 3) : ℤ := gridStepContent g 0 j * gridStepContent g 1 l
def numeratorProduct (g : Grid ℤ) (j l : Fin 3) : ℤ := gridWeight g 0 j * gridWeight g 1 l

private theorem stepProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3}
    (hj : j < 2) (hl : l < 2) : 0 < stepProduct g j l :=
  mul_pos (contents_pos hg (by decide) hj) (contents_pos hg (by decide) hl)

/-- The product of the two actual step contents contains the square of the inert arm lcm. -/
theorem armLcm_sq_dvd {g : Grid ℤ} (hg : g ∈ candidates) :
    (armLcm g)^2 ∣ (stepProduct g 0 1 * stepProduct g 1 0).natAbs := by
  have hD := (stepProduct_pos hg.1 (j:=0) (l:=1) (by decide) (by decide)).ne'
  have hC := (stepProduct_pos hg.1 (j:=1) (l:=0) (by decide) (by decide)).ne'
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (armLcm_pos g).ne')
    (Int.natAbs_ne_zero.mpr (mul_ne_zero hD hC))).mp
  intro p
  by_cases pr : p.Prime
  · let : Fact p.Prime := ⟨pr⟩
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,armLcm_depth hg.1 p]
    split_ifs with hp
    · rw [Nat.factorization_def _ pr]
      change _ ≤ padicValInt p (stepProduct g 0 1 * stepProduct g 1 0)
      rw [padicValInt.mul hD hC]
      have dep (j l : Fin 3) (hj : j<2) (hl : l<2) :
          padicValInt p (stepProduct g j l) =
            padicValInt p (gridStepContent g 0 j) + padicValInt p (gridStepContent g 1 l) := by
        unfold stepProduct
        exact padicValInt.mul (contents_pos hg.1 (by decide) hj).ne'
          (contents_pos hg.1 (by decide) hl).ne'
      rw [dep 0 1 (by decide) (by decide),dep 1 0 (by decide) (by decide)]
      have r := matching_range (rowDepth p g 0) (rowDepth p g 1) (colDepth p g 0) (colDepth p g 1)
      change 2*(_ - _) ≤ distance _ _ + distance _ _ + distance _ _ + distance _ _ at r
      rw [capped_min_zero (p:=p) hg, Nat.sub_zero] at r
      have h00 := rectangle_credit hg.1 (i:=0) (j:=0) (by decide) (by decide) hp
      have h11 := rectangle_credit hg.1 (i:=1) (j:=1) (by decide) (by decide) hp
      have h01 := rectangle_credit hg.1 (i:=0) (j:=1) (by decide) (by decide) hp
      have h10 := rectangle_credit hg.1 (i:=1) (j:=0) (by decide) (by decide) hp
      omega
    · simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

private theorem raw_cap {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3}
    (hi : i < 2) (hj : j < 2) : gridWeight g i j * gridStepContent g i j < (g 2 2)^2 := by
  have b : g i 2-g i j < g 2 2 := by linarith only [hg.2.1 i j,hg.2.2.2.1 2 hi]
  have c : g 2 j-g i j < g 2 2 := by linarith only [hg.2.1 i j,hg.2.2.1 2 hj]
  have an := sub_pos.mpr (hg.2.2.2.1 j hi)
  calc
    _ = (g i 2-g i j)*(g 2 j-g i j) := by
      unfold gridWeight weight gridStepContent
      calc
        _ = (stepGcd (g i 2-g i j) (g 2 2-g 2 j)*numerator (g i 2-g i j) (g 2 2-g 2 j))*
            (stepGcd (g 2 j-g i j) (g 2 2-g i 2)*numerator (g 2 j-g i j) (g 2 2-g i 2)) := by ring
        _ = _ := by rw [←scale,←scale]
    _ < (g 2 2)^2 := by
      rw [pow_two]
      exact (mul_lt_mul_of_pos_right b an).trans (mul_lt_mul_of_pos_left c (hg.2.1 2 2))

private theorem matching_cap {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3}
    (hj : j < 2) (hl : l < 2) : numeratorProduct g j l * stepProduct g j l < (g 2 2)^4 := by
  have hlpos := mul_pos (weight_pos hg (i:=1) (by decide) hl) (contents_pos hg (i:=1) (by decide) hl)
  have a := raw_cap hg (i:=0) (by decide) hj
  have b := raw_cap hg (i:=1) (by decide) hl
  unfold numeratorProduct stepProduct
  calc
    _ = (gridWeight g 0 j * gridStepContent g 0 j)*(gridWeight g 1 l * gridStepContent g 1 l) := by ring
    _ < ((g 2 2)^2)*((g 2 2)^2) := (mul_lt_mul_of_pos_right a hlpos).trans
      (mul_lt_mul_of_pos_left b (sq_pos_of_pos (hg.2.1 2 2)))
    _ = _ := by ring

/-- The inert saving for the smaller of the two four-numerator products on a full primitive grid. -/
theorem best_pair_upper {g : Grid ℤ} (hg : g ∈ candidates) :
    (armLcm g : ℤ) * min (numeratorProduct g 0 1) (numeratorProduct g 1 0) < (g 2 2)^4 := by
  have ad := stepProduct_pos hg.1 (j:=0) (l:=1) (by decide) (by decide)
  have ac := stepProduct_pos hg.1 (j:=1) (l:=0) (by decide) (by decide)
  have ua : 0 < numeratorProduct g 0 1 :=
    mul_pos (weight_pos hg.1 (by decide) (by decide)) (weight_pos hg.1 (by decide) (by decide))
  have ub : 0 < numeratorProduct g 1 0 :=
    mul_pos (weight_pos hg.1 (by decide) (by decide)) (weight_pos hg.1 (by decide) (by decide))
  have div := armLcm_sq_dvd hg
  have prod := mul_pos ad ac
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr prod.ne') div
  have lei : (armLcm g : ℤ)^2 ≤ stepProduct g 0 1*stepProduct g 1 0 := by
    rw [← Int.natAbs_of_nonneg prod.le]
    exact_mod_cast le
  have da := matching_cap hg.1 (j:=0) (l:=1) (by decide) (by decide)
  have db := matching_cap hg.1 (j:=1) (l:=0) (by decide) (by decide)
  have bound := adaptive_bound (U:=(numeratorProduct g 0 1:ℝ)) (V:=(numeratorProduct g 1 0:ℝ))
    (A:=(stepProduct g 0 1:ℝ)) (B:=(stepProduct g 1 0:ℝ)) (L:=(armLcm g:ℝ)) (Z:=(g 2 2:ℝ))
    (by exact_mod_cast ua) (by exact_mod_cast ub) (by exact_mod_cast ad) (by exact_mod_cast ac)
    (by exact_mod_cast da) (by exact_mod_cast db) (by exact_mod_cast lei)
  exact_mod_cast bound

#print axioms rectangle_credit
#print axioms armLcm_sq_dvd
#print axioms best_pair_upper

end OMA.SemiMagicCubes.WholeSquareIncrementPacking
