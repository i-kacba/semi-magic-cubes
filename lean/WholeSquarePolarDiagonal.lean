import WholeSquarePolarNumeratorScale
import WholeSquareAdaptiveLineRadical
import WholeSquareCyclicContent

/-! A diagonal residual detects a change of valuation on its row.
Two marked parallel polars then remove the common strip valuation. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarDiagonal

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale WholeSquarePolarHeight
open WholeSquarePolarNumerators WholeSquareAdaptiveLineRadical WholeSquareCyclicContent

abbrev I := Fin 3

def rowPolar (g : Grid ℤ) (i : I) : ℤ :=
  polarContent (rowRoot g i 0) (rowRoot g i 1) (rowRoot g i 2)

private theorem row_value {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g i j = (rowScale g i : ℤ)*(rowRoot g i j : ℤ) :=
  (rowLine hg i).eq j

private theorem scale_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    0 < rowScale g i := by
  have h : (0:ℤ)<(rowScale g i : ℤ) := (rowLine hg i).pos
  exact_mod_cast h

private theorem root_unit_some {g : Grid ℤ} (hg : SortedRootGrid g) (i : I)
    {p : ℕ} (hp : p.Prime) : ∃ l : I, ¬ p∣rowRoot g i l := by
  by_contra! h
  have d (j : I) : rowScale g i*p ∣ (g i j).natAbs := by
    rw [row_value hg i j,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact mul_dvd_mul dvd_rfl (h j)
  have e : rowScale g i*p ∣ rowScale g i :=
    Nat.dvd_gcd (d 0) (Nat.dvd_gcd (d 1) (d 2))
  have b := Nat.le_of_dvd (scale_pos hg i) e
  have q := Nat.mul_lt_mul_of_pos_left hp.one_lt (scale_pos hg i)
  rw [mul_one] at q
  exact q.not_ge b

private theorem polar_dvd_pair (g : Grid ℤ) (i j l : I) :
    rowPolar g i ∣ (rowRoot g i j : ℤ)^3-(rowRoot g i l : ℤ)^3 := by
  obtain ⟨h,k⟩ := content_dvd_gaps (rowRoot g i 0 : ℤ) (rowRoot g i 1 : ℤ) (rowRoot g i 2 : ℤ)
  have h0 (a : I) : rowPolar g i ∣ (rowRoot g i a : ℤ)^3-(rowRoot g i 0 : ℤ)^3 := by
    fin_cases a
    · simp
    · exact h
    · exact k
  rw [show (rowRoot g i j : ℤ)^3-(rowRoot g i l : ℤ)^3 =
    ((rowRoot g i j : ℤ)^3-(rowRoot g i 0 : ℤ)^3)-
      ((rowRoot g i l : ℤ)^3-(rowRoot g i 0 : ℤ)^3) by ring]
  exact dvd_sub (h0 j) (h0 l)

/-- If a prime enters the diagonal residual of row j, the increase of
the valuation of the raw scale bounds its depth in every row polar. -/
theorem depth_at_diagonal {g : Grid ℤ} (hg : SortedRootGrid g) {p n : ℕ}
    (hp : p.Prime) (i j : I) (atDiag : p ∣ crossGcd g j j)
    (marked : (p:ℤ)^n ∣ rowPolar g i) :
    n+3*(rowScale g i).factorization p ≤ 3*(rowScale g j).factorization p := by
  obtain ⟨l,lu⟩ := root_unit_some hg j hp
  have jd : p∣rowRoot g j j := atDiag.trans (Nat.gcd_dvd_left ..)
  let E : ℤ := (rowRoot g j j : ℤ)^3-(rowRoot g j l : ℤ)^3
  have notE : ¬ (p:ℤ) ∣ E := by
    intro ep
    have d : (p:ℤ) ∣ (rowRoot g j j : ℤ)^3 := dvd_pow (by exact_mod_cast jd) (by decide)
    have q : (p:ℤ) ∣ (rowRoot g j l : ℤ)^3 := by
      rw [show (rowRoot g j l:ℤ)^3=(rowRoot g j j:ℤ)^3-E by dsimp [E]; ring]
      exact dvd_sub d ep
    exact lu (by exact_mod_cast (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow q)
  have en : E.natAbs≠0 := by
    intro e
    exact notE (Int.natAbs_eq_zero.mp e ▸ dvd_zero _)
  have eQ : (rowScale g i : ℤ)^3*((rowRoot g i j : ℤ)^3-(rowRoot g i l : ℤ)^3) =
      (rowScale g j : ℤ)^3*E := by
    have r := AxialSearch.rectangle hg i j j l
    rw [row_value hg i j,row_value hg i l,row_value hg j j,row_value hg j l] at r
    dsimp [E]
    linear_combination r
  have t : (rowScale g i : ℤ)^3*(p:ℤ)^n ∣ (rowScale g j : ℤ)^3*E := by
    rw [←eQ]
    exact mul_dvd_mul dvd_rfl (marked.trans (polar_dvd_pair g i j l))
  have u : (rowScale g i)^3*p^n ∣ (rowScale g j)^3*E.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr t
  have si := (scale_pos hg i).ne'
  have sj := (scale_pos hg j).ne'
  have v := ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (pow_ne_zero _ si) (pow_ne_zero _ hp.ne_zero))
    (mul_ne_zero (pow_ne_zero _ sj) en)).mpr u) p
  have pe : ¬ p∣E.natAbs := fun d => notE (Int.ofNat_dvd_left.mpr d)
  simp only [Nat.factorization_mul (pow_ne_zero _ si) (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ sj) en,Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd pe,add_zero] at v
  have hself : p.factorization p=1 := hp.factorization_self
  rw [hself,mul_one] at v
  omega

/-- The product of the two strip factors through a row. Its occurrence in
the full width decomposition is supplied separately. -/
def stripFactor (g : Grid ℤ) (j : I) : ℕ :=
  (Finset.univ.erase j).prod (strip g)

private theorem strip_dvd_scale {g : Grid ℤ} (j i : I) (ij : i≠j) :
    strip g j ∣ rowScale g i := by
  have d (l : I) : strip g j ∣ (g i l).natAbs :=
    Int.ofNat_dvd_left.mp ((strip_iff g j _).mp dvd_rfl i l ij)
  exact Nat.dvd_gcd (d 0) (Nat.dvd_gcd (d 1) (d 2))

private theorem strip_lcm {g : Grid ℤ} (prim : Primitive g) {i h : I} (ne : i≠h) (j : I) :
    stripFactor g j ∣ (rowScale g i).lcm (rowScale g h) := by
  unfold stripFactor
  apply Finset.prod_dvd_of_isRelPrime
  · intro a _ b _ hab
    exact Nat.coprime_iff_isRelPrime.mp (same_axis_coprime prim hab)
  · intro a _
    by_cases ia : i=a
    · exact (strip_dvd_scale a h (fun e => ne (ia.trans e.symm))).trans (Nat.dvd_lcm_right ..)
    · exact (strip_dvd_scale a i ia).trans (Nat.dvd_lcm_left ..)

/-- If a diagonal residual carries p, the p-depth common to two distinct
parallel polars divides the cube of the extra width of that very row. -/
theorem parallel_depth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p n W : ℕ} (hp : p.Prime) {i h j : I} (ne : i≠h)
    (w : rowScale g j=stripFactor g j*W)
    (atDiag : p∣crossGcd g j j)
    (di : (p:ℤ)^n ∣ rowPolar g i) (dh : (p:ℤ)^n ∣ rowPolar g h) :
    p^n ∣ W^3 := by
  have a := depth_at_diagonal hg hp i j atDiag di
  have b := depth_at_diagonal hg hp h j atDiag dh
  have spos : 0 < stripFactor g j := by
    unfold stripFactor
    exact Finset.prod_pos fun i _ => strip_pos hg.2.1 i
  have wpos : 0 < W := pos_of_mul_pos_right (w ▸ scale_pos hg j) spos.le
  have pos := Nat.lcm_pos (scale_pos hg i) (scale_pos hg h)
  have c := ((Nat.factorization_le_iff_dvd spos.ne' pos.ne').mpr (strip_lcm prim ne j)) p
  rw [Nat.factorization_lcm (scale_pos hg i).ne' (scale_pos hg h).ne',Finsupp.sup_apply] at c
  change (stripFactor g j).factorization p ≤ max _ _ at c
  rw [w,Nat.factorization_mul spos.ne' wpos.ne',Finsupp.add_apply] at a b
  apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ wpos.ne')).mpr
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have mm := le_max_iff.mp c
  omega

private theorem strip_single {g : Grid ℤ} (prim : Primitive g) (i j : I) :
    stripFactor g j ∣ (rowScale g i).lcm (strip g i) := by
  unfold stripFactor
  apply Finset.prod_dvd_of_isRelPrime
  · intro a _ b _ hab
    exact Nat.coprime_iff_isRelPrime.mp (same_axis_coprime prim hab)
  · intro a _
    by_cases ia : i=a
    · subst a
      exact Nat.dvd_lcm_right ..
    · exact (strip_dvd_scale a i ia).trans (Nat.dvd_lcm_left ..)

/-- The only strip exception for one marked row is the strip which
omits that row. -/
theorem one_row_depth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p n W : ℕ} (hp : p.Prime) (i j : I)
    (w : rowScale g j=stripFactor g j*W)
    (atDiag : p∣crossGcd g j j)
    (di : (p:ℤ)^n ∣ rowPolar g i) :
    p^n ∣ W^3 ∨ p ∣ strip g i := by
  by_cases q : p∣strip g i
  · exact Or.inr q
  · left
    have a := depth_at_diagonal hg hp i j atDiag di
    have spos : 0 < stripFactor g j := by
      unfold stripFactor
      exact Finset.prod_pos fun i _ => strip_pos hg.2.1 i
    have wpos : 0 < W := pos_of_mul_pos_right (w ▸ scale_pos hg j) spos.le
    have sip := (scale_pos hg i).ne'
    have gp := (strip_pos hg.2.1 i).ne'
    have pos := Nat.lcm_pos (scale_pos hg i) (strip_pos hg.2.1 i)
    have c := ((Nat.factorization_le_iff_dvd spos.ne' pos.ne').mpr (strip_single prim i j)) p
    rw [Nat.factorization_lcm sip gp,Finsupp.sup_apply,Nat.factorization_eq_zero_of_not_dvd q] at c
    change (stripFactor g j).factorization p ≤ max _ 0 at c
    rw [max_eq_left (Nat.zero_le _)] at c
    rw [w,Nat.factorization_mul spos.ne' wpos.ne',Finsupp.add_apply] at a
    apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ wpos.ne')).mpr
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega

/-- A polar prime cannot occur in the diagonal residual of its own row. -/
theorem diagonal_outside_marked {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (hp : p.Prime) {i j : I} (atDiag : p∣crossGcd g j j)
    (di : (p:ℤ)∣rowPolar g i) : j≠i := by
  intro e
  subst j
  have t := depth_at_diagonal hg hp i i atDiag (n:=1) (by simpa using di)
  omega

def diagResidual (g : Grid ℤ) := ∏ j : I, crossGcd g j j

open WholeSquarePolarNumeratorScale (trim trim_dvd trim_pos trim_depth)

/-- Remove the part prime to the indicated diagonal residual product. -/
noncomputable def detected (D C : ℕ) := D / trim D C

theorem detected_depth {D C p : ℕ} (dn : D≠0) :
    (detected D C).factorization p = if p∣C then D.factorization p else 0 := by
  unfold detected
  rw [Nat.factorization_div (trim_dvd dn), Finsupp.tsub_apply, trim_depth]
  by_cases h : p∣C <;> simp [h]

/-- Every common parallel polar power seen by a diagonal residual
is paid for by the cube of the supplied width product. -/
theorem detected_dvd_width_cube {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {D P : ℕ} (dn : D≠0) (pp : 0<P) {i h : I} (ne : i≠h)
    (d₀ : (D:ℤ)∣rowPolar g i) (d₁ : (D:ℤ)∣rowPolar g h)
    (W : I → ℕ) (wid : ∀ j, rowScale g j=stripFactor g j*W j)
    (pay : ∀ j, j≠i → j≠h → W j∣P) :
    detected D (diagResidual g) ∣ P^3 := by
  have pos : 0 < detected D (diagResidual g) := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero dn) (trim_dvd dn)) (trim_pos ..)
  apply (Nat.factorization_le_iff_dvd pos.ne' (pow_ne_zero _ pp.ne')).mp
  intro p
  rw [detected_depth dn]
  by_cases pd : p∣diagResidual g
  · rw [if_pos pd]
    by_cases hp : p.Prime
    · by_cases d : p∣D
      · have some : ∃ j : I, p∣crossGcd g j j := by
          rw [diagResidual,Fin.prod_univ_three] at pd
          rcases hp.dvd_mul.mp pd with ha|hb
          · rcases hp.dvd_mul.mp ha with hx|hy
            · exact ⟨0,hx⟩
            · exact ⟨1,hy⟩
          · exact ⟨2,hb⟩
        obtain ⟨j,hj⟩ := some
        have dd : (p:ℤ)∣(D:ℤ) := by exact_mod_cast d
        have ji := diagonal_outside_marked hg hp hj (dd.trans d₀)
        have jh := diagonal_outside_marked hg hp hj (dd.trans d₁)
        let n := D.factorization p
        have pv : p^n ∣ D := (hp.pow_dvd_iff_le_factorization dn).mpr le_rfl
        have pv' : (p:ℤ)^n ∣ (D:ℤ) := by exact_mod_cast pv
        have v := parallel_depth hg prim hp ne (wid j) hj (pv'.trans d₀) (pv'.trans d₁)
        exact (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ pp.ne')).mp
          (v.trans (pow_dvd_pow_of_dvd (pay j ji jh) 3))
      · rw [Nat.factorization_eq_zero_of_not_dvd d]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · rw [if_neg pd]
    exact Nat.zero_le _

/-- With the two exterior rows marked, the centre is the only
diagonal cell which can detect their common polar support. -/
theorem exterior_detected_dvd_centre_width {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {D : ℕ} (dn : D≠0) (d₀ : (D:ℤ)∣rowPolar g 0) (d₂ : (D:ℤ)∣rowPolar g 2)
    (W : I → ℕ) (wid : ∀ j, rowScale g j=stripFactor g j*W j) :
    detected D (diagResidual g) ∣ (W 1)^3 := by
  have pos : 0 < W 1 := by
    have e := scale_pos hg 1
    rw [wid 1] at e
    exact pos_of_mul_pos_right e (Nat.zero_le _)
  apply detected_dvd_width_cube hg prim dn pos (by decide : (0:I)≠2) d₀ d₂ W wid
  intro j j0 j2
  fin_cases j
  · exact False.elim (j0 rfl)
  · exact dvd_rfl
  · exact False.elim (j2 rfl)

private theorem physical_polar {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    rowPolar g i ∣ polarContent (g i 0) (g i 1) (g i 2) := by
  rw [row_value hg i 0,row_value hg i 1,row_value hg i 2]
  let S : ℤ := rowScale g i
  have e (x y z : ℤ) : WholeSquareReverseRowConjugate.polar (S*x) (S*y) (S*z) =
      S^2*WholeSquareReverseRowConjugate.polar x y z := by
    unfold WholeSquareReverseRowConjugate.polar
    ring
  unfold polarContent
  rw [e,e,e]
  simp only [content,Int.natAbs_mul,Nat.gcd_mul_left,Nat.cast_mul]
  exact dvd_mul_left _ _

/-- Perpendicular common polar support is disjoint from every
diagonal residual and from the entire identity score. -/
theorem perpendicular_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {D k : ℕ} {i j : I}
    (d₀ : (D:ℤ) ∣ rowPolar g i) (d₁ : (D:ℤ) ∣ rowPolar (WholeSquareCyclicContent.flip g) j)
    (identity : ∃ G : ℤ, g 0 0*g 1 1*g 2 2=G^2*(k:ℤ)) :
    D.Coprime (diagResidual g) ∧ D.Coprime k := by
  have ht := AxialSearch.transpose_grid hg
  have p := crossed_content_gaps hg prim (d₀.trans (physical_polar hg i))
    (d₁.trans (physical_polar ht j))
  have co (i j : I) : D.Coprime (g i j).natAbs := by
    have e : IsCoprime (D:ℤ) (g i j) := by simpa [Int.gcd_self,Int.natAbs_natCast] using p.2 i j
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp e
  constructor
  · apply Nat.coprime_prod_right_iff.mpr
    intro i _
    have h : crossGcd g i i ∣ (g i i).natAbs := by
      rw [cell_factors hg prim i i]
      exact dvd_mul_left _ _
    exact (co i i).coprime_dvd_right h
  · obtain ⟨G,eq⟩ := identity
    have u := ((co 0 0).mul_right (co 1 1)).mul_right (co 2 2)
    have x := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at x
    rw [x] at u
    exact u.coprime_dvd_right (dvd_mul_left _ _)

/-- The diagonal congruence after removing common strip content. The
positive combination retains the individual strip factors. -/
theorem weighted_diagonal_gap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {D : ℕ} {r c i j : I} (ij : i<j)
    (d₀ : (D:ℤ) ∣ rowPolar g r) (d₁ : (D:ℤ) ∣ rowPolar (WholeSquareCyclicContent.flip g) c)
    {s b : I → ℤ} (sp : ∀ i, 0<s i)
    (profile : ∀ i, g i i*s i=(WholeSquareCanonicalFibres.content g:ℤ)*b i) :
    0 < (b j*s i)^3-(b i*s j)^3 ∧
      (D:ℤ) ∣ (b j*s i)^3-(b i*s j)^3 := by
  let G : ℤ := WholeSquareCanonicalFibres.content g
  let X := (b j*s i)^3-(b i*s j)^3
  have ht := AxialSearch.transpose_grid hg
  have all := crossed_content_gaps hg prim (d₀.trans (physical_polar hg r))
    (d₁.trans (physical_polar ht c))
  have gap (a b : I) : (D:ℤ) ∣ (g a b)^3-(g 0 0)^3 := by
    simpa [Int.gcd_self,Int.natAbs_natCast] using all.1 a b
  have co (a b : I) : IsCoprime (D:ℤ) (g a b) := by
    simpa [Int.gcd_self,Int.natAbs_natCast] using all.2 a b
  have gd : G ∣ g 0 0*g 1 1 := (content_iff g G).mp dvd_rfl 0 0 1 1 (by decide) (by decide)
  have unit : IsCoprime (D:ℤ) G := ((co 0 0).mul_right (co 1 1)).of_isCoprime_of_dvd_right gd
  have e : G^3*X=(s i*s j)^3*((g j j)^3-(g i i)^3) := by
    dsimp [X]
    calc
      _ = ((G*b j)*s i)^3-((G*b i)*s j)^3 := by ring
      _ = _ := by rw [←profile j,←profile i]; ring
  have gp : 0<G := (WholeSquareCanonicalFibres.computed_budget ⟨hg,prim⟩).1
  have order : g i i<g j j := (hg.2.2.1 i ij).trans (hg.2.2.2.1 j ij)
  have strict : (g i i)^3<(g j j)^3 :=
    pow_lt_pow_left₀ order (hg.2.1 i i).le (by decide)
  have dv : (D:ℤ)∣(g j j)^3-(g i i)^3 := by
    rw [show (g j j)^3-(g i i)^3 =
      ((g j j)^3-(g 0 0)^3)-((g i i)^3-(g 0 0)^3) by ring]
    exact dvd_sub (gap j j) (gap i i)
  have co3 : IsCoprime (D:ℤ) (G^3) := unit.pow_right
  exact ⟨pos_of_mul_pos_right (e ▸ mul_pos (pow_pos (mul_pos (sp i) (sp j)) 3)
    (sub_pos.mpr strict)) (pow_nonneg gp.le 3),
    co3.dvd_of_dvd_mul_left (e ▸ dvd_mul_of_dvd_right dv _)⟩

/-- At fixed normalized diagonal (1,1,1), even positive strictly
ordered strip ratios and coprimality leave the weighted congruences
possible for an arbitrary modulus. This uses only diagonal data. -/
theorem diagonal_congruence_control {M : ℤ} (mp : 0<M) :
    ∃ x y z : ℤ, 0<z ∧ z<y ∧ y<x ∧
      IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z ∧
      M∣x^3-y^3 ∧ M∣y^3-z^3 ∧ M∣x^3-z^3 := by
  let x := 1+2*M
  let y := 1+M
  have co : IsCoprime x y := ⟨-1,2,by dsimp [x,y]; ring⟩
  refine ⟨x,y,1,by decide,by dsimp [y]; omega,by dsimp [x,y]; omega,
    co,isCoprime_one_right,isCoprime_one_right,?_,?_,?_⟩
  · exact ⟨7*M^2+9*M+3,by dsimp [x,y]; ring⟩
  · exact ⟨M^2+3*M+3,by dsimp [y]; ring⟩
  · exact ⟨8*M^2+12*M+6,by dsimp [x]; ring⟩

/-- With the strip factors removed, the two corner rectangles must
supply the same bounded diagonal cube at the centre. -/
theorem centre_in_strip_coordinates {g : Grid ℤ} (hg : SortedRootGrid g)
    {r c : I → ℤ} (rp : ∀ i, 0<r i) (cp : ∀ i, 0<c i) (a : Grid ℤ)
    (shape : ∀ i j, g i j=r (i+1)*r (i+2)*c (j+1)*c (j+2)*a i j) :
    (r 1*c 1)^3*(a 0 0)^3+(r 0*c 0)^3*(a 1 1)^3 =
      (r 1*c 0)^3*(a 0 1)^3+(r 0*c 1)^3*(a 1 0)^3 ∧
    (r 2*c 2)^3*(a 1 1)^3+(r 1*c 1)^3*(a 2 2)^3 =
      (r 2*c 1)^3*(a 1 2)^3+(r 1*c 2)^3*(a 2 1)^3 := by
  constructor
  · have h := AxialSearch.rectangle hg 0 1 0 1
    rw [shape 0 0,shape 0 1,shape 1 0,shape 1 1] at h
    simp only [show (0:I)+1=1 by decide,show (0:I)+2=2 by decide,
      show (1:I)+1=2 by decide,show (1:I)+2=0 by decide] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_pos (rp 2) (cp 2)).ne')
    linear_combination h
  · have h := AxialSearch.rectangle hg 1 2 1 2
    rw [shape 1 1,shape 1 2,shape 2 1,shape 2 2] at h
    simp only [show (1:I)+1=2 by decide,show (1:I)+2=0 by decide,
      show (2:I)+1=0 by decide,show (2:I)+2=1 by decide] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_pos (rp 0) (cp 0)).ne')
    linear_combination h

#print axioms depth_at_diagonal
#print axioms parallel_depth
#print axioms one_row_depth
#print axioms diagonal_outside_marked
#print axioms detected_depth
#print axioms detected_dvd_width_cube
#print axioms exterior_detected_dvd_centre_width
#print axioms perpendicular_coprime
#print axioms weighted_diagonal_gap
#print axioms diagonal_congruence_control
#print axioms centre_in_strip_coordinates

end OMA.SemiMagicCubes.WholeSquarePolarDiagonal
