import WholeSquareCoupledSecants
import WholeSquareBlackboard

/-! Independent third powers in the mixed minor, with a pair-content loss. -/
namespace OMA.SemiMagicCubes.WholeSquareUnequalAxisMinor

open ResearchClaims PrimitiveRoots WholeSquareRootStepProduct
open WholeSquareMixedDistortion WholeSquareCoupledSecants WholeSquareSecantArea

private theorem root_gap_linear {p k : ℕ} (hp : p.Prime) {a b u v : ℤ}
    (eq : (a+(p:ℤ)^k*u)^3-a^3=(b+(p:ℤ)^k*v)^3-b^3) :
    (p:ℤ)^k ∣ a^2*u-b^2*v := by
  let w := (p:ℤ)^k
  have pp : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : w ≠ 0 := pow_ne_zero _ pp
  change (a+w*u)^3-a^3=(b+w*v)^3-b^3 at eq
  have e : 3*(a^2*u-b^2*v)=w*(3*(b*v^2-a*u^2)+w*(v^3-u^3)) := by
    apply mul_left_cancel₀ hw
    linear_combination eq
  change w ∣ _
  by_cases hk : k=0
  · simp [w,hk]
  by_cases h3 : p=3
  · have d : (3:ℤ)∣w := by simpa only [w,h3,Nat.cast_ofNat] using dvd_pow_self (3:ℤ) hk
    obtain ⟨c,hc⟩ := d
    refine ⟨b*v^2-a*u^2+c*(v^3-u^3),?_⟩
    have e' : 3*(a^2*u-b^2*v)=3*(w*(b*v^2-a*u^2+c*(v^3-u^3))) := by
      rw [e]
      linear_combination w*(v^3-u^3)*hc
    exact mul_left_cancel₀ (by decide : (3:ℤ)≠0) e'
  · have unit : ¬ (p:ℤ)∣3 := by
      intro h
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast h))
    have cop := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr unit
    apply cop.pow_left.dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_right _ _

private theorem unit_pair {p k : ℕ} (hp : p.Prime) {a b u v x y : ℤ}
    (unit : ¬ (p:ℤ)∣a)
    (eq₁ : (a+(p:ℤ)^k*u)^3-a^3=(b+(p:ℤ)^k*x)^3-b^3)
    (eq₂ : (a+(p:ℤ)^k*v)^3-a^3=(b+(p:ℤ)^k*y)^3-b^3) :
    (p:ℤ)^k ∣ u*y-v*x := by
  have S := dvd_sub ((root_gap_linear hp eq₁).mul_right y) ((root_gap_linear hp eq₂).mul_right x)
  have e : (a^2*u-b^2*x)*y-(a^2*v-b^2*y)*x=a^2*(u*y-v*x) := by ring
  rw [e] at S
  have cop : IsCoprime ((p:ℤ)^k) (a^2) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr unit).pow_left.pow_right
  exact cop.dvd_of_dvd_mul_left S

/-- The extra exponent in a row pair is at least the step depth minus
its common root depth, truncated at zero. -/
theorem pair_power {p r s : ℕ} (hp : p.Prime) (sr : s≤r) {a b u v x y : ℤ}
    (da : (p:ℤ)^s∣a) (db : (p:ℤ)^s∣b)
    (unit : ¬ (p:ℤ)^(s+1)∣a ∨ ¬ (p:ℤ)^(s+1)∣b)
    (eq₁ : (a+(p:ℤ)^r*u)^3-a^3=(b+(p:ℤ)^r*x)^3-b^3)
    (eq₂ : (a+(p:ℤ)^r*v)^3-a^3=(b+(p:ℤ)^r*y)^3-b^3) :
    (p:ℤ)^(r-s) ∣ u*y-v*x := by
  obtain ⟨a₀,ha⟩ := da
  obtain ⟨b₀,hb⟩ := db
  have split : (p:ℤ)^r=(p:ℤ)^s*(p:ℤ)^(r-s) := by rw [←pow_add,Nat.add_sub_of_le sr]
  have pn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have red {u x : ℤ} (e : (a+(p:ℤ)^r*u)^3-a^3=(b+(p:ℤ)^r*x)^3-b^3) :
      (a₀+(p:ℤ)^(r-s)*u)^3-a₀^3=(b₀+(p:ℤ)^(r-s)*x)^3-b₀^3 := by
    rw [ha,hb,split] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero s pn))
    linear_combination e
  rcases unit with ua|ub
  · exact unit_pair hp (fun d => ua (by rw [ha,pow_succ]; exact mul_dvd_mul_left _ d))
      (red eq₁) (red eq₂)
  · have h := unit_pair hp (fun d => ub (by rw [hb,pow_succ]; exact mul_dvd_mul_left _ d))
      (red eq₁).symm (red eq₂).symm
    rwa [show x*v-y*u=-(u*y-v*x) by ring,dvd_neg] at h

private theorem depth_le {p : ℕ} [Fact p.Prime] {a : ℤ} (an : a ≠ 0) {n : ℕ}
    (d : (p:ℤ)^n∣a) : n≤padicValInt p a :=
  ((padicValInt_dvd_iff _ _).mp d).resolve_left an

private theorem depth_dvd {p : ℕ} {a : ℤ} {n : ℕ} (le : n≤padicValInt p a) : (p:ℤ)^n∣a :=
  (pow_dvd_pow _ le).trans (padicValInt_dvd _)

/-- At a prime carrying a horizontal scale this product can contain a loss
only from the pair of nonunit rows. -/
def rowLoss (g : Grid ℤ) :=
  (Int.gcd (g 0 0) (g 1 0):ℤ)*(Int.gcd (g 0 0) (g 2 0):ℤ)*(Int.gcd (g 1 0) (g 2 0):ℤ)

def retained (g : Grid ℤ) (R : ℤ) := R / (Int.gcd R (rowLoss g):ℤ)

private theorem retained_factor (g : Grid ℤ) (R : ℤ) :
    retained g R*(Int.gcd R (rowLoss g):ℤ)=R := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem retained_pos (g : Grid ℤ) {R : ℤ} (rp : 0<R) : 0<retained g R :=
  pos_of_mul_pos_left ((retained_factor g R).symm ▸ rp) (by positivity)

/-- This valuation estimate uses only the horizontal step divisibility and
the common horizontal cube offsets. In particular it works at 2 and 3. -/
theorem axis_valuation {p : ℕ} [pp : Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : ℕ} (row : RowSteps g ((p:ℤ)^r)) :
    2*r+(r-padicValInt p (rowLoss g)) ≤ padicValInt p (mixedDet g) := by
  let P := (p:ℤ)^r
  let n := r-padicValInt p (rowLoss g)
  choose u hu using fun i => row i 0 1
  choose v hv using fun i => row i 0 2
  have expand₁ (i : Fin 3) : g i 1=g i 0+P*u i := by linarith only [hu i]
  have expand₂ (i : Fin 3) : g i 2=g i 0+P*v i := by linarith only [hv i]
  have lpos : 0<rowLoss g := by
    have gp (i j : Fin 3) : 0<(Int.gcd (g i 0) (g j 0):ℤ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_left (g j 0) (hg.2.1 i 0).ne'
    exact mul_pos (mul_pos (gp 0 1) (gp 0 2)) (gp 1 2)
  have pair {i j : Fin 3} (d : (Int.gcd (g i 0) (g j 0):ℤ)∣rowLoss g) :
      (p:ℤ)^(2*r+n)∣rowArea g i j := by
    let m := min (padicValInt p (g i 0)) (padicValInt p (g j 0))
    let s := min r m
    have mr : s≤r := min_le_left _ _
    have sm : s ≤ m := min_le_right _ _
    have sc : s≤padicValInt p (rowLoss g) := depth_le lpos.ne'
      ((Int.dvd_coe_gcd (depth_dvd (sm.trans (min_le_left _ _)))
        (depth_dvd (sm.trans (min_le_right _ _)))).trans d)
    have loss : (p:ℤ)^n∣u i*v j-v i*u j := by
      by_cases rs : s=r
      · have : n=0 := by omega
        simp [this]
      have arm : m ≤ r := by
        by_contra! h
        exact rs (min_eq_left h.le)
      have sm' : s=m := min_eq_right arm
      have nz : ¬ (p:ℤ)^(s+1)∣g i 0 ∨ ¬ (p:ℤ)^(s+1)∣g j 0 := by
        rcases le_total (padicValInt p (g i 0)) (padicValInt p (g j 0)) with h|h
        · left
          intro d
          have e := depth_le (hg.2.1 i 0).ne' d
          rw [sm',show m=padicValInt p (g i 0) from min_eq_left h] at e
          omega
        · right
          intro d
          have e := depth_le (hg.2.1 j 0).ne' d
          rw [sm',show m=padicValInt p (g j 0) from min_eq_right h] at e
          omega
      have eq₁ := AxialSearch.rectangle hg i j 1 0
      have eq₂ := AxialSearch.rectangle hg i j 2 0
      rw [expand₁ i,expand₁ j] at eq₁
      rw [expand₂ i,expand₂ j] at eq₂
      exact (pow_dvd_pow _ (show n≤r-s by omega)).trans
        (pair_power pp.out mr (depth_dvd (sm.trans (min_le_left _ _)))
          (depth_dvd (sm.trans (min_le_right _ _))) nz
          (by linarith only [eq₁]) (by linarith only [eq₂]))
    have area : rowArea g i j=P^2*(u i*v j-v i*u j) := by
      unfold rowArea WholeSquareSecantArea.area
      rw [expand₁ i,expand₁ j,expand₂ i,expand₂ j]
      ring
    rw [area,show P^2=(p:ℤ)^(2*r) by dsimp only [P]; rw [←pow_mul,Nat.mul_comm],pow_add]
    exact mul_dvd_mul_left _ loss
  have d₀ := pair (i:=0) (j:=1) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have d₁ := pair (i:=1) (j:=2) (dvd_mul_left _ _)
  have d₂ := pair (i:=0) (j:=2) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have eq : mixedDet g=rowArea g 0 1+rowArea g 1 2-rowArea g 0 2 := by
    linarith only [row_area_sum g]
  rw [eq]
  exact depth_le (by rw [← eq]; exact (mixed_det_positive hg).ne') (dvd_sub (dvd_add d₀ d₁) d₂)

private theorem gcd_depth {p : ℕ} [Fact p.Prime] {a b : ℤ} (an : a ≠ 0) (bn : b ≠ 0) :
    padicValInt p (Int.gcd a b : ℤ)=min (padicValInt p a) (padicValInt p b) := by
  have gn : (Int.gcd a b : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_pos_of_ne_zero_left b an).ne'
  have g : (p:ℤ)^padicValInt p (Int.gcd a b : ℤ)∣(Int.gcd a b : ℤ) := padicValInt_dvd _
  exact le_antisymm (le_min (depth_le an (g.trans (Int.gcd_dvd_left _ _)))
    (depth_le bn (g.trans (Int.gcd_dvd_right _ _))))
    (depth_le gn (Int.dvd_coe_gcd (depth_dvd (min_le_left _ _)) (depth_dvd (min_le_right _ _))))

theorem axis_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {R : ℤ} (rp : 0<R) (row : RowSteps g R) :
    R^2*retained g R ∣ mixedDet g := by
  have dhp := retained_pos g rp
  have kpos := mixed_det_positive hg
  have lhs := mul_pos (pow_pos rp 2) dhp
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr lhs.ne') (Int.natAbs_ne_zero.mpr kpos.ne')).mp
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    change padicValInt p (R^2*retained g R)≤padicValInt p (mixedDet g)
    let r := padicValInt p R
    have cost : padicValInt p (retained g R)=r-padicValInt p (rowLoss g) := by
      have dp : 0 < (Int.gcd R (rowLoss g):ℤ) := by
        exact_mod_cast Int.gcd_pos_of_ne_zero_left (rowLoss g) rp.ne'
      have gp (i j : Fin 3) : 0<(Int.gcd (g i 0) (g j 0):ℤ) := by
        exact_mod_cast Int.gcd_pos_of_ne_zero_left (g j 0) (hg.2.1 i 0).ne'
      have lpos : 0<rowLoss g := mul_pos (mul_pos (gp 0 1) (gp 0 2)) (gp 1 2)
      have h := congrArg (padicValInt p) (retained_factor g R)
      rw [padicValInt.mul dhp.ne' dp.ne',gcd_depth rp.ne' lpos.ne'] at h
      change padicValInt p (retained g R)+min r (padicValInt p (rowLoss g))=r at h
      omega
    rw [padicValInt.mul (pow_ne_zero _ rp.ne') dhp.ne',WholeSquareBlackboard.padicValInt_pow rp.ne',cost]
    exact axis_valuation hg (fun i j k => (padicValInt_dvd R).trans (row i j k))
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp,le_refl]

/-- For coprime step scales the two retained third factors multiply. -/
theorem coprime_axes_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {R S : ℤ} (rp : 0<R) (sp : 0<S)
    (cop : IsCoprime R S) (row : RowSteps g R) (col : ColSteps g S) :
    (R*S)^2*(retained g R*retained (fun i j => g j i) S)∣mixedDet g := by
  let f : Grid ℤ := fun i j => g j i
  have rd : retained g R∣R := ⟨_,(retained_factor g R).symm⟩
  have sd : retained f S∣S := ⟨_,(retained_factor f S).symm⟩
  have rc : R^2*retained g R∣R^3 := by
    rw [show R^3=R^2*R by ring]
    exact mul_dvd_mul_left _ rd
  have sc : S^2*retained f S∣S^3 := by
    rw [show S^3=S^2*S by ring]
    exact mul_dvd_mul_left _ sd
  have h := axis_dvd (AxialSearch.transpose_grid hg) sp col
  rw [mixedDet_transpose] at h
  have cop' : IsCoprime (R^2*retained g R) (S^2*retained f S) := by
    obtain ⟨a,b,h⟩ := (cop.pow_left (m:=3)).pow_right (n:=3)
    obtain ⟨c,hc⟩ := rc
    obtain ⟨d,hd⟩ := sc
    refine ⟨a*c,b*d,?_⟩
    rw [hc,hd] at h
    linear_combination h
  have dv := cop'.mul_dvd (axis_dvd hg rp row) h
  have e : (R*S)^2*(retained g R*retained f S) =
      (R^2*retained g R)*(S^2*retained f S) := by ring
  change (R*S)^2*(retained g R*retained f S)∣mixedDet g
  rw [e]
  exact dv

#print axioms pair_power
#print axioms axis_valuation
#print axioms axis_dvd
#print axioms coprime_axes_dvd

end OMA.SemiMagicCubes.WholeSquareUnequalAxisMinor
