import WholeSquareQuarticCrossedCredit
import WholeSquareNumeratorNormCutoff

/-! The isolated-step correction and the weighted numerator have disjoint support. -/
namespace OMA.SemiMagicCubes.WholeSquareIsolatedStepCredit

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareLineContentHeight (allRootSteps)
open WholeSquareQuarticCrossedCredit (correction correction_depth)
open WholeSquareNumeratorNormMedian
open WholeSquarePhasePartition (gcdThree lcmThree d c l d_cast factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)
open scoped BigOperators

private theorem product_credit {g : Grid ℤ} (hg : SortedRootGrid g) :
    (stepGcds g)^3*(medianQuotient g)^2 ∣ rootSteps g := by
  have local' {f : Grid ℤ} (hf : SortedRootGrid f) (i : Fin 3) :
      (u f i)^3*(c f i/u f i)^2 ∣ ∏ j, d f i j := by
    let a := d f i 0
    let b := d f i 1
    let z := d f i 2
    have u_c : u f i ∣ c f i :=
      (Nat.gcd_dvd_left _ _).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
    have c_l : c f i ∣ l f i := by
      change lcmThree (a.gcd b) (a.gcd z) (b.gcd z) ∣ lcmThree a b z
      unfold lcmThree
      apply Nat.lcm_dvd
      · apply Nat.lcm_dvd
        · exact (Nat.gcd_dvd_left _ _).trans
            ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
        · exact (Nat.gcd_dvd_left _ _).trans
            ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
      · exact (Nat.gcd_dvd_left _ _).trans
          ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
    rw [step_product hf i]
    have m := Nat.div_mul_cancel u_c
    rw [show u f i ^ 3*(c f i/u f i)^2=u f i*c f i*c f i by
      conv_rhs => rw [←m]
      ring]
    exact mul_dvd_mul (dvd_refl _) c_l
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      (∏ i, (u f i:ℤ)^3*((c f i/u f i:ℕ):ℤ)^2) ∣ allRootSteps f := by
    have s : (∏ i, ∏ j, (d f i j:ℤ))=allRootSteps f := by
      simp only [d_cast hf]
      exact Fin.prod_univ_three _
    rw [←s]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    exact_mod_cast local' hf i
  have e := mul_dvd_mul (axis hg) (axis (AxialSearch.transpose_grid hg))
  have f : (stepGcds g)^3*(medianQuotient g)^2 =
      (∏ i, (u g i:ℤ)^3*((c g i/u g i:ℕ):ℤ)^2) *
        (∏ i, (u (SixGaps.transpose g) i:ℤ)^3*
          ((c (SixGaps.transpose g) i/u (SixGaps.transpose g) i:ℕ):ℤ)^2) := by
    simp only [stepGcds,medianQuotient,both,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow]
    ring
  rw [f]
  exact e

private theorem val_dvd {p : ℕ} [pr : Fact p.Prime] {a b : ℤ} (an : a≠0) (bn : b≠0)
    (D : a∣b) : padicValInt p a ≤ padicValInt p b := by
  have h := ((Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr an)
    (Int.natAbs_ne_zero.mpr bn)).mpr (Int.natAbs_dvd_natAbs.mpr D)) p
  simpa only [factorization_natAbs] using h

private theorem step_parts_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < stepGcds g ∧ 0 < medianQuotient g := by
  have j := WholeSquareRamifiedCofactor.steps_pos hg
  have ne : (stepGcds g)^3*(medianQuotient g)^2≠0 := by
    intro e
    exact j.ne' (zero_dvd_iff.mp (e ▸ product_credit hg))
  have un : stepGcds g ≠ 0 := fun h => ne (by simp [h])
  have mn : medianQuotient g ≠ 0 := fun h => ne (by simp [h])
  exact ⟨lt_of_le_of_ne (by unfold stepGcds both; positivity) un.symm,
    lt_of_le_of_ne (by unfold medianQuotient both; positivity) mn.symm⟩

private theorem at_one {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (j : padicValInt p (rootSteps g)=1) :
    padicValInt p (stepGcds g)=0 ∧ padicValInt p (medianQuotient g)=0 := by
  obtain ⟨up,mp⟩ := step_parts_pos hg
  have d := val_dvd (p:=p) (mul_ne_zero (pow_ne_zero _ up.ne') (pow_ne_zero _ mp.ne'))
    (WholeSquareRamifiedCofactor.steps_pos hg).ne' (product_credit hg)
  rw [padicValInt.mul (pow_ne_zero _ up.ne') (pow_ne_zero _ mp.ne'),
    padicValInt_pow up.ne',padicValInt_pow mp.ne',j] at d
  omega

private theorem cancelled_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<cancelled g 1 := by
  unfold cancelled
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (charge g 1) (packet_pos hg).ne'

private theorem cancel_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [pr : Fact p.Prime] :
    padicValInt p (cancelled g 1) = min (padicValInt p (packet g))
      (padicValInt p (stepGcds g)+2*(padicValInt p (minor g)+padicValInt p (Matrix.of g).det)) := by
  have u := (step_parts_pos hg).1
  have k := (minor_pos_int hg).ne'
  have d := (RootDeterminant.det_pos_int hg).ne'
  have ch : charge g 1≠0 := by
    simpa only [charge,mul_one] using mul_ne_zero u.ne' (pow_ne_zero 2 (mul_ne_zero k d))
  unfold cancelled
  rw [padicValInt.of_nat,←Nat.factorization_def _ pr.out]
  change ((packet g).natAbs.gcd (charge g 1).natAbs).factorization p = _
  rw [Nat.factorization_gcd (Int.natAbs_ne_zero.mpr (packet_pos hg).ne')
    (Int.natAbs_ne_zero.mpr ch),Finsupp.inf_apply,factorization_natAbs,factorization_natAbs]
  simp only [charge,mul_one]
  rw [padicValInt.mul u.ne' (pow_ne_zero _ (mul_ne_zero k d)),padicValInt_pow (mul_ne_zero k d),
    padicValInt.mul k d]

private theorem positive_packet_at_one {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (j : padicValInt p (rootSteps g)=1) : 0<padicValInt p (packet g) := by
  have u := (step_parts_pos hg).1
  have dp := (ResidualGapProduct.gapProduct_pos hg).ne'
  have h := congrArg (padicValInt p) (full_step_balance hg)
  rw [padicValInt.mul (pow_ne_zero _ dp) u.ne',padicValInt_pow dp,
    padicValInt.mul (WholeSquareRamifiedCofactor.steps_pos hg).ne' (packet_pos hg).ne',
    (at_one hg p j).1,j] at h
  omega

private theorem correction_pos {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) :
    0<correction g h := by
  have a : 0<(WholeSquareQuarticSquareCover.chart g h).num := by
    apply Rat.num_pos.mpr
    rw [WholeSquareQuarticSquareCover.chart,Rat.divInt_eq_div]
    exact div_pos (by exact_mod_cast ResidualGapProduct.gapProduct_pos hg)
      (by exact_mod_cast WholeSquareQuarticSquareCover.scale_pos hg hh)
  unfold correction
  exact WholeSquareOmittedGapNumerator.remainder_pos
    (mul_pos (pow_pos a 3) (WholeSquareRamifiedCofactor.steps_pos hg))

/-- Every squarefree step prime is exceptional, already in the square part,
or paid by the actual norm cancellation. -/
theorem squarefree_covered {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    (s:ℤ) ∣ correction g h*(h:ℤ)*cancelled g 1 := by
  have ep := correction_pos hg hh
  have hp : (0:ℤ)<h := by exact_mod_cast hh
  have cp := cancelled_pos hg
  have sn : (s:ℤ)≠0 := by exact_mod_cast sf.ne_zero
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr sn)
    (Int.natAbs_ne_zero.mpr (mul_pos (mul_pos ep hp) cp).ne')).mp
  intro p
  by_cases pr : p.Prime
  · let : Fact p.Prime := ⟨pr⟩
    have v := congrArg (padicValInt p) J
    rw [padicValInt.mul (pow_ne_zero _ hp.ne') sn,padicValInt_pow hp.ne'] at v
    have sq : padicValInt p (s:ℤ)≤1 := by
      rw [padicValInt.of_nat,←Nat.factorization_def _ pr]
      exact sf.natFactorization_le_one p
    rw [factorization_natAbs,factorization_natAbs,
      padicValInt.mul (mul_ne_zero ep.ne' hp.ne') cp.ne',padicValInt.mul ep.ne' hp.ne']
    by_cases hz : padicValInt p (h:ℤ)=0
    · by_cases sz : padicValInt p (s:ℤ)=0
      · omega
      have j : padicValInt p (rootSteps g)=1 := by omega
      rw [correction_depth hg prim hh sf J p,j,cancel_depth hg p,(at_one hg p j).1]
      have f := positive_packet_at_one hg p j
      split <;> omega
    · omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

theorem isolated_support {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) (p : ℕ) [Fact p.Prime]
    (e : 0<padicValInt p (correction g h)) :
    padicValInt p (h:ℤ)=0 ∧ padicValInt p (credit g)=0 := by
  have corr := correction_depth hg prim hh sf J p
  have j : padicValInt p (rootSteps g)=1 ∧
      padicValInt p (minor g)+padicValInt p (Matrix.of g).det=0 := by
    split at corr <;> omega
  have hn : (h:ℤ)≠0 := by exact_mod_cast hh.ne'
  have sn : (s:ℤ)≠0 := by exact_mod_cast sf.ne_zero
  have v := congrArg (padicValInt p) J
  rw [padicValInt.mul (pow_ne_zero _ hn) sn,padicValInt_pow hn,j.1] at v
  obtain ⟨u,m⟩ := at_one hg p j.1
  have c := cancelled_pos hg
  refine ⟨by omega,?_⟩
  unfold credit
  rw [padicValInt.mul (pow_ne_zero _ c.ne') (step_parts_pos hg).2.ne',
    padicValInt_pow c.ne',cancel_depth hg p,u,m,j.2]
  simp

theorem step_cover {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    (rootSteps g)^2 ∣ (correction g h)^2*(h:ℤ)^6*credit g := by
  let e := correction g h
  let m := medianQuotient g
  let c := cancelled g 1
  have d := mul_dvd_mul (dvd_refl ((h:ℤ)^4))
    (pow_dvd_pow_of_dvd (squarefree_covered hg prim hh sf J) 2)
  have f := mul_dvd_mul d (one_dvd m)
  rw [mul_one] at f
  calc
    _ = (h:ℤ)^4*(s:ℤ)^2 := by rw [J]; ring
    _ ∣ (h:ℤ)^4*(e*(h:ℤ)*c)^2*m := f
    _ = _ := by unfold credit; dsimp [e,m,c]; ring

theorem step_cover_upper {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    (rootSteps g)^2 ≤ (correction g h)^2*(h:ℤ)^6*credit g := by
  have hp : (0:ℤ)<h := by exact_mod_cast hh
  have xp : 0<credit g := mul_pos (pow_pos (cancelled_pos hg) 2) (step_parts_pos hg).2
  exact Int.le_of_dvd (mul_pos (mul_pos (pow_pos (correction_pos hg hh) 2) (pow_pos hp 6)) xp)
    (step_cover hg prim hh sf J)

theorem three_cases {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s)
    (L : ℤ) {H : ℤ} (Hp : 0<H) :
    let A := (WholeSquareQuarticSquareCover.chart g h).num
    let D := SixGaps.gapProduct g
    let E := correction g h
    (E≤L ∧ A^3*rootSteps g≤D^3*L) ∨
      (L<E ∧ H≤(h:ℤ) ∧ A^3*H^2≤D^3) ∨
      (L<E ∧ (h:ℤ)<H ∧ (rootSteps g)^2≤E^2*H^6*credit g) := by
  dsimp only
  have bound := WholeSquareQuarticCrossedCredit.corrected_upper hg hh
  have d0 := pow_nonneg (ResidualGapProduct.gapProduct_pos hg).le 3
  by_cases e : correction g h≤L
  · exact Or.inl ⟨e,bound.trans (mul_le_mul_of_nonneg_left e d0)⟩
  · have el := lt_of_not_ge e
    by_cases large : H≤(h:ℤ)
    · refine Or.inr (Or.inl ⟨el,large,?_⟩)
      have dv := (WholeSquareQuarticCrossedCredit.correction_dvd_old hg hh sf J).trans
        (Int.gcd_dvd_right (WholeSquareQuarticSquareCover.chart g h).num (s:ℤ))
      have sp : (0:ℤ)<s := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
      have eb := Int.le_of_dvd sp dv
      have b := bound.trans (mul_le_mul_of_nonneg_left eb d0)
      rw [J,←mul_assoc] at b
      have after := le_of_mul_le_mul_right b sp
      have ap : 0<(WholeSquareQuarticSquareCover.chart g h).num :=
        (WholeSquareQuarticCrossedCredit.least_unscaled hg prim hh sf J).1.1
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Hp.le large 2) (pow_nonneg ap.le 3)).trans after
    · refine Or.inr (Or.inr ⟨el,lt_of_not_ge large,?_⟩)
      have hp : (0:ℤ)≤h := by positivity
      have x : 0≤credit g := (mul_pos (pow_pos (cancelled_pos hg) 2) (step_parts_pos hg).2).le
      exact (step_cover_upper hg prim hh sf J).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp (lt_of_not_ge large).le 6) (sq_nonneg _)) x)

/-- Eliminating the cancelled squarefree part gives a second upper bound
for the square cover in terms of just the isolated part and the square part. -/
theorem mixed_upper {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    16*(WholeSquareQuarticSquareCover.chart g h).num^20 <
      3^120*(g 2 2)^239*(correction g h*(h:ℤ))^10 := by
  let A := (WholeSquareQuarticSquareCover.chart g h).num
  let G := (Int.gcd A s:ℤ)
  let E := correction g h
  let C := cancelled g 1
  let M := medianQuotient g
  let X := credit g
  let N := WholeSquareQuarticNumerator.numerator g 1
  have ap : 0<A := (WholeSquareQuarticCrossedCredit.least_unscaled hg prim hh sf J).1.1
  have gp : 0<G := by
    change (0:ℤ)<(Int.gcd A s:ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (s:ℤ) ap.ne'
  have hp : (0:ℤ)<h := by exact_mod_cast hh
  have mp : 0<M := (step_parts_pos hg).2
  have xp : 0<X := mul_pos (pow_pos (cancelled_pos hg) 2) mp
  have q : G ∣ E*(h:ℤ)*C := (Int.gcd_dvd_right A s).trans (squarefree_covered hg prim hh sf J)
  have gc := Int.le_of_dvd (mul_pos (mul_pos (correction_pos hg hh) hp) (cancelled_pos hg)) q
  have gm : G^2≤(E*(h:ℤ))^2*X := by
    calc
      _ ≤ (E*(h:ℤ)*C)^2 := pow_le_pow_left₀ gp.le gc 2
      _ ≤ (E*(h:ℤ)*C)^2*M := le_mul_of_one_le_right (sq_nonneg _) (by omega)
      _ = _ := by dsimp [X,credit,C,M]; ring
  have gn : G^10≤(E*(h:ℤ))^10*X^5 := calc
    _ = (G^2)^5 := by ring
    _ ≤ ((E*(h:ℤ))^2*X)^5 := pow_le_pow_left₀ (sq_nonneg G) gm 5
    _ = _ := by ring
  have n : N*G=A^2 := by
    change WholeSquareQuarticNumerator.numerator g 1 * G = A^2
    rw [←WholeSquareQuarticNumeratorWidth.remove_three hg prim 18]
    change WholeSquareQuarticReadingDenominators.splitNumerator g * G = A^2
    rw [WholeSquareQuarticSquareCover.numerator_eq hg hh sf J]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left A s |>.trans
      (dvd_pow (dvd_refl A) (by decide)))
  apply lt_of_mul_lt_mul_right (a:=X^5) _ (pow_nonneg xp.le 5)
  change (16*A^20)*X^5 < (3^120*(g 2 2)^239*(E*(h:ℤ))^10)*X^5
  calc
    _ = 16*(A^2)^10*X^5 := by ring
    _ = (16*N^10*X^5)*G^10 := by rw [←n]; ring
    _ < (3^120*(g 2 2)^239)*G^10 := mul_lt_mul_of_pos_right (weighted_upper hg prim) (pow_pos gp 10)
    _ ≤ (3^120*(g 2 2)^239)*((E*(h:ℤ))^10*X^5) := mul_le_mul_of_nonneg_left gn
      (mul_nonneg (by decide) (pow_nonneg (hg.2.1 2 2).le _))
    _ = _ := by ring

/-- The two nonaligned steps in an isolated pair yield an ordinary minor
or an equality between products, even when the remaining step has zero residue. -/
theorem phase_readout {F : Type*} [Field F] {a b c d : F}
    (an : a≠0) (cn : c≠0) (ab : b^3=a^3) (cd : d^3=c^3)
    (bn : b≠a) (dn : d≠c) : b*c=a*d ∨ b*d=a*c := by
  let u := b/a
  let v := d/c
  have u3 : u^3=1 := by rw [show u=b/a from rfl,div_pow,ab,div_self (pow_ne_zero _ an)]
  have v3 : v^3=1 := by rw [show v=d/c from rfl,div_pow,cd,div_self (pow_ne_zero _ cn)]
  have un : u≠1 := fun e => bn (by
    have x := (div_eq_iff an).mp e
    simpa only [one_mul] using x)
  have vn : v≠1 := fun e => dn (by
    have x := (div_eq_iff cn).mp e
    simpa only [one_mul] using x)
  have quad {x : F} (e : x^3=1) (n : x≠1) : x^2+x+1=0 := by
    have m : (x-1)*(x^2+x+1)=0 := by linear_combination e
    exact (mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr n)
  have qu := quad u3 un
  have qv := quad v3 vn
  by_cases same : u=v
  · exact Or.inl (((div_eq_div_iff an cn).mp same).trans (mul_comm d a))
  · have m : (u-v)*(u+v+1)=0 := by linear_combination qu-qv
    have e := (mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr same)
    have eq : u*v=1 := by linear_combination u*e-qu
    change (b/a)*(d/c)=1 at eq
    rw [div_mul_div_comm] at eq
    exact Or.inr (by simpa only [one_mul] using (div_eq_iff (mul_ne_zero an cn)).mp eq)

section Local

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def modelValues (i j : Fin 3) : ℤ :=
  1 + (![0,31,999] : Fin 3 → ℤ) i + (![0,7,728] : Fin 3 → ℤ) j

private def residues {R : Type} [Ring R] : Grid R :=
  ![![1,2,9],![1,10,14],![19,22,12]]

private def allowed (i j k l : Fin 3) : Prop :=
  (i,j)=(k,l) ∨ (i,j)=(0,0) ∧ (k,l)=(1,0) ∨ (i,j)=(1,0) ∧ (k,l)=(0,0)

instance (i j k l : Fin 3) : Decidable (allowed i j k l) := by unfold allowed; infer_instance

/-- All nine cube equations lift at 31. The only repeated root residue is
the first vertical edge, whose cube gap is exactly 31. -/
theorem isolated_lift :
    ∃ g : Grid ℤ_[31], (∀ i j, g i j^3=(modelValues i j:ℤ_[31])) ∧
      (∀ i j, PadicInt.toZMod (g i j)≠0) ∧
      (∀ i j k l, PadicInt.toZMod (g i j-g k l)=0 ↔ allowed i j k l) ∧
      PadicInt.toZMod (Matrix.of g).det ≠ 0 ∧ PadicInt.toZMod (minor g) ≠ 0 ∧
      g 1 0^3-g 0 0^3=31 := by
  have root (i j : Fin 3) : ∃ x : ℤ_[31], x^3=(modelValues i j:ℤ_[31]) ∧
      PadicInt.toZMod x=residues (R:=ZMod 31) i j := by
    have deriv : ∀ i j, ((3*(residues (R:=ℤ) i j)^2:ℤ):ZMod 31)≠0 := by decide
    have val : ∀ i j, (((residues (R:=ℤ) i j)^3-modelValues i j:ℤ):ZMod 31)=0 := by decide
    have cast : ∀ i j, ((residues (R:=ℤ) i j:ℤ):ZMod 31)=residues (R:=ZMod 31) i j := by decide
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (u:=modelValues i j)
      (deriv i j) (val i j)
    exact ⟨x,hx,hr.trans (cast i j)⟩
  choose g cubes red using root
  have u : ∀ i j, residues (R:=ZMod 31) i j≠0 := by decide
  have f : ∀ i j k l, residues (R:=ZMod 31) i j-residues (R:=ZMod 31) k l=0 ↔
      allowed i j k l := by decide
  refine ⟨g,cubes,fun i j => by rw [red]; exact u i j,?_,?_,?_,?_⟩
  · intro i j k l
    simpa only [map_sub,red] using f i j k l
  · let mp : ℤ_[31] →+* ZMod 31 := PadicInt.toZMod
    have key : mp.mapMatrix (Matrix.of g)=Matrix.of (residues (R:=ZMod 31)) := by
      ext i j
      exact red i j
    change mp (Matrix.of g).det≠0
    rw [mp.map_det,key]
    have e : (Matrix.of (residues (R:=ZMod 31))).det=(17:ZMod 31) := by
      rw [Matrix.det_fin_three]
      decide
    rw [e]
    decide
  · have key : PadicInt.toZMod (minor g)=minor (residues (R:=ZMod 31)) := by
      simp only [minor,m,map_sub,map_mul,map_add,red]
    rw [key]
    decide
  · rw [cubes,cubes]
    norm_num [modelValues]

end Local

#print axioms squarefree_covered
#print axioms isolated_support
#print axioms step_cover
#print axioms step_cover_upper
#print axioms three_cases
#print axioms mixed_upper
#print axioms phase_readout
#print axioms isolated_lift

end OMA.SemiMagicCubes.WholeSquareIsolatedStepCredit
